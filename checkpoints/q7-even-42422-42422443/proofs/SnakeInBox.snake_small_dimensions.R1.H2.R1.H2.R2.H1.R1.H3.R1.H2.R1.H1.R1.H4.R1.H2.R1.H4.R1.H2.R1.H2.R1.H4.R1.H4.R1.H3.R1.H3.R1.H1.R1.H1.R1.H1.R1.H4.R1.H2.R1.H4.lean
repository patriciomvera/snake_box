import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s25930 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 9298239963929923944478) (lf 11611218085) (lf 11611218085)) (node (lf 6107553867) (lf 7969714092754625363980) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 1153024871048380472) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 837764097616855084) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 14362001462) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 8117414147233648443406) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 140752253059152) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 1026932871938015239) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (node (lf 137453719216338) (lf 1153049057888632852) (lf 137453719216338) (lf 137453719216338)) (lf 17249018097)) (node (node (lf 6241394717) (lf 1135019264605519900) (lf 6241394717) (lf 6241394717)) (node (lf 69823216705583) (lf 140749300326448) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577519783) (lf 882793493264105504) (lf 16577519783) (lf 16577519783)) (lf 3408175))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 136350985551916) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 8117396131735627300876) (lf 51132727140365) (lf 51132727140365)) (node (lf 2089199) (lf 882808887366418492) (lf 2089199) (lf 2089199))) (node (node (lf 81000834017446539126980612) (lf 11678031918) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 112162668904506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960373522580) (lf 1153042460416114702) (lf 120960373522580) (lf 120960373522580)) (lf 141303956299961)) (node (node (lf 47830836371475) (lf 1080983766262743130) (lf 47830836371475) (lf 47830836371475)) (node (lf 103366442500244) (lf 8855419052257054507084) (lf 103366442500244) (lf 103366442500244)) (node (lf 2072797) (lf 792716004097916950) (lf 2072797) (lf 2072797)) (lf 3178765)) (node (node (lf 2214846487) (lf 1144034160575987740) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1130524465500487742) (lf 13624713411) (lf 13624713411)) (node (lf 16175145129) (lf 1153049058693939232) (lf 16175145129) (lf 16175145129)) (lf 3350935))) (node (node (node (lf 188423) (lf 3539325) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 7896044228741662457902) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097415308) (lf 1153040261258608652) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419314353) (lf 891817185193279550) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113811198713999) (lf 136348368306230) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 9371873833230728282170) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 7969714097152671875092) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 3825410071) (lf 927828389891653660) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423445192728) (lf 9298140915524447191126) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17248788697) (lf 990874387568263190) (lf 17248788697) (lf 17248788697)) (lf 3293461)) (node (node (lf 105014031999119) (lf 102265185058846) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 5534689831825006821388) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 7010609516003201613862) (lf 909387) (lf 909387)) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 136348368306204) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9371873826633658515502) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 6493974567954688507918) (lf 44535523155985) (lf 44535523155985)) (node (lf 111830139851395718072385586) (lf 140750642348100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 14630821978) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526737) (lf 136353133035596) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384969) (lf 7969840197942238478356) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902398014)) (node (node (lf 14563942553) (lf 981886979388424220) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 1130524462681915412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 107598678076773038304280612) (lf 792721501656055840) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178789)) (node (node (lf 11208532131) (lf 9371864810638310735902) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 6493929530858903093260) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 882802289357127728) (lf 1941613) (lf 1941613)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 8043564137036567134252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980291) (lf 1153009474932572172) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 990893079265935416) (lf 15906480301) (lf 15906480301))) (node (node (lf 122891) (lf 918828890909671468) (lf 122891) (lf 122891)) (node (lf 103915728511117) (lf 16643981366) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 855761999895183374) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 1044953867785846872) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 720658409120333846) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 4093878285) (lf 1080977167783411740) (lf 4093878285) (lf 4093878285)) (node (lf 69823216607263) (lf 855787289937690684) (lf 69823216607263) (lf 69823216607263)) (node (lf 135255903748262) (lf 891800693458386976) (lf 135255903748262) (lf 135255903748262)) (lf 3244337))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 9150503889449974857772) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 846753702068322316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 990895278289190972) (lf 17114718383) (lf 17114718383))) (node (node (lf 918813498284261508) (lf 981880385338818606) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 125356808634426) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775721031) (lf 5903633724897170210836) (lf 52232775721031) (lf 52232775721031)) (lf 141303956185273)) (node (node (lf 84023517546404981246148614) (lf 1080989263820882020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 8855401038958056620110) (lf 31339772796951) (lf 31339772796951)) (node (lf 69825364451415) (lf 828744801116946454) (lf 69825364451415) (lf 69825364451415)) (lf 3293453)) (node (node (lf 52229017165847) (lf 1144052852273938460) (lf 52229017165847) (lf 52229017165847)) (node (lf 1613893) (lf 17180680272) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 792723700679311396) (lf 132506789388489) (lf 132506789388489)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 140746884366348) (lf 52232238784527) (lf 52232238784527)) (node (lf 1153054011731837104) (lf 104459913527358) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 113811198828687) (lf 963872583764852794) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 9150548933142830039098) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270018969750) (lf 1153009475469443092) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020088513050675347548)) (node (node (lf 5972893717) (lf 1144001175226662940) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 8855464095949909688410) (lf 16711622809) (lf 16711622809)) (node (lf 17181671640) (lf 972859989193064470) (lf 17181671640) (lf 17181671640)) (lf 3227927)) (node (node (lf 104464276177038) (lf 113260301500446) (lf 104464276177038) (lf 104464276177038)) (node (lf 13893181639) (lf 6493920523659648335884) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133264657432618) (lf 8117450189224807006246) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244369))) (node (node (node (lf 1384583) (lf 918821194462494750) (lf 1384583) (lf 1384583)) (node (lf 26941055131685) (lf 8412697177994545545262) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220488) (lf 720654012013346830) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056403) (lf 990899676470018116) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 16107233392) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 119860592590926) (lf 132503030833321) (lf 132503030833321)) (node (lf 2040025) (lf 8117423157731438084116) (lf 2040025) (lf 2040025)) (lf 141304358887615)) (node (node (lf 6107160605) (lf 14362001436) (lf 6107160605) (lf 6107160605)) (node (lf 68723570860061) (lf 846764697520144416) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 7969822190140798730272) (lf 130307766132901) (lf 130307766132901)) (lf 3309861)) (node (node (lf 12013887651) (lf 9298086841542593069086) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 675616915288408076) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 990888681219424304) (lf 7584194605) (lf 7584194605)) (lf 3178845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928731713944436742) (lf 8043618180232095678508) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698537163) (lf 8117315066942334484492) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1153042463234687032) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 1026915281966759980) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 963883575726948406) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832787605) (lf 8117459183229922230286) (lf 14832787605) (lf 14832787605)) (node (lf 2039929) (lf 140753058463838) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 1144027563976278094) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606357) (lf 139654083887216) (lf 12416606357) (lf 12416606357)) (node (lf 68725718491165) (lf 8560009908611962896406) (lf 68725718491165) (lf 68725718491165)) (lf 3514795)) (node (node (lf 33537319477269) (lf 981902372551442460) (lf 33537319477269) (lf 33537319477269)) (node (lf 140200551768223) (lf 972880880249536572) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500738601) (lf 1044923081460154400) (lf 66527500738601) (lf 66527500738601)) (lf 3178809))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 9371927868729675431980) (lf 7046897705) (lf 7046897705)) (node (lf 121509793800333) (lf 882782499087351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 8117540273311982485564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863667727) (lf 1089590) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957880799342247591950) (lf 139650460008506) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151174) (lf 675621314274443284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153058410315055288)) (node (node (lf 711652314142883974) (lf 1144039658604183652) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307680279) (lf 8855419053356566134862) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451359) (lf 1153024868766679062) (lf 69825364451359) (lf 69825364451359)) (lf 3244303)) (node (node (lf 4228112407) (lf 9297933719155262193694) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 5534662810227242549260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803273) (lf 846766896207855652) (lf 136905372803273) (lf 136905372803273)) (lf 3162439))) (node (node (node (lf 204807) (lf 131950321729543) (lf 204807) (lf 204807)) (node (lf 90067113590792198824411146) (lf 136351119769646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813078204559) (lf 8117234003248553295886) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 1153040264614051902) (lf 958563) (lf 958563))) (node (node (lf 7600842271574581174406) (lf 1080966172666970119) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 9371927876426256826426) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549287205854838808) (lf 8117360107336654782484) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 114852565098911132447113276)) (node (node (lf 10268893333) (lf 11677319196) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 9372081032898448162936) (lf 105016045559987) (lf 105016045559987)) (node (lf 17181638816) (lf 140747555454998) (lf 17181638816) (lf 17181638816)) (lf 3195163)) (node (node (lf 1297054836638056472) (lf 131951999451166) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 14430036163) (lf 7231790286609372577804) (lf 14430036163) (lf 14430036163)) (node (lf 1941675) (lf 1153022671488221232) (lf 1941675) (lf 1941675)) (lf 3424599))) (node (node (node (lf 1384581) (lf 981871589245796382) (lf 1384581) (lf 1384581)) (node (lf 59926672416781) (lf 9298239972726016966702) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716465226405969936) (lf 6936768483318561112078) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389599349) (lf 972886377472131142) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 17046683653) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 139651802185806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711884953) (lf 140747421122580) (lf 16711884953) (lf 16711884953)) (lf 1153061709118554302)) (node (node (lf 6107389983) (lf 16643981340) (lf 6107389983) (lf 6107389983)) (node (lf 139100906021037) (lf 137999447474208) (lf 139100906021037) (lf 139100906021037)) (node (lf 129757943210148) (lf 846764696245076000) (lf 129757943210148) (lf 129757943210148)) (lf 3260711)) (node (node (lf 55528357437477) (lf 9150548917749667250206) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 8559964867118130970636) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1153040263674527792) (lf 8389501005) (lf 8389501005)) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 117659287601196) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 792710505600253964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974511) (lf 8117423179721670639676) (lf 1974511) (lf 1974511))) (node (node (lf 24740957888523) (lf 1135001673023848492) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 1117010363385823286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832672917) (lf 140747018469390) (lf 14832672917) (lf 14832672917)) (lf 13872496543863466033208)) (node (node (lf 1220755) (lf 1117010364258517078) (lf 1220755) (lf 1220755)) (node (lf 12685090965) (lf 8043708269816829296716) (lf 12685090965) (lf 12685090965)) (node (lf 16980353243) (lf 6936723451720333836310) (lf 16980353243) (lf 16980353243)) (lf 3227913)) (node (node (lf 51129237020685) (lf 1144031961552699420) (lf 51129237020685) (lf 51129237020685)) (node (lf 1144019321196232862) (lf 138001326522428) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16712016101) (lf 8560280130087163756576) (lf 16712016101) (lf 16712016101)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 981880382318624814) (lf 15637749927) (lf 15637749927)) (node (lf 990904631520952460) (lf 76972122832908) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363505) (lf 8560280145480326545468) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81605370723245044522893318) (lf 119855693643830) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524477583) (lf 7896134307331279798330) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415303) (lf 6789122476433113088020) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 963857191810515078) (lf 1135043454465704056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 9372062995410194464846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364353055) (lf 8117450180428713984022) (lf 69825364353055) (lf 69825364353055)) (lf 3178773)) (node (node (lf 6375858207) (lf 8043564129339985739806) (lf 6375858207) (lf 6375858207)) (node (lf 13758963909) (lf 639588118269378572) (lf 13758963909) (lf 13758963909)) (node (lf 893027) (lf 8117360117232259432486) (lf 893027) (lf 893027)) (lf 3293511))) (node (node (node (lf 598033) (lf 229383) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 8412634127599762243630) (lf 11611234443) (lf 11611234443)) (node (lf 130855776895118) (lf 7010438366023221690382) (lf 130855776895118) (lf 130855776895118)) (node (lf 974931) (lf 1153049060707205182) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 13825515598) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 9372080998813587701818) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549304248486395928) (lf 8117396136133673811988) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1139548160517701820)) (node (node (lf 10805780629) (lf 119852807667740) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 1130524462145044492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811043) (lf 6789194540624220913696) (lf 811043) (lf 811043)) (lf 3178785)) (node (node (lf 10805829785) (lf 8043699237328807100446) (lf 10805829785) (lf 10805829785)) (node (lf 4899528773) (lf 666609716973174796) (lf 4899528773) (lf 4899528773)) (node (lf 2056395) (lf 1153024870511509552) (lf 2056395) (lf 2056395)) (lf 3277145))) (node (node (node (lf 1646737) (lf 1144001175697211422) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 963872580610506806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761491) (lf 1153018271159943182) (lf 1761491) (lf 1761491)) (node (lf 8523817079) (lf 1044953867785797712) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 927853682350473292) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 990873288190951444) (lf 6376087635) (lf 6376087635)) (lf 17249067249)) (node (node (lf 10404369013426501156874) (lf 963882476215304220) (lf 10404369013426501156874) (lf 10404369013426501156874)) (node (lf 34638576148527) (lf 1130524463889874982) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577798343) (lf 1153024869437767712) (lf 16577798343) (lf 16577798343)) (lf 3391789)) (node (node (lf 125905424130211) (lf 9298140884738121613342) (lf 125905424130211) (lf 125905424130211)) (node (lf 1663051) (lf 6789122472035066576908) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 140749300285488) (lf 16980517101) (lf 16980517101)) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 9372062969021915398174) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521091) (lf 8117288045344570212364) (lf 6107521091) (lf 6107521091)) (node (lf 15906676909) (lf 8117423177522647384120) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 11543085061) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 14630469686) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134467) (lf 8560136005003482988558) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 127550328914000) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1080976069681348684) (lf 12013707411) (lf 12013707411)) (node (lf 1532083) (lf 138553095848026) (lf 1532083) (lf 1532083)) (node (lf 137453719216330) (lf 6493974572352735019030) (lf 137453719216330) (lf 137453719216330)) (lf 1157564759124410608)) (node (node (lf 1946329101) (lf 1144026463994478620) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705567) (lf 140754334122032) (lf 69823216705567) (lf 69823216705567)) (node (lf 135255904026822) (lf 8117450185926272122912) (lf 135255904026822) (lf 135255904026822)) (lf 3457327))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 828739303558807564) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958095) (lf 1153029269363392572) (lf 1958095) (lf 1958095))) (node (node (lf 112711552835723) (lf 11677319175) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 113262180548666) (lf 1433647) (lf 1433647)) (node (lf 120960776175764) (lf 1044913185855619086) (lf 120960776175764) (lf 120960776175764)) (lf 136905775456473)) (node (node (lf 47832447049751) (lf 1117012563281772634) (lf 47832447049751) (lf 47832447049751)) (node (lf 101167016476820) (lf 9371927886321861476428) (lf 101167016476820) (lf 101167016476820)) (node (lf 16980353229) (lf 1153018271696814102) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 2214846479) (lf 1144039658134208540) (lf 2214846479) (lf 2214846479)) (node (lf 13624729795) (lf 104460249186366) (lf 13624729795) (lf 13624729795)) (node (lf 16712016073) (lf 8117315080136474017828) (lf 16712016073) (lf 16712016073)) (lf 3547567))) (node (node (node (lf 319495) (lf 3359103) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 9297996778346138517550) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 990868890144440332) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8117459209618201296958) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911371) (lf 138547391594550) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904783) (lf 8043744288718243676218) (lf 105015105904783) (lf 105015105904783)) (node (lf 1108004270019068102) (lf 8117288049742616723476) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056411)) (node (node (lf 5972893719) (lf 963857187447488540) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 9371927891819419615318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832836769) (lf 82469680971798) (lf 14832836769) (lf 14832836769)) (lf 3326229)) (node (node (lf 87971601760398) (lf 7896044219945569435678) (lf 87971601760398) (lf 87971601760398)) (node (lf 98530627489893313900199942) (lf 5903624713299868942348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 8117414160427787976742) (lf 909355) (lf 909355)) (lf 3457359))) (node (node (node (lf 1106053) (lf 10603446277) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 8043744282121173909550) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 6936696425724523053070) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056439) (lf 972885277960503364) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 15301910628) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 138552156323916) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 8117414150532183326740) (lf 16711885015) (lf 16711885015)) (lf 14093884496544365527102)) (node (node (lf 14564139161) (lf 1144016568389681180) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 846759199962005526) (lf 1548349) (lf 1548349)) (node (lf 107598382910851810972958756) (lf 8560081971703559094304) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3195173)) (node (node (lf 11476967587) (lf 7896134291938117009438) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 6789077436038792790028) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 8117450194722365145136) (lf 7584194661) (lf 7584194661)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 11543167020) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 7231862344203410636812) (lf 14698520779) (lf 14698520779)) (node (lf 9298240007367613317292) (lf 101161378644024) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9597722763) (lf 918828887084204039) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 16912449590) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564352197) (lf 8117423154432903200782) (lf 14564352197) (lf 14564352197)) (node (lf 2089207) (lf 140751984640088) (lf 2089207) (lf 2089207))) (node (node (lf 945853788350218387) (lf 963883578881130574) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605901) (lf 7969714098252183502870) (lf 68725718605901) (lf 68725718605901)) (lf 3260675)) (node (node (lf 6241361933) (lf 1117005965339246620) (lf 6241361933) (lf 6241361933)) (node (lf 105015911243935) (lf 882808887701962812) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 8560181050895361425440) (lf 1908841) (lf 1908841)) (lf 3260721))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 8043744281021662281772) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 1153024868095590412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040714415) (lf 103360401899580) (lf 16040714415) (lf 16040714415))) (node (node (lf 7527046280383705464964) (lf 1026916381478387758) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 131953878499386) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775720983) (lf 6789077440436839301140) (lf 52232775720983) (lf 52232775720983)) (lf 141303956054201)) (node (node (lf 84023517546408279848181766) (lf 1080989262411497479) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638441930791) (lf 9150548944137946316878) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909938719) (lf 7010609507207108591638) (lf 52232909938719) (lf 52232909938719)) (lf 3326221)) (node (node (lf 52229017165839) (lf 6862963501421172195358) (lf 52229017165839) (lf 52229017165839)) (node (lf 55530505150531) (lf 17181925456) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789388457) (lf 1153018272636338212) (lf 132506789388457) (lf 132506789388457)) (lf 3260741))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 119858445107246) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 5903624714399380570126) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731804336) (lf 140750239694910) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6420178585566483398790) (lf 963872583899070522) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 9371909862027747311674) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 8117306064141126238228) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 3825475609) (lf 837764092583575580) (lf 3825475609) (lf 3825475609)) (node (lf 136351858360472) (lf 9298239996915272777818) (lf 136351858360472) (lf 136351858360472)) (node (lf 14765719712) (lf 990874387702579222) (lf 14765719712) (lf 14765719712)) (lf 3277079)) (node (node (lf 1318945) (lf 117658348077086) (lf 1318945) (lf 1318945)) (node (lf 14430052551) (lf 6789068428839538032652) (lf 14430052551) (lf 14430052551)) (node (lf 1958125) (lf 990883183661285414) (lf 1958125) (lf 1958125)) (lf 3260753))) (node (node (node (lf 1646727) (lf 927828393717252126) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 8855419035764380090414) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396576851988690042896) (lf 1153009475066789902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 1153042464039993412) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 16643981319) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833297) (lf 131955220676686) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777817) (lf 855765299369590804) (lf 1777817) (lf 1777817)) (lf 1153061709118619886)) (node (node (lf 6107144211) (lf 14630469660) (lf 6107144211) (lf 6107144211)) (node (lf 68723570745373) (lf 1130506871300915232) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108474179749) (lf 8117396142730743578656) (lf 128108474179749) (lf 128108474179749)) (lf 3162407)) (node (node (lf 801734203301724323) (lf 9371873817837565493278) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7047159881) (lf 7969669056758351577100) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 96763332132912) (lf 8389501029) (lf 8389501029)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 96218610196643) (lf 9150422824656682041388) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893197963) (lf 6936768482219049484300) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 140749837156408) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 1026915279751708679) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 981902372551442486) (lf 130303739076749) (lf 130303739076749)) (node (lf 14161584277) (lf 1153030365788028942) (lf 14161584277) (lf 14161584277)) (lf 66527500640313)) (node (node (lf 1243006692703223812) (lf 981902375437156438) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685041829) (lf 138555109113976) (lf 12685041829) (lf 12685041829)) (node (lf 1567303803656044572) (lf 1153009475603660822) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3383707)) (node (node (lf 33537319477261) (lf 1080981565829988380) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015844126878) (lf 990895278759051324) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642313) (lf 140748226428960) (lf 66528037642313) (lf 66528037642313)) (lf 3211577))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 11677384750) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 1153029266142167052) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 972880879913992252) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81604190059559036492267526) (lf 442375) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155307) (lf 7896125300132025040954) (lf 105015240155307) (lf 105015240155307)) (node (lf 103367511432038939215151126) (lf 1153003977911222292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531562716496056)) (node (node (lf 7895918115861830975622) (lf 1144039658738401380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 9150566958536455831630) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364418639) (lf 8117423158830949711894) (lf 69825364418639) (lf 69825364418639)) (lf 3260687)) (node (node (lf 6375596055) (lf 9371720695450234617886) (lf 6375596055) (lf 6375596055)) (node (lf 11953940559313576148996) (lf 5903597691702104670220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803241) (lf 8117423166527531106340) (lf 136905372803241) (lf 136905372803241)) (lf 3211591))) (node (node (node (lf 598023) (lf 102263507337244) (lf 598023) (lf 598023)) (node (lf 11745468587) (lf 138550143057966) (lf 11745468587) (lf 11745468587)) (node (lf 131405532684431) (lf 666610816484802574) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 990896377935134782) (lf 958547) (lf 958547))) (node (node (lf 7600842271574514024582) (lf 1116994971095728186) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (node (lf 1549304248486510616) (lf 792714904586289172) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 1153060609606910172)) (node (node (lf 10805780631) (lf 1080959575597105180) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 138001326563388) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752254075040) (lf 8117306070738196004896) (lf 140752254075040) (lf 140752254075040)) (lf 3277083)) (node (node (lf 1297054836638056464) (lf 136350046027806) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14430101703) (lf 666609716033650700) (lf 14430101703) (lf 14430101703)) (node (lf 2056431) (lf 7010609521500759752752) (lf 2056431) (lf 2056431)) (lf 3178841))) (node (node (node (lf 1646725) (lf 1080950779503951879) (lf 1646725) (lf 1646725)) (node (lf 33538124849165) (lf 9298276001523035996206) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 792711605111881742) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 990900775981645894) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 17046741118) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 119861129461846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 8117540251321749930004) (lf 1794139) (lf 1794139)) (lf 1148555360443678910)) (node (node (lf 6107389971) (lf 16912449564) (lf 6107389971) (lf 6107389971)) (node (lf 16980091053) (lf 846766896543399972) (lf 16980091053) (lf 16980091053)) (node (lf 127558718357668) (lf 7969840204539308245024) (lf 127558718357668) (lf 127558718357668)) (lf 3309863)) (node (node (lf 10773096719422698307588) (lf 9298122870339612098590) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 1153003977374351372) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 990888681353740336) (lf 8389500973) (lf 8389500973)) (lf 3277151)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 119858310889516) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1679437) (lf 8117360102938608271372) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 855787289602146364) (lf 17114734831) (lf 17114734831))) (node (node (lf 42334217805837) (lf 95666437537838) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 1080983764853276726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120960776290500) (lf 972855591146553358) (lf 120960776290500) (lf 120960776290500)) (lf 113643491687329514818043960)) (node (node (lf 1253525) (lf 1135024762768031830) (lf 1253525) (lf 1253525)) (node (lf 12416491669) (lf 9298086866831360507980) (lf 12416491669) (lf 12416491669)) (node (lf 14832853197) (lf 8117315072439892623382) (lf 14832853197) (lf 14832853197)) (lf 3260681)) (node (node (lf 51131384569869) (lf 1080983764853276700) (lf 51131384569869) (lf 51131384569869)) (node (lf 139650795946142) (lf 1044938474623098940) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638241449) (lf 1153042461624074272) (lf 15638241449) (lf 15638241449)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3441021) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 1135002771930923054) (lf 11879653541) (lf 11879653541)) (node (lf 1062962225558880396) (lf 140746884251660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419347177) (lf 1153042463503122492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113809185431691) (lf 125353251864630) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155279) (lf 8043708259921224646714) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 6936696429023057936404) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 1253401) (lf 1144050653250650119) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8412697199984778100822) (lf 1515577) (lf 1515577)) (node (lf 12913148743045081579550) (lf 882787996645490710) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195157)) (node (node (lf 88521357582479) (lf 9150368773764572102686) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369576645) (lf 8117206980551277395980) (lf 15369576645) (lf 15369576645)) (node (lf 893003) (lf 1153018272770555942) (lf 893003) (lf 893003)) (lf 3342663))) (node (node (node (lf 335897) (lf 1105948) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 9150503890549486485550) (lf 11745452195) (lf 11745452195)) (node (lf 130855776862350) (lf 8117243010447808053262) (lf 130855776862350) (lf 130855776862350)) (node (lf 974899) (lf 972885277557784644) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 13825531982) (lf 3288473615) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 117661435084876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777879) (lf 828743701605318676) (lf 1777879) (lf 1777879)) (lf 2089087)) (node (node (lf 12416393365) (lf 136347495350300) (lf 12416393365) (lf 12416393365)) (node (lf 1126004373065261234) (lf 846754801915494414) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 6936768493214165762080) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 10805829777) (lf 8855355976573503766558) (lf 10805829777) (lf 10805829777)) (node (lf 5436416071) (lf 1153002877862707212) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 8117423173124600873008) (lf 2056363) (lf 2056363)) (lf 3293529))) (node (node (node (lf 1384601) (lf 1144001175831429150) (lf 1384601) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 981886979388424246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1794259) (lf 828740403070435342) (lf 1794259) (lf 1794259)) (node (lf 8121147479) (lf 140751984590928) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 963882479369502796) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 139652339056726) (lf 3959873587) (lf 3959873587)) (node (lf 6107586635) (lf 8560280123490093989908) (lf 6107586635) (lf 6107586635)) (lf 141304224751857)) (node (node (lf 2214830101) (lf 981896874993221660) (lf 2214830101) (lf 2214830101)) (node (lf 34638576148511) (lf 846773493613166640) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577798311) (lf 8117423164328507850784) (lf 16577798311) (lf 16577798311)) (lf 3457325)) (node (node (lf 11611185315) (lf 9371927861033094037534) (lf 11611185315) (lf 11611185315)) (node (lf 5302231115) (lf 6936696424625011425292) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 7010609525898806263864) (lf 16175177933) (lf 16175177933)) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3260777) (lf 155655) (lf 155655)) (node (lf 15369314469) (lf 9372080983420424912926) (lf 15369314469) (lf 15369314469)) (node (lf 6107521035) (lf 720652912501719052) (lf 6107521035) (lf 6107521035)) (node (lf 16980484301) (lf 855785090578890808) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 11543814188) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 15301640246) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134419) (lf 1153024868229808142) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 17180639312) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161191059) (lf 1080976068271767559) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 139652607492186) (lf 1466531) (lf 1466531)) (node (lf 1126020867820241098) (lf 6936696430122569564182) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162371)) (node (node (lf 4093878293) (lf 963883575726948380) (lf 4093878293) (lf 4093878293)) (node (lf 69823216672815) (lf 846777891659677752) (lf 69823216672815) (lf 69823216672815)) (node (lf 135255904026790) (lf 891800692518862880) (lf 135255904026790) (lf 135255904026790)) (lf 3178801))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 7010609501709550452748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958063) (lf 891816086621175868) (lf 1958063) (lf 1958063))) (node (node (lf 112711552868493) (lf 963865986695086126) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349391) (lf 117660227125306) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 140747018584078) (lf 1761367) (lf 1761367)) (lf 136905775456441)) (node (node (lf 84022336846697872777953286) (lf 1117012562409111559) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366039732372) (lf 9372062994310682837068) (lf 103366039732372) (lf 103366039732372)) (node (lf 16980353229) (lf 6936804516513626652694) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 4228128799) (lf 1135039055815114780) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 138001460740158) (lf 14161600707) (lf 14161600707)) (node (lf 16712016041) (lf 7010555471708161441828) (lf 16712016041) (lf 16712016041)) (lf 3178821))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 112161863598126) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 8560280119092047478796) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107210014896) (lf 891817186132803646) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113810124955787) (lf 12483338298) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105872015) (lf 8412679170193105797178) (lf 105015105872015) (lf 105015105872015)) (node (lf 972895731106496662) (lf 720657310548230164) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056379)) (node (node (lf 2214797333) (lf 981871586225405980) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058262794264) (lf 9372062999808240975958) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17248788641) (lf 140747555340310) (lf 17248788641) (lf 17248788641)) (lf 3162391)) (node (node (lf 104464343359638) (lf 8855274911780210950174) (lf 104464343359638) (lf 104464343359638)) (node (lf 12027628456416746422278) (lf 6051198665889813790732) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811051) (lf 8117423167627042734118) (lf 811051) (lf 811051)) (lf 3178833))) (node (node (node (lf 1187975) (lf 10604290078) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 9150548926545760272430) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 7010483402019495477262) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 8560262135479863541828) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 16107217008) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849705) (lf 139651667968076) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384921) (lf 846758100114833428) (lf 14564384921) (lf 14564384921)) (lf 115457101795695841518534718)) (node (node (lf 7969822190145161576596) (lf 13690830876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 1130524462816133142) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 1153018272367902752) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227941)) (node (node (lf 11476983971) (lf 8043708244528061857822) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 7010438364923710062604) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 1153029268558086192) (lf 8389533805) (lf 8389533805)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 102266124582956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 8117306059743079727116) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 8117540271112959230008) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 963864887183458348) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 17046683702) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352149) (lf 855762000834707470) (lf 14564352149) (lf 14564352149)) (node (lf 17114783959) (lf 140752253075548) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 981897977390645326) (lf 1220629) (lf 1220629)) (node (lf 12685090995) (lf 136355548954736) (lf 12685090995) (lf 12685090995)) (node (lf 51133398229021) (lf 8117288050842128351254) (lf 51133398229021) (lf 51133398229021)) (lf 3293443)) (node (node (lf 6241624093) (lf 1135020364117164060) (lf 6241624093) (lf 6241624093)) (node (lf 140200551866543) (lf 891816086956720188) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 990879885126402080) (lf 66528037642341) (lf 66528037642341)) (lf 3309873))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 8855419034664868462636) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 8117423153333391573004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1044938474622943292) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 1080959577006932014) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 136351925076026) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 7969669061156398088212) (lf 48934106488855) (lf 48934106488855)) (lf 136904835801273)) (node (node (lf 84023517546408279781031942) (lf 1117018060839911524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 9298122896727891165262) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364451407) (lf 8117414151631694954518) (lf 69825364451407) (lf 69825364451407)) (lf 3162383)) (node (node (lf 52231030448159) (lf 94568603549726) (lf 52231030448159) (lf 52231030448159)) (node (lf 55530505183301) (lf 138003474006108) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 8117396144929766834212) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 125356003328046) (lf 3020251147) (lf 3020251147)) (node (lf 100949364644900102929465414) (lf 6493920524759159963662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011597586608) (lf 8117540274411494113342) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7600770206283894702214) (lf 1026922978548154426) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 8855419042361449857082) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426882073) (lf 8117315071340380995604) (lf 66526426882073) (lf 66526426882073)) (lf 14020088513050675216444)) (node (node (lf 5972959257) (lf 11543085084) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 9372063002007264231514) (lf 1531963) (lf 1531963)) (node (lf 140752254075040) (lf 1153042460952985622) (lf 140752254075040) (lf 140752254075040)) (lf 3293463)) (node (node (lf 10625473221738958618640) (lf 119857371365406) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118211393151171) (lf 6936642381429482881036) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 8117540261217354580006) (lf 2056429) (lf 2056429)) (lf 3342673))) (node (node (node (lf 1187973) (lf 963857190602063902) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 9150566940944269787182) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 8117315068041846112270) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 990900775847329862) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 16912523388) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 136353267253326) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711885001) (lf 990873288056635412) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106302)) (node (node (lf 6107144203) (lf 15301640220) (lf 6107144203) (lf 6107144203)) (node (lf 12685107373) (lf 1130507970812559392) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 8560118000500578123808) (lf 130307497435301) (lf 130307497435301)) (lf 3211559)) (node (node (lf 1351717) (lf 8043744273325080887326) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8117243009348296425484) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 140749300170800) (lf 7315693645) (lf 7315693645)) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 112161729380396) (lf 11342766243) (lf 11342766243)) (node (lf 14698504387) (lf 7010555458514021908492) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 855787288662622268) (lf 8523735087) (lf 8523735087))) (node (node (lf 909820592747806859) (lf 1080958477495304236) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812884109) (lf 1026938369496236086) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832836757) (lf 990869989521752078) (lf 14832836757) (lf 14832836757)) (lf 13872496543863466164312)) (node (node (lf 1243008891927830532) (lf 981902372551442439) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12685041813) (lf 139654620758136) (lf 12685041813) (lf 12685041813)) (node (lf 1810651) (lf 8117306065240637866006) (lf 1810651) (lf 1810651)) (lf 3178761)) (node (node (lf 51129505521677) (lf 1117010363385823260) (lf 51129505521677) (lf 51129505521677)) (node (lf 139650796044462) (lf 1130524465366270012) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282196222757233557544) (lf 8117540257918819696672) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227961))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 927837185984872494) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629901) (lf 8117459182130410602508) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 1153040264479834172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370651179753903570950) (lf 112159112134710) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 9298077849736501100602) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038389123694614) (lf 6125039689778361270292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153058409375531192)) (node (node (lf 963853893275631750) (lf 1135039056419192944) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 9298140911126400680014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641437727) (lf 855766398881218582) (lf 52232641437727) (lf 52232641437727)) (lf 3293455)) (node (node (lf 4228112399) (lf 95668115193886) (lf 4228112399) (lf 4228112399)) (node (lf 13758931139) (lf 6493893502061884063756) (lf 13758931139) (lf 13758931139)) (node (lf 9150666052578913616040) (lf 8117450188125295378468) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227975))) (node (node (node (lf 204805) (lf 229381) (lf 204805) (lf 204805)) (node (lf 11611234467) (lf 139649654702126) (lf 11611234467) (lf 11611234467)) (node (lf 130855776895174) (lf 1153002877996924942) (lf 130855776895174) (lf 130855776895174)) (node (lf 958515) (lf 1153042463637340222) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 13691297868) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 9371972912422530613306) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 1153018271562596372) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153060609606910140)) (node (node (lf 12416393367) (lf 442396) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 1130491476795719692) (lf 103916399648939) (lf 103916399648939)) (node (lf 827491) (lf 8560027928508030550048) (lf 827491) (lf 827491)) (lf 3473693)) (node (node (lf 1297054836638023696) (lf 138549069316126) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7896134315035445444742) (lf 7969660049559096819724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 8117414165925346115632) (lf 1958091) (lf 1958091)) (lf 3211609))) (node (node (node (lf 1253521) (lf 1080950781048127518) (lf 1253521) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 9372080992216517935150) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107619411) (lf 8117360104038119899150) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 140750776680518) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 131955757547606) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6376104027) (lf 972858889681436692) (lf 6376104027) (lf 6376104027)) (lf 17249067261)) (node (node (lf 10404368998033204068362) (lf 17046683676) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 138551150198956) (lf 1130524463755657252) (lf 138551150198956) (lf 138551150198956)) (node (lf 129757741613220) (lf 8117414157129253093408) (lf 129757741613220) (lf 129757741613220)) (lf 3309867)) (node (node (lf 10773348921001831055364) (lf 9371909846634584522782) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012101) (lf 6125039685380314759180) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 8560280138883256778800) (lf 7315497005) (lf 7315497005)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 125355869110316) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 792710506539778060) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194319) (lf 1153025970828460092) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 837765197128482862) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 1144034160575987766) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120960776290452) (lf 1153040261392826382) (lf 120960776290452) (lf 120960776290452)) (lf 13872496543862660726840)) (node (node (lf 1237015) (lf 1144031962022789206) (lf 1237015) (lf 1237015)) (node (lf 12684927125) (lf 8043744298613848326220) (lf 12684927125) (lf 12684927125)) (node (lf 16980353243) (lf 747680007824130070) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 85837127663781805736230924) (lf 1117012562409111580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4765294659) (lf 140750105632828) (lf 4765294659) (lf 4765294659)) (node (lf 16712081641) (lf 1044923081460269088) (lf 16712081641) (lf 16712081641)) (lf 3473723))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 1062970472097464460) (lf 8117540246923703418892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057856689) (lf 1044938474623057980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96217938927759) (lf 131950321729590) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 9150512904345811009594) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804250415255) (lf 7010483405318030360596) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 1677910037) (lf 10603446300) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136297) (lf 8855419057754612645974) (lf 66524279136297) (lf 66524279136297)) (node (lf 12913288357382577569822) (lf 1153029266813255702) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227925)) (node (node (lf 105014166282391) (lf 10603642910) (lf 105014166282391) (lf 105014166282391)) (node (lf 15369609413) (lf 639588119208902668) (lf 15369609413) (lf 15369609413)) (node (lf 892971) (lf 6936804525309719674918) (lf 892971) (lf 892971)) (lf 3375437))) (node (node (node (lf 598041) (lf 119855693643804) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 9298077843139431333934) (lf 12550791339) (lf 12550791339)) (node (lf 1071970524325265550) (lf 675618015739559950) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811091) (lf 107758448410692) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 14362386518) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 119860458373196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384969) (lf 7010609506107596963860) (lf 14564384969) (lf 14564384969)) (lf 14093884496544902529118)) (node (node (lf 14563877013) (lf 139646432886812) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261226) (lf 140754333843470) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 57731139018789) (lf 792721500716531744) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 88521290481808) (lf 9150503881753393463326) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973286983) (lf 5903633720499123699724) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 855780692532379696) (lf 1663147) (lf 1663147)) (lf 3342681))) (node (node (node (lf 1646745) (lf 783720902088310828) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 13690830902) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728707) (lf 1153022669206519822) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 120952588042320) (lf 8121147447) (lf 8121147447))) (node (node (lf 172051) (lf 981896877879017548) (lf 172051) (lf 172051)) (node (lf 3691405347) (lf 125358956118106) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961290) (lf 1153042460818767892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249050873)) (node (node (lf 2214830093) (lf 1080976068271767580) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705591) (lf 1130524464560963632) (lf 69823216705591) (lf 69823216705591)) (node (lf 15637995687) (lf 855771896439357472) (lf 15637995687) (lf 15637995687)) (lf 3522861)) (node (node (lf 125905692565667) (lf 9150611968144450551838) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996995) (lf 7010483400919983849484) (lf 5167996995) (lf 5167996995)) (node (lf 16175177901) (lf 8117414170323392626744) (lf 16175177901) (lf 16175177901)) (lf 3391845))))) (node (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 95669054717996) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 8560009903114404757516) (lf 13893214411) (lf 13893214411)) (node (lf 16980484269) (lf 1153025970560024632) (lf 16980484269) (lf 16980484269))) (node (node (lf 106507) (lf 11543830572) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 16107044918) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 7305766415188206534670) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 990910671586295896) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 1117004866700378188) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 131956697071716) (lf 1466515) (lf 1466515)) (node (lf 137453652033738) (lf 7010483406417541988374) (lf 137453652033738) (lf 137453652033738)) (lf 3195139)) (node (node (lf 6241361941) (lf 981897974504865820) (lf 6241361941) (lf 6241361941)) (node (lf 69823216672799) (lf 1130524465097834552) (lf 69823216672799) (lf 69823216672799)) (node (lf 135255501095078) (lf 8117459193125526880288) (lf 135255501095078) (lf 135255501095078)) (lf 3211569))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 8855355984270085161004) (lf 3288670245) (lf 3288670245)) (node (lf 100344827885064449117683724) (lf 8117414146134136815628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718415) (lf 1153030368875036732) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 981880385204600878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 119859250413626) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106587159) (lf 1153049057485979662) (lf 48934106587159) (lf 48934106587159)) (lf 141303956185305)) (node (node (lf 84023517438318590189256710) (lf 1135026961791287386) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366442385556) (lf 8043744299713359953998) (lf 103366442385556) (lf 103366442385556)) (node (lf 52232909938767) (lf 8117396137233185439766) (lf 52232909938767) (lf 52232909938767)) (lf 3260685)) (node (node (lf 6375612447) (lf 1144050653250650140) (lf 6375612447) (lf 6375612447)) (node (lf 945866985711370435) (lf 140754334236734) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 136905372803301) (lf 8117360116132747804708) (lf 136905372803301) (lf 136905372803301)) (lf 3195205))) (node (node (node (lf 1171591) (lf 3408255) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1153042460281896972) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919587504) (lf 990896377800818750) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 113811198697611) (lf 12483354682) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 8855401027962940342330) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108004270019068054) (lf 8560009907512451268628) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072701)) (node (node (lf 3825410069) (lf 1134993975837704220) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 9372081014206750490710) (lf 16711622825) (lf 16711622825)) (node (lf 17248755873) (lf 8117540252421261557782) (lf 17248755873) (lf 17248755873)) (lf 3211543)) (node (node (lf 104464343359630) (lf 112160789856286) (lf 104464343359630) (lf 104464343359630)) (node (lf 12027664485213765386246) (lf 6124985642184786214924) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 614443) (lf 1153025969352065062) (lf 614443) (lf 614443)) (lf 3211601))) (node (node (node (lf 1253511) (lf 10604306462) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 9298122879135705120814) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 720654011073822734) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023603) (lf 1153040265016705092) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 16107044871) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849681) (lf 117661569302606) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777865) (lf 1153024868632461332) (lf 1777865) (lf 1777865)) (lf 141304358953151)) (node (node (lf 3959676957) (lf 13825064988) (lf 3959676957) (lf 3959676957)) (node (lf 68723570860077) (lf 137998776385558) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 828750297735561248) (lf 130307766132933) (lf 130307766132933)) (lf 3260709)) (node (node (lf 12013854883) (lf 8855364983772758523934) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 7305586270103599759372) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 1153030368069730352) (lf 7584194637) (lf 7584194637)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 7896044227642150830124) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893198019) (lf 738667311011233804) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 990893079400251448) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 981879285692973100) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 963882476215304246) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832787653) (lf 1153025967741452302) (lf 14832787653) (lf 14832787653)) (node (lf 2023639) (lf 1153049062720471132) (lf 2023639) (lf 2023639))) (node (node (lf 10182728842672787832836) (lf 1117005965339246599) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606373) (lf 138554572243056) (lf 12416606373) (lf 12416606373)) (node (lf 68725718605853) (lf 720658410059857942) (lf 68725718605853) (lf 68725718605853)) (lf 3416479)) (node (node (lf 18143888187405) (lf 1144027563506122780) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 103360737443900) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500738633) (lf 87967239110688) (lf 66527500738633) (lf 66527500738633)) (lf 3424567))) (node (node (node (lf 172037) (lf 3473785) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 9150566939844758159404) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 855760901323079692) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 140750105477180) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401540) (lf 102263507337270) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 138550948364346) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232641372183) (lf 8117243013746342936596) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315186392)) (node (node (lf 118208171532435) (lf 1135032459349426276) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 9371909873022863589454) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909873183) (lf 846759199626461206) (lf 52232909873183) (lf 52232909873183)) (lf 3211535)) (node (node (lf 2080563215) (lf 8043555122140730982430) (lf 2080563215) (lf 2080563215)) (node (lf 11953832472922519257092) (lf 17181925470) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 8117414159328276348964) (lf 136904835899561) (lf 136904835899561)) (lf 3342661))) (node (node (node (lf 139271) (lf 3539327) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 131953073193006) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 6936642382528994508814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974965) (lf 972881979425620030) (lf 974965) (lf 974965))) (node (node (lf 7600842263877932630150) (lf 1080966174076698682) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 9298140900131284402234) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1549304248486510664) (lf 6936768486617095995412) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 14020088513050138345532)) (node (node (lf 5973155865) (lf 1080958476085461020) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 9372081016405773746266) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17181671584) (lf 1044917583902130198) (lf 17181671584) (lf 17181671584)) (lf 3162395)) (node (node (lf 10625473221738958618640) (lf 125354929586206) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893165251) (lf 7010429357724455305228) (lf 13893165251) (lf 13893165251)) (node (lf 1941707) (lf 1153042462026727462) (lf 1941707) (lf 1941707)) (lf 3359063))) (node (node (node (lf 1253509) (lf 981871589111578654) (lf 1253509) (lf 1253509)) (node (lf 33538393350157) (lf 9298140893534214635566) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226540187664) (lf 1153012773601722382) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 137455463973042) (lf 140750776565830) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 11879456911) (lf 16912539772) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328744) (lf 138552290541646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711885001) (lf 81370169344020) (lf 16711885001) (lf 16711885001)) (lf 1153061709118619838)) (node (node (lf 6107389981) (lf 16107044892) (lf 6107389981) (lf 6107389981)) (node (lf 16980091067) (lf 1130524463487221792) (lf 16980091067) (lf 16980091067)) (node (lf 129757943210180) (lf 7010609512704666730528) (lf 129757943210180) (lf 129757943210180)) (lf 3227943)) (node (node (lf 55528357404707) (lf 8855401012569777553438) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564270279) (lf 675616916227932172) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 8117540266714912718896) (lf 7315693613) (lf 7315693613)) (lf 3162463)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 113261241024556) (lf 11745435815) (lf 11745435815)) (node (lf 14698504331) (lf 7231916387398939181068) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 7969849227131725791292) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 1080958476085460999) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1080981565829988406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564237461) (lf 78071634460686) (lf 14564237461) (lf 14564237461)) (lf 13872496543863466164280)) (node (node (lf 10268876947) (lf 1080981567239487574) (lf 10268876947) (lf 10268876947)) (node (lf 12013838485) (lf 139654889193596) (lf 12013838485) (lf 12013838485)) (node (lf 14832853197) (lf 738672808569372694) (lf 14832853197) (lf 14832853197)) (lf 3211529)) (node (node (lf 51131384602653) (lf 1135024762163740700) (lf 51131384602653) (lf 51131384602653)) (node (lf 139650796044446) (lf 103360737558588) (lf 139650796044446) (lf 139650796044446)) (node (lf 16175145189) (lf 990879885260718112) (lf 16175145189) (lf 16175145189)) (lf 3309881))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 963865983540707374) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472097464516) (lf 990868890010124300) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419363561) (lf 990895278423507004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81605370723245044590043142) (lf 117656670355510) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155303) (lf 9371864826031473524794) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441748119) (lf 6493974571253223391252) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 963857191877664902) (lf 1144046255204073479) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 9371927887421373104206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364418591) (lf 1153025968278323222) (lf 69825364418591) (lf 69825364418591)) (lf 3326223)) (node (node (lf 6375596047) (lf 7895990176750040891422) (lf 6375596047) (lf 6375596047)) (node (lf 15369543875) (lf 6936615359831718608908) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 990882084149657636) (lf 909421) (lf 909421)) (lf 3260743))) (node (node (node (lf 204817) (lf 1089564) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 8043699246124900122670) (lf 12550774955) (lf 12550774955)) (node (lf 113813011087502) (lf 5903633721598635327502) (lf 113813011087502) (lf 113813011087502)) (node (lf 974947) (lf 140750239809598) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 13691314252) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672361) (lf 9372062984415078187066) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691900403601495359512) (lf 7969822183543728963604) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1153060609606779068)) (node (node (lf 14563877015) (lf 117653515976732) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 846753702403866636) (lf 105015911276715) (lf 105015911276715)) (node (lf 811075) (lf 8117315077937450762272) (lf 811075) (lf 811075)) (lf 3490077)) (node (node (lf 1297054836503805968) (lf 139648580960286) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1646665) (lf 8117234002149041668108) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 846773493277622320) (lf 1958059) (lf 1958059)) (lf 3227993))) (node (node (node (lf 1384593) (lf 1134993976576671774) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 12482723894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151171) (lf 792711606051405838) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 118753564754000) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079378060) (lf 17046757502) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1080961228892078224) (lf 136353804124246) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241869899) (lf 1153040261795479572) (lf 6241869899) (lf 6241869899)) (lf 17249067257)) (node (node (lf 10404369013426501156882) (lf 927853678659469340) (lf 10404369013426501156882) (lf 10404369013426501156882)) (node (lf 1564735) (lf 846767996055027750) (lf 1564735) (lf 1564735)) (node (lf 16040927431) (lf 846764697184600096) (lf 16040927431) (lf 16040927431)) (lf 3375405)) (node (node (lf 11342749859) (lf 8855419026968287068190) (lf 11342749859) (lf 11342749859)) (node (lf 15638143177) (lf 6493974566855176880140) (lf 15638143177) (lf 15638143177)) (node (lf 16175177957) (lf 1153042462697816112) (lf 16175177957) (lf 16175177957)) (lf 3342687)))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1153018271025725452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 8117450201319434911804) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 11677319173) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 1144052852273938486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118761350267028) (lf 990869989656068110) (lf 118761350267028) (lf 118761350267028)) (lf 141303956300009)) (node (node (lf 47830836387863) (lf 1026940570734198874) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366442500260) (lf 9150548943038434689100) (lf 103366442500260) (lf 103366442500260)) (node (lf 1810637) (lf 8117360108436166410262) (lf 1810637) (lf 1810637)) (lf 3326217)) (node (node (lf 1302559) (lf 1135026961187029020) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 140754334220348) (lf 13356277955) (lf 13356277955)) (node (lf 16175145161) (lf 140748226543648) (lf 16175145161) (lf 16175145161)) (lf 3522875))) (node (node (node (lf 122887) (lf 3506557) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 7600896323561772761134) (lf 15637749925) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 972854491634925580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347121) (lf 140750105591868) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124972175) (lf 131948911968263) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 9298086856935755857978) (lf 105015105904807) (lf 105015105904807)) (node (lf 118211661586583) (lf 720657309608706068) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 2214797335) (lf 918821190502694940) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136281) (lf 9150566962934502342742) (lf 66524279136281) (lf 66524279136281)) (node (lf 12913288357382309134366) (lf 891795195900248086) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3277077)) (node (node (lf 105014166282383) (lf 963857187447685150) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 1152999579327774732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909411) (lf 8117396146029278461990) (lf 909411) (lf 909411)) (lf 3391821))) (node (node (node (lf 598057) (lf 131948911755271) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 9150512897748741242926) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 1153003977508569102) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 1044942872669454404) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526761) (lf 131955086458956) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711885015) (lf 846758099175309332) (lf 16711885015) (lf 16711885015)) (lf 14093884496544902529086)) (node (node (lf 12416458905) (lf 12482723868) (lf 12416458905) (lf 12416458905)) (node (lf 1126003273486450858) (lf 846758100450377748) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 107598678076773038304280644) (lf 8117360113933724549152) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 2617548835) (lf 9298077834343338311710) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 6124994649384040972300) (lf 7047028807) (lf 7047028807)) (node (lf 1126030764565676202) (lf 1153025970023153712) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3359067))) (node (node (node (lf 1646761) (lf 94566925910060) (lf 1646761) (lf 1646761)) (node (lf 103915728511147) (lf 13825065014) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 7010609502809062080526) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 1044956066809086032) (lf 8523800663) (lf 8523800663))) (node (node (lf 188435) (lf 1026932874152804428) (lf 188435) (lf 188435)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (node (lf 1126020867820241098) (lf 140747421237268) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 17249050865)) (node (node (lf 4093911069) (lf 1117004865827602460) (lf 4093911069) (lf 4093911069)) (node (lf 34638576082975) (lf 96763667791920) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040648871) (lf 7305793446681575456800) (lf 16040648871) (lf 16040648871)) (lf 3359023)) (node (node (lf 15369281699) (lf 9298185920734395400222) (lf 15369281699) (lf 15369281699)) (node (lf 6107537483) (lf 720652911562194956) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 846777891324133432) (lf 16980484325) (lf 16980484325)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p25930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18742ce86de9f5f01342624fad85d63e5a6e3cc8f0552371a7d5c68909be1ac27d4c479093d3dc620980c5012913be2778f7089e313c42a84fa78c3a3e9620384589f4711ec3374e45991a39242238e449eb718747ad4fa19d321fea798c675049e3ba61c086150cb71adc32d4799806e00ec7d046ed8cea17ac365c6b70d95018e47686b700763e1449980631f1e238c44285eb0cea22c477488c504960d9c79886ed11e61e6422746ed8d0a1bb2798c2fb1f1e22141b3824b00763e1447186750bd61adc1bb8f309dd33ba412e830306c13ba63438ee88ef7206c3bd4ee98c3e16742c282b71dd13e8627484a29f3f00d401d844080c7018c00b807104363e227cec03700723ab27cdccb703062fda65ac61d08b51b3635b86cc97eb2fd40c18cb49f1316743438f889f3333240c18c089f2f18743244ee98b3a1864322465b8d963ba432d47c390361f0a7cac5290db93e4e0bd818317f53cc61a787999e621e627c8c6bd049e0de41a74f8f806a00e4171825305353e362eb8648904720b423988228eff21143bf42b5856a0aec1b04f8b8c3a190a376c61b0dd93e2630c85849f0f138c3574f858b4e15ba7c1c4df0985200640d88009f0313a424f472d807e20c439680b49eff1b0436282bb07313df64e08f7b870e29da38cc8250e3201823e4c46f0f9201827abc0611eae07ca7bcc6750bd61554191832103da0d8c2b086cb1eef1ffc416883a9eeb05540404f738fa61d1641887449ee313c40404821907220843304f6f80c21c64412878905b93d860e78f610e913db63ea873b90661cea7b5c0fb024d3b1e3608ec69ed3055c098478f905a1e3a7b3c82d1047208c33047d7904a1f5a7b2c7591ec720c43964f61904a1d72596cf61165a2d027b0c5290a662cd27aecf5d155d1f1e3e3872390661c8a7afc16101ea02027aec37d15153d6e2d886429eb313a43584f578ec61c5a499c59d12653d56334849c8e37018438d87d88f931f2438c4f538fae1f2641287c89267174c3214765904a1d92498c931126602027a8c4e3098d2cb62968b2c9e9f0b8c7a6c61f059d3d2e24083a507a93d2611381f29e8f0e941cf849a9e8b1af41be8f229ddb1afc77647d1905a1f4274ac47b1d29210e30685290cfe3a6a3cfc7a30f3d113e35e837d089d1b7e1e985828cb7210c3cc86b90dbe196c1a74f439d6620d27a0c2d3059530561398c149e7f101c21b4f3d87ea020279dc40b08f6146c2824f1186120c2c788474f90621d3a79cc75f1e6f1c6c0304795904a1e5279ac7db0f2f1fd43cb4f3388ea12ca794c4db1e513bbe2fd86428e271c4c36e480f8c1a1b722e4c80f0b9120de34686ea8e1f1c3c41b47e188be18d2389c50f0d76210c42387130e1e20d43f08eef0b761b3a77ec6bb07fe17c477e4f318e2620d43654f2f8d8a09741c686290de6199c1b04f2d81921162795c3bd086d3c7e78f87d09e5311e426347df908a1f7a371c6b90dc53c9e30986e29e4b186c3784f238d021b82264c47d08fe00aa179c6c5071e1bca177c2f300ee0bba262c4c90cca1312790c6150d721a041c286de9e3f20b44244f1d8826103c0154f1b847208cc2b84e9b9d361b72405c713101617223f3c5c9106a211440547118e221f9a78cc50f1e293c5e2f8850b1e2b14b435c8eb10d9220d438987df10863aa2758c52d0802184c35c864f0ca61b7475884fc9e2720e43f04f11882e10540154f0f881a10240154eb19d621f82786c3710c0e0a62785c2b705e93c2633f85330db93c1e41e87c190361f02782c5e908be0fec04d84289e0718cc780c8371072205277fce9910253bf6423870f0fc2210c38988350a161b2432984fc9df7183477cc6b90dbd3bde2e785709deb032412e838b059d3b5e3018ed69de73ba44214ef184920b54157480d901a1722773c6e51dce0aba777c6bb0a1e13f432986cc889f0bec1a742a58b7a171c31a82a5089d1b7635c86dc9ddb148436947bd908621143de4eeb8fbe3ba642288348f07206c3c14ee78f06206c425471b90221c6a772c04b046a0adc10d40a7806a0a240534179890214020bbc179000e05da771c0df0399041608281030cdd3b8630f80af014e17ec047825f0bbd35b6333866d098535666b68d590462358a6b6c22d045e35b276fc03702b6020276ec57f0bbd3b6e0f082089b0301341d1840707a935fe6bf83db07b236026bfcd8507c235fa76cc3ed086d3b5e36282570bbd3b560b183f71da13b4e31184070bbd3b261298ec89da3012c11b80809d9f08b41a04ecd8816177a75ecebd05b13b2e0af81dc9d9318941664da1809a0fc40404d939b4218bc6c94ec78d8a0e5a762c6c10d1619ba761c28f1d7d3b0607881dc9d7f00d40534ebd8f0e1d8e41987628f6320c43d84ebb8d721a041c386e49d7311ec75bc51509ff1b0c27f4eb584f6171c215445d8c561172759c8450f313ac638788469d2f3a5c2834eaf86ea387213dc5f504f53ab618183249d571d24412873084ef07b416982769d531ae430984010dba196427e44ff882213fa74ec6c31d393a9e1038ea5877a15d2751c8470f3720e43cd427b813609ea750c6b90fbe1f84389870f106a211c36485b70db93a7e39688310f893a7620884810a0d3a6e2e48847101b20e44064e99908a210a74bc487091200aa74ac51d09fd3a4e03a807b05ed) (q (ReplayFast.packedGroup 6 0x41aa79ec03b1e79425e1f380e70f9142563fa8696a01714a480550938992127a848c5b71df111b604480b488d311a402c846ca11f0b141cd508d8c3a11620adc15b0649422e07782bb1efe207a844c07d00fe0d2a841c0772105421e0aa834aa10b199c33684c6a10701d41a550818fea212283fc1df03e541f615d80ef05d94036181835f201a0d6a83dc36b20f317cc36750779de61b3a83ac09b033941ce07880aea0e3054c09b506f81da0342836c73b0e8d41ae31185dea0d303ac05750678c2a1b92832c1af18c9418e1b783030daa17441af50618ce21b3282fc7270e7d41761ff842aa0b719e437050598aaa115a82bc5f10d9d41560918336a0a7175c1b050518cf240f2412c61510491b7e311868f0dbd413e1fb85b4a09b0e1c3fe504b84a60a72824c253059d411e12985dea08b0ea421d4a278be2289a821c68509d21aba820c629071a1bca81fcf1d0bbd40f63648ef30dc140ee2f986c8a0731a1c2c44fcf8be23f3a81bc151026140d6181835ea067081c2b84a278be6289a818c30306b5115e30b8456a05f162c2c2502d840e15d279cc6611069073679c81cca0573bac75450298bba0a72813c157026d409626d902388f21272810c15f0695407e1da849aa03b0c0c190501b8522177a80cc1530261405e10390158c0615d2809c36f0db1404631585de86b3095c1ac500f860619ba806c25d0735402e33c86710b814026423870f0d91401e2f586750d91401604880d2a007095c1ae500184c23ffe13184c89ffb023475f4ffb83f60a627fcc15f01013c7e2cc8f489d431a2c31086ea8b833a8427e85bb0b821b2477986dc89673c7c2594ff79d3213f42e086dc9feb162c1e085829fe711ec24d4ff19de61b2a7f7c6250b053fb61cf83d49fd7188434583ef07ee160a7f4c6210d1616242c18fe7847216d27f2c5eb1e293f8e23c849a9fc308e410d4fdf9e2613f27eec1dd0aa13f6e12e82d09fb317fc2b74fd78a3e15227eac15502611dd63ba87169fa709741ac4fd1840e0c7a7e7ceeb0da1146e23d851b077a126a7e6c7070e5d04a60948fcb8e8a1c2a7e4c51f077a3f1e23c84db09353f162038f2b8c02147c7954fc38c023caa7d1c40708a93de631488369ed717c43644f498c020ef42b74f238bfe3bb2778c6711dcf17c42858ea91dd61b22770c6050a4a1b4a754c4750a163a5e1ff84fc908b100427e448189021412421c5eb0da120e631386ea90671f44258483181de034222bc2490b9104862ea8456823f047c09087050e1520b635b8f7890571ae442142a58c2e0a92412c6b91dcd207e0238fc2903700d477048198d863a5a408c52d1d5120263618fa2856b1b1415a480780823daa402c0311e911ffe3088ef08ffb1ae4791455f8aaa157a0fac03103e907ce01881f2876300cc1d843af80660eba1d9c0330765028601680a0813b00b404e409f805a027a094c0410251049e0208126825b0104096412b808204aa092c0410249044e0178112816700fc05940b5807e02d205cc03f017102de01f80b6841f010c107421180860842106c043041904560178114822300bc08843c5808a0f121e3c045078d0f0e02283c28dc31ae4370477990721de23dfc8390f7d1fe641c87fc8cc3211433047cf908a1f3a008c81100211eae40887aa8ee320443b8476790221d9a393c8110e4d1f2e40888048f1720443c5473390221cca3dbc8110f951ed640887b68e13209438447a9904a1ea23b7c8250edd1d2641287488e7b209439e47a3904a1ed23bec7a30ef91d5e3fc87568b93206c2e447f7903620623fac82d10551fbe41687fe8f431e843fb47ed8f421fb23d7c7a10f5d1f763d088088f9b1e843ee47bb8f421f323d3c7a10f7509463fa82508f1b1fd440347758fea1e323b9c7f50ee51da63fa87688e0f20cc383476b90661e9a3a8c8330ea11c1641887048e3f20c43f7471d90621daa330c81f0cc109463ba825080c31c7c03047178e3a018238ac71700c11c2e38a806080231c2c008470d8e1a0042384c70900211c1e38380109e4f1ae4793434f8d7a0d3a364c6b70d911b4635b86d08d9f1adc36746e58d721b9227ec6bb09f915862aa85608ac715542b145658aaa15927dcc0471f713eb62fe8fac9ed301247b44f9f8bf63e7a7a5c04d1e953d3e1298f4e9e4b1b0479248378d8220da053c0f3014d3c3612b8f0c9deb18ac77a4f098c263c220bcc6c302f13b6e1198eda8437012c10d43d5809a0f52377c6c10ddd1bc636086f08dd71b0437546f38d821bca104c0390411140e36185028a031b0c28043618d8a0d82283c6c30a0d141636185049d2b1b0c74a46d78d7e1b5a056c035015902a601a80a8819f011c06740d3808e034a099c049026504d602481348273012409c4137809204da068c04701a1032e02380ca819b011c06640ab806a02aa057c035015d04c60248130877f00ec1df43598d8a0d621adc6c506b50d76362835c86bf1b141af46d98d7e1b6236ac6bf0da91b4e35f86d2959f1adc5674fb38d6e3eca79dc6c31e753e162fb8f849f1f17f47c747058e0a00427e1c0cb01223f0604985de821f0184087873b0e2d3efe5878a5305aa288a7dec26304c219bc241848500553eee013801f08313ee604980cc9f6f011c02582cc959f1aec35e8ace9f6b169c3574fb38d761ae45a74fb18d12) (ReplayFast.packedGroup 6 0x514859516f811a023c2ef4f3589b23cd41a2516d8ad60efa8b5c449035602d28b4c2ad0165459e22380b4a2cb06bc236410f805e043a8b1c02f02920f9c087516183764352492c5fd124925064a089450a5a25228afc0eb1d7d457601a80f10101456e3b587b28de7189c37950b786e642da13ec45108a6177a13ac2750b7a09f2394c3f50e51456638b87970681455e09f80ff03423d84092515581fa061c8a9c14902223db67b684d0a2a3087c0ef81f4a29f091411e8570a29b11e426f849ea0db04f407d81b3030e41b2001c7b51e6e000c1e1490f81ca243a897d12f039d452e04480b2a29305ec0bf8bcca28f0a6414f80f301513df67be8ab1151a0dec4eb4f7d9efa0df41c189bca28b1cfc088514381d6022c0655141807200d414f513f87221bca0adc15b06953d5e0ef8f56a27b03bc15d82f4a277181c1b991398a421b6289bc01b00ca02a289ac241069544ce04580ce9d4f178c753513182a606f40ee512d824e449e7b984d0a15b3d8c0594ca7803e02a249dc0bf08b124961758648921f1c6489547758eea0b621fec2e307290eae2f683ab07fa10aa38dc60d0cf23be2002c041000a317a2c0c71b09a113563da87d88323180c2b7404f82ae42b2002c045192600140218c6f0976327465284d50afa0f4c7508ca7009e08dc63e8693121e24ec296892500a714540bc404f808a324c0218c6f0afa329c00284bb193a13540278c6b224e0642002c04318de011464980050b0205540ab8c7d193a15f43498ca6800b001402885810236014c62a87d50e76044a2c0c04318de01146498b5d0b01014e028805302ae136464e44d5808631bc0228c93000a01445ae8691225a315408987430f9a13542be858102aa055c35a44d5808a324c0288053094a12ec26a8c9ca25b04040a88135097e0c447d547ab89a20ecc3d587d88b0304d42c090d6a24f010c6378153008a324c893834a91d704d425fc4bf098219ba0c8cc7d0d2623aa027c045192632945ae84c121ae12fc33784a5193a010c6378005009e01441e9857d224e3a84653912d0d2631f40aa8131061a0c440cf8c8518aa07540c8912f8eb61cec088512d809e0144029893b09ae243c3eb853922571d740ea51298202054409a51278afa1604357512581e63afa891c5891fc2160a890c575047e15ba875c67321d536c66148db104da375a21dc0f30875447e350866ea23b012402381c8a2333c4488c511ba22e0d7a88cd11706c13c463368f10a22f17741308263103144563408ef8a1c3438441351138d1e4432888c49f086212723a9c7330ea5443e2fc836f0da9443623c866e9f9f3aa42858fce8c9b3fc436e464b8c9a172c325510b82a604ca884c6c91dd62112883c155026d3c467888506a20b0f4c34784c29f2b19fc7ca51038b1a1a52880c58d0d2d43fe29286d8a1fb0ea42af50fb8f3e213c77c478781c20b6404e87230f0d20a64148694a1f30c1c0828324a1ef3be42e1834ea1eb1a5c3fa8816a1e71a3c2c150f18b2e186432144e583b213942a848378c3620da876c1db0aa143a61fa83bea1cb166435950db8b160b4c319502d8dea3bb27ffc24506953a9e30686790b1a436c77c4a698cda433c7ff835e94af182475348098bca202433a8a570d9120264048a6906d228f2536c667063d29a62f286cf14af143c2888a571495296e872884a94af3cec52248098bca20241b186cf0d96142428785110ce2293452b847b148a29661de86010aea0c742504a5794ae29b41de860109d215d4504c31d094522a623d85009013179487685090a1e144450486cb0ce2296418188a914ae296c343880891530ef43008575007207fc53488a914da13a424d847f1e1e43a2534c40b086d29665348f3b14b12826288850f06d6293452283bd0c0240b479d8a08a1db179436786c906d6193c50385e50c1a095c1ae83771df2212c3fb90ed0b1618cc1698a4d21df081c3018298a1db43b41038a4ca1db433452647f98ff2205284ad095109143ae2c6855e90531fe4414481d9d323be23bec77d103943a63008436a1cf0a8414e81fb04b200aa872c7f70c65438e33286b2a1c33a6436e50df8822140a86ec3bd094140ce3019032a1b73bfc318506b87aa360483550d9826a435e08481070cdd435604580eb1d7e02a484f80cb080e18ac823400f801e001c22380b521a70f0c868c7a70e6d0b2e31282caa07303ec0894441a07216d221cc4410b9e10e221ac435085e177a867c30904c20d7a3a0c7970e8143363018570a19700b4071870aa19317442ee843ca16703f40bd811088b70fd42fd90b28243048422d50c7808a010469f50c58c421bca858d0b10ec10036092800d0419430e3138fa4a183199424e50bf8c520e4437850bd8b96175421e50478c12411a85dc7af0e853a463178e909e07179478150b98b9e177414c50b78c0e1b62356c24507ee1ab42da50b5891619ba859c567077d42c638e820ea15f03ec088506d822241b440342338466086a394c56b0b69016602e805900be07cc3b487410e520444003809ca157017402c8009001a42aa856c4bb026942ae04e905f022142a607e81830221429e39987f2a14b1a3c26350a38ed21d02850c085016a027c391872e8e4305d43a78720a13f022c07580cc8caf195c32f909d9df2426e751834e9e073c0c36450999e3a))) (q (q (ReplayFast.packedGroup 6 0xe401b8324a40f054490352a7907e3daa952c6151df14a8e30685e51fe1207640e88348caf171432b52a1810a035c05051f38c3e47ca94fc3f109894a7611a82eca5371a3437752998b2e191a7e5cfcb024d4a5e1c886f2a52b18842c152938d1a44fa948c03b007215d2947c68d098544fe314913e84ef17dc32382770ae14a362cb9032a5173acc32f5289a39619ba32fc5c50cbe0d3a943c17102ce2682942cd770a8a38da941c30306c14a060c18c02a0ab1a0c82a527f8b160ea42b7527d87d211aa93dc303242549e63438582a4ef0e2c90a52758cce1aca939c3fb0b9149c60d78c9ea4df185c2e4526d809601342c4526b8bba0a6a3b8c20d0ee21d2a934c0c90241499e3e3846aa4cb02d47b281cea4c703f4897526186ee4312653c075194d2d0e22f8b42a4bf105c20a91cb005607ec18f525d8bde157a92dc6192155496630792568efb18ac20885de8c6b1df431a525788be18c23fcd0eb0ff218c292ac16f13f5483e2c2920f0b11494e3c187f7055e18cc817c20b205d47f618291fca4a318843458584a3fb09548fe524f8b9e177414f524d807200d4012524b880e10f2924c5cf0c8d491e04d85f504f1491603d807505d9490e6b081b31a05490612082ec88330e8420c523f84ae0c0c1b6835ea47b0db480147e18c1e1f82668ccd10306306a91dc42d0866177a91cc689098d48de6b5817d184148d68b780a8a467178c2c690eb0ff218ca918c4071e5948be07980aea45b172c2ea8436a443181479f51b9a3720d7a90fd221243d48ae3088632a4531a1c2c2522783fe07aa912c38b06b9488e03087bb08d501f603c807d03b948860c38181196d487e6af817b19a1336666c818318410f4602683d1005548760ab8132968b03d40ee4b39969a2ce42938b44a43710e421e803b1e1d48661a58322a42f03bc17b52158192071a796c62b1e59484e12e838b06c1484620385fb1f4e457c21e4fdf9f2a11d42948fdf108d483e1f885b49ff709547fd520d90021fdc2b0826b0c65482e2c5833b0d2d48262c5863286bb09741ae5207820204ca902d107026e054419052038bd619d42b052018816140a244c5010a06122420b802a890f121c20a8504a3ff056c18f51fd83f607aa766c5fb1d9947ee2c590aaa3f3178c2c688010fee43ac20e8630a3ef163484a871aa3eb09142da4a5b8c1a178c38d858d14b547ce12985fd0bbd47c61f883d4a1eb43d43195147804209548a351efa1021c6a7f8cff11df1047e020811e9e6b053c79a50098bca402284ec5e5213944be0a2912e868705041a14003808a000a84bc14d212d3ef63628fbca1f71a0487d4eab835e3aaa7b0c0ff1ec1467606e919ca14f022485351b78cf246da007c0dd001d40de08090368caf16fc32b51e985f647a2891c62122454456306911489a7055c26951dd87ba4772849c3eb212547b60a38114a33f03748cf516781ba459a8b5c0dd22d545d61f69174a0871bdc82151e582ae47928ddc36f237546d620691b4803b046400e4729847e1ca28b6c3f522d941fe10f907ea1d7178c87550f18bee43c2513c5e5144d201e09e8806a15b036c16e90ad0f09477e07591dea3d71bf477051bf8dfe46fa8afc08b22bd001601f8004a26703ac89950c58d16431287fc60521fd3fb61f68fec926717344994edb80723b6a87dc37d21f6113a8f4c24b06fa0d3a891c68b224540268049114a3970c1c8e5509d9fe24452825c2e3209516f62db85bd2139479e12185b4a3cb12f409a44d3896e04d2267c4cf00ba134a8f1c3e701d21c2a8f0c4930cdd477e045909f0c56032a26ac4a923ba135426851dd895211141e151db8082050c38c51d98c3a0bd28ebc25f058e3f028eac61d0c8e474e2e78458a3a303f40a481870221473e0a78718a15717f43235093829e424a74fce9f08d501668558058a39b172c2eb82988f171e2c3af41e983d209928e5c3050055472623c868f09b6131a8e3c029041108ce0f08232a38b17c41ff850b0849403e362900ea3870c141838f1c903f03bc40f4b4387f6109259bcf010c692cbe33286b093d72cbc4fa89eb0a4e27ea597cb37165e14bc5a14b378a6a14ac59b51c182b207728dfc5f91dd93aae8b280ff1d5546f62ff86d8a3770d748dcc5d10db146c68d88436a36f19c432651b58146096404a51b3993639dc2238e70a363182475f8438a35f199428250af827a42ba8d6c5f70ae10d0e1a18797024946ae04291aa9827035c6094ea58c023a928d5c0d7013d46261ce9188a35311148c4453b89ea14ea8d3c07b00ee07728d2c1df0419468e01983e11e6d46861f78080a33f02248b3519d836a459a849c69309b11e9e20d846a85431e9c0304297833e0772012c2970ba20a8200ec01f003a005401290929d573aac092519b82c245727b6cf6d2071456e1e3915b076546660b1834aa32f060c8c65195886202a28c9c0f1015146460788ebea14f037422484f5016a429c29e518f81c6107c04f518d810e027a8c5c68d0de546261ed83c29ec304fc0d08f61024d1e5e3cb874ca143035c20f84492141461e04280d70169461686b8132a3070fbc1ea5181811603ac054517f847e368243dc101026921e643d8879010145f631386f0a2f7005400e8080a2f30c3c33747418e8204528bbc3a1077d45d61cf917387aa45c63118584a167) (ReplayFast.packedGroup 6 0x480c7bb9006a5fb484c52a52f9815a457c0478458a5e349bc57852eba5d22c12973c339258f25d4963851525c305bc58252db8b1640cc27d52d387fe4b2e1fd8b051d722bc282ec50d20b9282675283bd14114b1e0b788a916094a9630f825305c64b1c16652998a4e3f3a94ac5fb0c914a3607d810ea4ff0ffc2e450b1843e42c23bec6c30ef93b363618ecca33b02248ce50a7836e429a007c3db001d10c62fb8430a4d319fc96944d38212134a8a0c6f52281497e6d08081008e0482905c0770b6947ee2cb8f48a35f092c50351418a321b4c2e585cf235e1baa81ec68b25293e460918d369e8b1be44b74e958dea1be45874883856e4a72427c6210d1608cc2c248378bfe4a423f0c071007200dc037834b064d1b661d4858b1fb11a7637c88368b730bec7c844fb961616345884481849e0d3a217c5e70fc10ce627d8481085e0ce47a2837d0e3646fc97544fb885e0df433e83391df2184c38d92e6890310bc19c837d0cfa3be4309871b25c64b9a217c42f09f6120421784fb06720df433e8ef90c263ae457744fba5c24c041b4894c89030ce433e8f4506fa3be430992a51606294c577852925b62be41e9c3d324d110be1be83390e36120427d85b90a2a10ba2f6cf770d9113ee1be83390e3612042dc88a9085f10bc27d45b986fa19f419c8ef90c262bbc981896689f725ac9818b02890319c43398b0f251a2c22217c37d0cfa0ce47a282fb09f213d42dc92f0867310bc24082fb0cfa0df4424878f0672211c3cd884f237e14848de86d90b9e3a5427d92cb1106286c50f92f9143913ee42a896b12de4be44b64481909e10bc3039138885f1204970930106d2253424092e106d219c4423870f10921fd44258801109e0df433e82fb0d7a17b44b685550bd6401c7b3850908e6208c4b7869d12d640f427d896512a20b8c217469da5c20da435e82fb0cfa21241be884f0fea17b44b6884b1002211c38790070a12208c4b785fd0ce215547b384730bd64c1c4a8825305c60a640f6927f0b16480a2f6c85b0ce2295c9058965207a25aa253c2550435120697988470f3625cc9658a2311de21243fa884f0cfa1a4423d84810ce62c2481990170c0645041dd858b0676420c8a7869d1dbe132c28a849c890311ec2408af9108e1e6c4b992cb144623bc42487f510962004427837d0cfa0bec35e8515260a121c9058b090aaa208c7b38b0f094e0cec4258f3b1612145423d86c311de23b457193090bda0464529925f23e5129e3fa878f0cfa0cdc25391faa41711ec819920b228112069798479108e1e6c4b992cb144623bc476884f0d22136c28a8481093a173c2ee811902364c2c89a925ea283081c80b860314ae3f448a38327060e12648a043bf873e0efa8fdc6990d3a19cc2c59033161113de27b92fc9f6f1834318442f84a6187c7db86090532080414e80a5249a10bc1dc84cb23f61a5293fc61f0c8d10c630c9298885f18247fd924d0c3e094c7db8299053a080405280a3086210bc323858b0d2a132c00e849f0056046c6d083a6a1fb191c21b858b21f940fe30e903ea25b050c89643398086010419c50ef8c6249fc21350dba066436c87752f986fa1c6c42487f51096200433e82fb0d7a15543398a5b23ee3a9c87591031ece03a419f833d07c611d42c043b9893612741dc92f8a6170a640fd9141a2821412984c49d09424bfe27383be89f70bec35e92a5109613ec42452738be249ca2f6c5550bda4bfa96dc37d1e8a4b6c294853113e64b7c4f444fb9ece13ec97f503d8be2142c81e84f90b714c1e97f930587f21412981c36925c14c061b392e090471fd441152ff8d7a185412785c890471554339882325f54bf635e824b0bd2172297dd0eb22060ea4265849aa20719cc881520d8ce6483297cc11b01014bde33985ed0ac14bd626d8548a5e74bb44b952f19e8a14a496f8af8968314dc5a0484fa5e20d8c970884f12e54bc61b1884f25c24bbe97492ed82de2c0a974c51511514b8633e8671089d213e42792e525c1213e1b191e90f3e213c7a2824b21f618348df92e925c64baa858c1df216207d2975caff0a522bd496fc47925bd4ba61b1824b21f6184c30692e7a37e2baa972c51d11514b8e28e90dea5c30dcc4a6816f14354b7e26d9104929f28b40b7894ea5bb14cc57952d984964b6296dc6130a5a1b92969c6130a661b92227c2fb06fa16f4365844f25a54b6630690fa87971a3c1e584c28b07167c34786190796160a96bc55905fa198296ac24905aa491a969c5bd1fe1113e41a85c31d66113a879c62521e54b4608381388c8b17f43224821869e3d0c368481d8042448a2dcc8210b7216fc40e86c88ff316343fc509d8c1a4272906c58d24194b3e2f286c89e73155479c9006a59b0f341d352a5870a4a92965c36523d13fd612590fa83a70fec3188ff5089907460e8805703a54b2686b8138a58f460414d52c582aa04d2804c60d20114afe12792bea123094c87748298b1a20a487548218d6e20847b3884710764242961c679101d4b063068f94a57f185c1fd880aa4df100493748339066212295ec615236d4aee2f991b6a123424436452b9a266071a95bc6130a721b72774c367049617cc77452b58bc61722959c23505e145062ee8415082e450401552b1815a023c28252af8d1a19ba956c3130cdd4aae0bd8ce0a553)) (q (ReplayFast.packedGroup 6 0x39d67428e75088e329228bc6130a2d4c5e310868b24d912262008fde890f121c24452798b3a49e28bfc03922fd4c561f7804f0976009c1ea51478c0607f48a35313a06e131a7e6cfcd01694c463048f3ea4cb063c0429264a61f02a405785fd22dd4c36188911284230cbc10851a1809a4682966c407076a4b3294cc1fb25314c2e1b3824b07024c1e30a865a8b87170c92353058a163daa746c5111d194c0e0d18c8c8c6b179c30882d50c6a491a944c6550d95105e361841725114ad62aa92b4a5fb03bc17a528b8d7a1b2c41e883525163b9a3f3c5550bd61f9c376509b906a1b3a84ad0951069196e32d92fd0caa426a97ecef90c9e196a97bc36723d14bc61be9114a3e3179436550f78d0243da2c2c5890b0a0e8c8f852db847e0822969c30904c20d82965c325064208f481052bf876e1282953c4750a5219fc2e0529d807200dc191521980e200e401b806f24314a660ff8f439db616246fa858489033d0c240502f8c221794364883d0f060b543ff902f1e0511860218460a4df3d0c376525d8aaa497440990598c1e416222bc55508ad412e2fe904aa4bb1af495f52578ac209a4319520f85024492901c36912e947e62ee8436a3df03bc15c929c823f047c54651398cf244e287ec38121f947661c38a82a27347bc88150fd870a29da84ace991e4142062f9838506d63fc282cc58d24ad411607480e304f1404674285471b1d3fde3ef8ff69fa30ce45454fb5a3f23f7a22bc5ef08ad3dbe1e684549eaf184c30a8a3e9ea33bf48264f498cf24b0c84091029ddf19fc4ca444f86ce113a6e1cdd519020aa46e14ee7849e49ba3aac7c10ea93b4e3408a889d9b18343714ec18a563aa275ac681089d37d61f8823f0b6931ce1198201241d23d6309852d0db91a6e200869a8ddf0e3c37748f18cf2425496148238c4e115240fc60d0a6e19fc36e46b38d121aca3e4c0f505ed1df682f90ae8edf0ef421c47578a1a3f7a34dc6131fbd171e3068fde8b2f19fc40745918a1e10c2283c47b0a0d163e2938ee68adf14a4773451b8e023ed228bc6790db9096e12d877c89f71c3c36744cd88f23d42232d0811f29118610f8f56801b1d243b7800c875703bc40f91d901a10cfe09b81310d12435a194c30b06c10b762fd864684ef18e48b7411fa5ce2ac4181811f162e0dbc1af85d1227109d62858671107a3daa08fc11f12e906762958ee6823f4b9c55886c5033a09dc51282570c1209d408f8ed315e109d60ce850f1e762c120f7c11b1d81047e08f8b110bca19c4364883d0fee047c588860f25ce2ac413b8a2504ae06742f281ef06c6436c13a427786d607ba126c25d202107be08f8b110bca19c4365883b0fea067433e81ef0d2a132c12682759616147c41d87f5023e2c440ce81ef0ce219f434b833b25ce2ac4181882d0232046c41e88010d8e1a4438186b710464bec194847b08f22c1409a850f1a99093636386910e06146c582850f0a3e282471d41ef8b163d2427d419d95ca047c58886710a223dac41e87f70ef61f042f288f511e24b4c0f78af11d722c141268a2506d6026c21584290752119c232819d0b1613ec317857303da09d20cec6710a223dac41f875710761fd433e86950d2e0b7419e91a30b021d7c39f8ee70a5607540b581130339093633885111ed620ec3fa883d10024b9c558867d049a1a5c19d830306da0c7c7e881ed25ee2c2a126c11f25b507be5888f050c1e117c5a18a250c620ea42c5819109f5047e33886b725ce2ac436288f511e218b4181827715ca17c4288923f144a0dac04d86d1107a20ec41f88010f821dec3fa8757067e0b742668b0b0aaa480c1d5925d03de07c41d483ad22262bec96984290a2e2bc494c845708c22c1452a8f6f0e16145423d9213248e1c74250900f13ae0934107856f206e047c2bd8d1a8adf31149178df48a2f14442f8836b0da220f43e0809b25a610a43bd88f511e2110c75c87c9160a03a47e792470a56092497e89d6899b026c2fb859709990cfe04d858b067e2c2c2fb84cd8ade15c41d481ed1d690cfe04d858f0b220cfc2ae905d259610aa19fc09b25ce2ac4181862d0d8a23d4478867d04ea09ec2e382490852444c0748afb1ede0cfc266869888771c4495342dd8cfa0cfc34d814d0292067213bc6190bf60b749829303144a17cc338836b25ce2ac436588350fbe09dc52a825d0bf60c0c3628ed31d9a2bc4582911315f610c623a8527108909de2fd82dd260628942f9867106d64b9c558843b0d9620f43bd86b70d8a092421886410a2e3b4c7668af1160a49bc2aa82771615145e28f90c8886320042fd84310c8e2c2c2c590590abe177482242dda60628942f9867106d64b9c55886cb10761fd441e88010bf6106c31686b70d8a23d4478867d22be18648b78ebf224a035407884310c8e2c2c2c585552406157c0f886950d2e0f8c19f8f3700c21c643af87bb0f1211c416e824920b2177487e8517160a3e9497842dd85ba31cc6ae81a303a910ee30c8a2506d617cc2fd86c51dde19242c5843b05ce206c98286d1107a200428f843907520ef4983443b8486162c512836b0be617ec35b8a5505da03cc98286d1107a200482c85dd0876165c1d49307a4ba2c2a982c5090a1e10f42058b04a0b317ec76985970bbe2bc458583f920b14c0e973923f15614c0628f854e9eef) (ReplayFast.packedGroup 6 0x20d474c8893066a21fc45b8f8f117a1a563068f950c7b15bc45c4335906a3a6441d878f0032224c340863d06fa4bc417d833504162d9c7c488948c7b231431e88848cc301bc038834a866320dc47142f191b23c2446e40198a3a15bc47082f11126006419888dd0a523bc4476451d806e00ec28e456f806e00ec23d851509410bc601b803b0a42242c25040198662224c01b803b0032142428a8521124624e417889190a3b11e426d849e85e319fc23a85290aba17043068675161a24dc49640198662224c01b803b05e2246400c892d106e24dc49c84a1161a11ec306855d1245006617889190662224c00c8939237e147458689230c1a0ffc7ef850d10c10066198855b05e2246420d88930cea00642b78922803300dc00c847b261115761ff850b1fbd0cc601a803b066215744834331912600e401d83310cc223fc41b8573126e24242c58929120619c430684650a12145447e85b31e2a23ec96f88f888cb19e401b803b09460bc425084cb11f611ec34a846511f9198601a803b0ab90cc601a803b0662157628f8438877f1b6c1df855c866319cc2aa88930cf2300426584db0662209c41a91030d32240c19d8f8f237e222448485ef0d921424468433191f6224c35c8e990f9e3c2447c8eb911fa15fc23a8f330dc2198419888b4980300dc01d84a30a12145429088fd121216cc7d488fa825301040944b679f1e239249bc039007624ae2fb85748a3b11ec01b803b0a39239e1b190569127224c47948bf84de36a227dc5f109f5224e4738865006e00ec85f913f0cca224c45f451d8a3a1282494c5e10bd617949488928923b33040c18c0091cf18a448e868b006e00ec25088e7093d247642b847b02d22382488c5e50d9d243601b803b11da14842508799121719b490c4905836e06bc687490198d206cc62b48e78a821baa468c03700764a74461c66d094122fe01b803b112f199425048938a82127a445d0651a0d21ce9408cc290df0dbc7ce486d979a05f465d485f8296335a428c8bb106e230a410c5eb0be6224231ec36d1f3918062f988208aff23ec29488fc8abb244c299890c877f0efc294852712210efe48e852d12150bc601b803b058f136c25142c1852614c4295891c852721e4437852910d902f68d5844724cd00f6021803f218e347462e803d017a0a4c5f782c7058217ec3008edb0afa345c6a782f11a4209b444b88511a850bc607792b2858300f486382f10bee0b046a180431a3a0b1c01e82f10bee3b6c68b829317de107c445890104da1574690863d1a9d0bc66a182f11a9e21442bf42f1877e0b1c1498bef017a00f401f8c5d0086347411c85670ad234ec68b841f111609b469080ef05e115fe163829317de225c482809b10bd0efe163829317de010c68e90c71db615f468b8d4f10a224ac482855d0afe0efc69d42c785262fbc01e80431a3a431c30485fd0afa353c163857f1a86214448242c7807a180c30490c7077e34ec6a190c70086347401e85fd0afa353c304829317de214420f8904852700f40218d1d218e350c4398609052617f43018d170afa353c42882c7125521ce01f915f18b915fe1f68d43083e34ea16cc2d903a902f60218d1d007e317415c8d21007a173c8638b670afa353c05e91f30bf617dc76d90691a2e2fbc1368893058f1574160cd3b019b0fb41df40bda18e010c68e857d1a9e00fc62e82b91a424d74473403d807e31740218d1d218e00f40778d43019a0b1416380bd1a6a15f46a78647218a21445438937070e21ca066c03f18ba00f46a180eb17de03bc690807700863474863821b046607942bf857d1a2e0a6c6a7864704da214444b403d807e31740218d1d218e2d9c01e80cd04fa0794160821a90a34bf43178d208583431c0218d1d0afa353c5b3803f18ba00f406684531a8608d469086470c5e239a066c0cf0122024c76e403d807e31740218d1d218e2d9c16082b9058a0b1c8eb827d1a4234d42ef80cd0afa353c9ae8647218e0e8c01e88510432431445f802b126e0df4468935f8616484a9aec62f1a854bf631680431a3a00fc62e82b9046a4bf28a5c1b522954d6e52a9359870628f29abc48d0cdd4d561408ffca6a712ac07f81b3225945463b49150a6a30e741e147718ee204920e8d0b30e761d6c0e841d781ca075a9a7c19f1fa93d4e07e810e8f170f9c2358f5309a10b663c582d8a69b03fc8964edf848a3b7a3fcc5e30ff14d2e04290aca6931c04321528d827a4a328e7c3dd239d4d1e2529106a68b03c40b081dc966b050c256858096372cd458d850f16312cd62868511166917b633a85eb0bd94d0e3a98174a68303fc093533f855642b299ec13f039d4cee04380e101394ce60768ecaa66f038c38a533581ce073a112c043044a1c52999c28f22bd0836111832f04194cc61be8a3c9e0318cc78091f0a65f0ad41ba532d837e0772943c0ed23814956943925512914cae3808b109043092c410532987fe2b92993d31d16212c560b186ab0695047e08f8b14a4072ac49018b16a64b2ac41bc8a8ca64701c403682eca643054c0ee45ed8bda157a98fc2231e6d4c7652a82d514494c6e07681dc981306040c58c088f03179478a47798ef21e0298cca4b05aa286a8e9c5cb23a5402e30185990ae116ce23a900a8b6316c42d980809ce739f464f84471ce539be64c844b1cdd)))) (q (q (ReplayFast.packedGroup 6 0x1f8697389d285230a44141827c8f3f05ec8f6479984de062499d47798116464a37dc4f5031610844bd46d58342049a1e1c7330f6a02d400583c28d570e741ec83b28d2b00b40718716839f06ac0e7466184920b543ff8779248d18f623c86891f0518ae36283032225178600986650d5e2cbc1228ff88b3f0324315838b1fb515fe299853913d90dc623a85270a1e4422152c9cb13a2183c4e383fb08be179c2f089d70d7214cc784884b0f861fdc1b8868703a618944da859f054a4ad42bf89ce86e327444e385e708be183c4eb8f0910961fdc318858b0f820fec4e9870320b2273c2ff8fd921de0ea42128509237a18f41b889ad013624f231ec9c125ce26f22f0c9cb0dea1bdc4ea89d30ce2163c97489cc8b3f26d44e0824f0d7a27444e385e707f6183c4eb83990a663c241c0884b174617222bfc5e708be0fec30786f713ae1ae42998f091096211c34381d30f821f0c3fb870f0b96175c21782a521de0b4c16a85c9012e26b4328829d06e20d8c8f889d48ae3143c49e41d38c1e1fdc3e1845f03a511361fd860f08990efe75c89c881630aac1548dc4812b31d463682a7191501ce3448f8680e3050c0a08e0c80df055419f406d867e421a031c307064900ee0a181268073097c0638094806f17dc2d38570802f004c0248f74802b18642cf86428027004c00a88a1118a00dc3308063002a005c038821b11e600e492886a91d4100e60368015114200de458890d007600dc01c832706c649bc2dc406d8026231201dc013007200ec03688cd0ae601bc2cc88d280df004c00a806d113a00ec4669017110200e42ba85f7119e0b5430885730b161784457890d0ce219f478190f50a120cec468406d807601b480b88e280db00e401d806d0aea238a036c8850c7a1a544868367077e005400b807104361aac40a806d00de16e43cf88410d9619c4058892c80df22ec2fb88bc80db018c037806d00e201cc30882d50c6615fc2c5925112611aae486879b0e1e16e4365867111811a5601c803b11c616642b9463d921a00e401d85e10aea2082058c039007615cc2ba85f7121a19c42cc8b0c8027018c00988f2806b1dec41e86ce8027004c01b80391d5a0054181921900e2005c10d836d1142221416a8f8911c9004e1819219002a00dc01c8ead06da4c8c037806d002618f406581dd0a3a228442b886511b202c46308037006a2ed40c78c4c8c7b0c0c90c863d0cb71bdc377463d86061a1490c451d8d0a1bdc41c42478bc64972031c3bf104e0efc031851d11ca0054036807105ea185436d80350072091c44282d510de231445883951fea30546d24247877e018c28e801500da01c417a8615006a00e4303924d1e1a0a6c1b188c5048e43ec458457f807200ec94885730bc248222b7c4211bc1018e03191bf11d911962fc84648a3b018c47644658df61b5219ac3810cb50bc61b1802480c700d401d857f087200dc01d857f0946132c178856f0a3a0cd43cc80630c1a00e4483867108ca3d242c5857311fd15fe178851f11a90cd601a803b087215fa178c63d00c61794306856f066a157417892cf0a222172178c6710cea248c48f879905e22174284888f06d61b3a19ac56f0a3a00dc01d89130a164c14367867106c6246419a92a88c7b20d474c851d0ade18f479088b700c63c8434a463d80c6183400a88a50aba229a227c14f0b01018e031844f0a3a245a227c01500c622b430a844f0aba15bc49043358cda3e02031c063002a24dc355863d066a21f231ec063089e24dc35585f10c2a1f8444888cd04920d9c31e47e180c624dc35588850cea3ba43f0836b10a51f8633a8ee90dda20d474c8f21115d1aae01b80391d5a0d8c00a88e311421bb441a8e991e4222c2031c0370072018c1b68eac80c717f403188c50076405c22785f1002a238c79888a080c71b1c01b803900760d8c95483270fc219b403186ab093d209e1c288b08d33186493c465b849e4c1a227c8e5089e235231ec3810cb50cd6455889d113619d419a447386ce196a227c51f1f3d0efe00a88a0866b1a0422743318c1a18ca178c0390076405200cc6751f9d005600a801906620bc200cc019007600dc8a68893007222ec42888b71d4a3e1445a88bd0c1a157431e42f1802a0bc4471801900763e1447242f1807200ec1788335125e405444c4335866a238a178c62d11261a0401d8019006e4534036807104ce0bdc47683bf1df64bc41c382f1118a3bd443243bf8bd2224c423879b0e1e4bdc01c88e3118a3a947ce88d506c61b3c2888856866b224c3068019007600dc8a680391d4a15d4301888d111215742b7888e852701049464015802a0a4a160c6870b3a1aba149c019112600dc01d914d0f323e042b785090a3e14843329007124e246c48483ff1fbe183434c8934802b0b0419d8019112601bc01b801500760cd48a6879909d23e0409a856f165e0efc14985450192070a19ac8351d32006444980370076209c2748f810d022cbc36e87010c1a2392160c019006e00ec8a68335104e1e647c0856f0a121484239866d11261a0441a82c11fee2382160c893106a0a4c160852911c10b06759889312364bdc90988c885271b6c037806d00e201cc14982c10a6e244a413c019007600dc8a688351d32224c45b8695117a1f3e34386998b3a13a438086ae866b006401d8037229a) (q (ReplayFast.packedGroup 6 0x347631682d5001a117c5234d17a62e0202685c04d07da0202603c6c1026a1b9c86b4059980e03846aa8d11180e089c13680590525335e0f584c8995b0f7c14943a59fda0f541d284a0992744fc0674b3580822cd2636ca1d05aa2932630c149027a342a62bc13f029a32b2472c0ff11c9113e210844e989b243c52a4c33998e0a4c6884c178bf63cfa60ac32d068528e61be83811471223e223919f21a2223a605c14f08c1300660281891aed2e8e18b866e96cf06f4763806c968742ec3554b31846a086a3cbc797068112ce33f84b2965f21b40c9914894d306140c48bc290db3e4c436488b911606d40d281b118ad222e44581a303423162003c2a9000d24160be817b17b5240648089050342069c62e49ed92be24f40b8896a9203241448049c5837e41ba4d5c9e70a562cc23bec77d013925864b089ab188e107461949ab883e108473549619cc230ec2118e8092bb310420f8e66929739d42248445192524e6114822d1b5521160c18c1e8db30ed4015465d8be6092435b84010c2e19742e487e5107a2114329903a8cbb1974328910886f30c0c1bc895e84cb448c132802307a90de636c8667127225541bc913f12a124e64aa837d12e924de33f8956926b0dec4ae46d98db224f41bd89548db30c0c4af46319b36061c664424b86ce092c2f99289069d10962f387f70f82109436c86309263094c497c6030bbd11ce1258472925b3acc74c82fb06fa43da3f5c5f326151fa6125836721f50ebe23c84dd093d002e28987eb0fd21ea43a783af001605d2494c66d0935249e0a4814d029e32e2491c9cb13ae14a44e64921888e467486883c4923f15ac8e3916c9237435c88549058346241211cc23903d524666bd817b19d1245e1bc895c91e305bc4e248bf830205ec67c48a3830605f465e489f87ce1362444c0ef0101218670784211c1520be4178c43030e2f62417c183031633e2414c04b0472020240bc14b10c109ce066863c84d736c440b826b04e6307240bc8bf181d20164a085310a72261a3fdc5290a5a26123fcc38512a11fbe4b0837d12b1133634484cc8f1712ac01d4789935628440b4894a8d5f1a2494f86ae8f0b00cc018802d18151dd6181836f2371105e28792a681a3034c068802100ee086a20ac415082d1d9637f910e8c6b0c2c1ad4561849218d22adcf1b0435146611f82450645135e7fb88348013036c3c487850eca3d8c40280090165129e12984a688c70c7c182821a8077050c26b8f730075113e0719196875b0d7c867830b11b109a62c685e30ce61554451889f089e183c1d68a550d7219e428c8a4b080223d4296884b1e9223c440087f70b92053c2af85611f6e0cc41f1822704d2118c3ba4519875a295433c844f0a3211ec79d8a451132205c3f787f525f50eb637a9141075a292a227c44f14aa119e37a8ea0889f291c2c686730cf2183475c8a4b089e291444483a910521fe4875923301d21fec4008e99105e3e5434b814f0f15113e48992df14910eb62ad83ad1dc229121d6c3ad0a1a25421d6ca4d0b1a178c33988a3113e245c52993051eee17b441e883b075a1fdc3fa8ea114aa19e44898fb706621a5c8818467044e113a48bca4d122e136c52489131d42295248bc5210a91244e1ff860d1f2a3ed4425490fa1fa4cc4519477181fe06bc0ba400d95be0b5452240078442003439880b3000e00243b840b7889202da486c38120cd242e1ff850d09f91a6611d831e89631a1c34c859d07821abc26584b09213053c8ac427ba2de02aa01ac5f106d6144401a827a920f0b5491549038d7649fa014c02911ff13241d348f387fe3f7a28dc68909c6146a358c5f111e510fe0fe843f09351a1627486f70d0a1ac247ec5a7206517d62fa905c91f717f43808fad00263e2a35ac6b52482192a47cc1d903b60202259c537024612cc29b8eba91e700b401983ff0a1610aa476c50f0d9e3bac21848e58362050419681250f2e3b3a036c155037a01b22d8c143029232ba009c0130b61105e009841691c7004c8d044878026121a470c013222d0ee600983b891bb004c92f48d9802640fa1e8c01307a12356009911891a7004c88d48d18026470a467c0132395233600990e69193004c80048c5802629a2460c0131e2122f600990989177004c7de44ef802613ba45cc0131ebd22de0098f1c916b004c78744c98026132240cc013103122c60098ed0915f004c76a48ad80263682015c0130055020600980808adf22b42b78de9083e378a2b7c4230add22b660d8c19083a305a455c50b12d5229e288850d1605210e33a8842914b1b0495748a18cca19a496444f183b213c2092c141024922762f7920c913701148e747e78d6e1f9a230c03108c122662f19058912b1aec77348938bfa4a92442c6751109113622f844c849b1b14126438987124d622c2c5d50b092246203893a90ff19cc43f488f87b24d4201cc4130071223610f91a48cb71a1432d448389064b32444c523244100f6020803c910b1adc79c48818d6e49ca414c673105121fe33c91f690fb1c04325486f8bce2d0a432c01307ee090c7af4861845a243a42ec9d513820d9c4d648578d124432429d0951ed510fe00983bd08fe132478780a3087d21466a681af194121069618fa121d520de23c84df0939209e2888f6a904334fc2238d428fff3e8c09091df2179) (ReplayFast.packedGroup 6 0x33a47fd21f0c5e33ea36cc8b50db223fa69dc2630055064e6c68e29032630da688d3190ade25ea649c8e51ba931864a682d512a1301e1568db8965f19c41b84a69919e0c82445cd1103663672436d1811115001e19780068d5b0c1419145759e1a3574166c1a11b090a9615b9250852305ec0be8bd68177150405d4283965e29a4436427f927a07f64e0836913a902ee13f86270176123424b81fd262244dc8c0845911a23b120fec0bb092e123427484e709d61b0431681fd0d163b146498f330622405415291e724a107f676d80ba83230c549ab40bb84fe189c05d81910146430c2038fa3014a46c4023848b073e233c7624191817609fc27486270c5a44dc8c0812108b21a2c1e78413015203cc0c890b91f1645c40f084c920664c220c8c0bb04fe189c8c08459082602a407980770bba173c09084e7079e431434584e90a8e1b04316828f032215f42da82cd0aea301c7c1419189ce189c22c84e91dee45dc4619083064502ee13f80bb0c12492a05dc27f1f120a0c345862d09d6139c27482911046064422880251bea1ca48bf80bb03f91146121888883230a4441180470c4e1b043168191019a230c19282010942020405d8d3a8323180c0c89147125e45d4129855a852311447ba8d9885071a2c7c484e909ce13ac13f86270d8218b41488f1d10460a0c1e78c6121d21ab4461832298c324bc80b825918c242d278ec41308a23fa42cd88891e3a2ee2148c27f1f1213a427384eb0d8240f41e79171052240cc984866d0646420c4584f8984fe13a427384eb0c4e18b409084590d164c5c2098f891b32493c11d8f8b010245c417082329f13139c13f90c509d213ac2a38c070c4e116420985cf02420f3c862868b0d8218b47c48f8b1772479c76a82e10aea3e0e24590b5195a3e0a7c5c72903fa37d27c4c62708b2104c86293170d1645c41b688d11d8a13240e1821907253e1e6008f858312300a7c1c8cf07263dee02381c29eeb208c090924f047622227b9cd0d036235ea058c0b1012936c605180a52361331e18e829a99273ccc01244a7920224f2152c23500960b84231427f89d209fa140c281051a177a13fc6c1094e125c13f86030aea1a2c799427f998e09fc253815d10f6125c360862d09ce151c3458fe91e660f5401290b90046324c79c8db1014a0a927afc5271de13cce18b93569dcb1b9c8074cc7894e123431684e723ce4314762925103ce3b92600cbfb180235c437d8d74894f09fc360862d09d6139c9748f330c060e947af868b262e188481e859b0b12345c253829d004a096478e44a78c0645bc0529147198e3eec253892e9ebf139c79983a509d609fc34593170c42431481e859b0b120204079876f228e3b92799c4e70c5a3cca79cd1b10151337e0bd8cde9e670e947f44f31a1060c9a6ccc5cf2051331e2648cc699f736640c0817b19f536666c881871b313c7639481fc85070a0c80d4edd83062ffa603c157180d09fe13f8edb891a37ee18a8ec484ff139c316827f051e37ec1868edb09163b126fdc27f051e0a542a384e709d61b043168323074a3b6c33383071fd2324c09a8ea5076e44dc467916f0dd236c46fd4ecf89ce1b04928903d1d9e3b7213fc4e70d8218b413f8f1123ea0c3434590b5202d2076304843c84ff139c31692e9218a1ba4788827f074a3fa41038603202e0c8c14d825918c109fe27384eb0d823b54143828b04fe479c77382e10bbe3a9480a857d103a1062788c4e7074a40f2152c901054937ee44582a49b433684510426984d229326dec3831ef5368650592e71419359e6d08a209ac72bb422f8ae0998f4afc01542cd8c520b325e8cd251bf60ccc6de4bb98b9e49aa47fc8ff0055043e0a3810e8b2700bc019802d17a107f60fe84a1262e13221a2c34501ca2ee21a2cbb901d203845ff40599a0635646c880590c5e2ffc6b38d0901c20d142c98292978b00bc018802d178901666b18059198d3c3e4da82d513593c360d081a71a9d3bae0d98d089abb18bc7754d039ab236446ae8d0317ed3c0e19683331b7d3c062e891f8992703ac0458c93213d3bae0d081a71a853ba645b85de9dcf1a2c31083a50b113b6e1d290151fd13b4631682a49b233b4465f4d85834e3482656c6c10dce0d443374c33986636146848cbf195a3642619c62f18650e861d0802a9dab090c68b4d8b997e12546c64c3398660f6c6c54d0381c6340a768ccb70c5e331a1a2cd59068a32fa767c3a307a93aee066839f20d5012e025823501010816685820501992ed65da81af17c1217e493885e9cd702148b54e6787c20eca633c73f0e4e465a276c163046e22c4276834a9113011c444420d879e233a0efc1df0419305607f8c14983308ec120832697732ee406f80e718312ee65fb80e31ab9117645b845c97672ee463380e301ba2eca633cbff01ae319a5dcc0df01ce03645dc451389ea144a730c7030dce0712635cc6b035e344a681cd5d1ac6340c1f482929c1f011c07580809bc327041be89d69b63070c60381c69b5708ec1208322854b0a944e44da993a616344e74da58bca19c4780400d801a28526d0c2d514a1355606080f69a7f18949364d3b8cca4c5c94c84c898c3199c1fa926d119e0e7c1db8fe70b11078e2b3860a8123011c04881e309911d060a28c60868b051c3a083449a3b347450a845f142d))) (q (q (ReplayFast.packedGroup 6 0x1fec4c385331321149e4cc89a10a4e263a595cb2b16712cce16482c324752cae599852d0a522caa599cb330a662cfa619cefb1dfe0cc22cdc59b01992f265e18bc921a930c68c0931122bd108e2118c31083a30e2211c42108463972604cd9d1ac218bc6c74c07828a04425e1cbc30302062c6024c0192ea0b864b5852912d10b7e17082df01012ffe5ff817f031a365a5ffcd77030238da5eecbdd17fe06340bf8cc297ff06145eecbdd197606046714bdd830e05ec6ba48bf97ba22fc0c38cc497bb33e40bd8d9697932dc40c08bac9787310c0be8d9689db05fc0c08b94832f065c276818b030e2f0a101c20321992c5662881831775016658a81a700b12c5668681b31b2d29165ee81b31809252e4a58d130366367a4a5c1a1034e3542482cc091b3605f462348ff892a153a439c8731cd900a60148ea081a303446b248c3929639bc73a429181ba03a463c420d8522061c106488b9e1a222a45ec0e101c637b2457c9051f3121ee1c786ef0de2199c82948738896325242ecc99036e3a12427c45f12cd20c60be817b17951a9e67e8183188d18c66c28edd197d0b3616692428b6b0d941b48a228b4b233c19244a7894e18c40c08cfc83cb079410d456f8c120a142ef456997923e6a276c181032d129e0bd86308943060c0c28c2a8917182414e426584ca1444132850d13f1117663a81af1a3d0e9e15d8830812302440c0820c874b1bec7c28d74854b05f40c08c4485233354680862f19e108367408df70c5e3a3a0fcc289245d078e63581a30342317a0cbc29110e502c62d28080812b02c404a8c071bb5040e941837481a305ec66a40bb99da060c61b40919b26359202cc1a11a9500a606880590122151c246849702ba02ec27381e9218a1b9c0cb8103060a0c0c1c9803903c600a476a82bb00ca083422e402983d200e46aa8d1700d2233c46883cf0051078e048805902ba034424690c50dce065c1818393017607a42a382a5115d065e360866e80b31bd405d862d00b23a4c1778f2f06ea431415b92510d4e44d42a08f1080b3024481380bb00b203440f4854109d213ac27380910a8e18b40cb90c506ea0e4c6aa88dd048a3c420cbc0d10a8e02ec0f490c509d622bc04880590726431202cc0bb01a207a42a080590872122c07bc68b201d01660688547017618b402c90c50dce189c0f4854109d2139c36080f7008e078c1a881970a322c520f1d0cf118a128433781e306ae0c2c77441978dce189c3608351195a0d4c28c832308fe16d494c8569117903de27584e70c4e1b0407b812108b2238c414917f009a173c2ee840f0826166c75d93091186335a02cc4e900b2420c276925080b33cbc05d80d103d202442a38eb90a8223fc86286e7094e011c0cb88c5127a12842ba8d5903f201641199174832f3cbc1a8819683f30d146198d028123024406880bb03d3457c31384592186104c0564197909e0c8a048c54701a21b0431684eb09d21bd40488497091a21ec0e18e61008e03149ab88cf11a20f3c1d3409189d6024409a8109020e3b12048c5410dea13a42a380d10d8218b40e18e61008e03140488439076a02fe46790b4812302ec37a854701a218b40e1804709d6139c05f8081018a13a473085410122182c0cb84a10992166c0fc8572832f1b0485a83b7119d024605d86f50a8e03440e2838f06ea070c02384eb09ce02fc040862d09d239842a086270d82065c46184a1224207a413e8091064907a63168fe88337101c302843c832f070c0648047091642d446881c3018a19bc0f485de832731140c48e38800f050400340d183260574246887b092a02ec068915f0c5a13a436086db032e151c0e18feb0d163b1479986f506060e947528fe92306008c75f8077209e240442e8da9033638b21d2c19302ba21ec05d80d122be151c0e189011da1066e71e8e39214e320a0cbcedb032718b42748541032e064c2a084e70dea02ec1d283750c5a13a4797868b0c4216247f482331d49064e2a084e70dea02ec1ba80d1015e02b479780770042086c77340d18a820344274862d09ce366421c40d181a215bc37a849509d2151c4548193033625aa0c9c1930df705fc0c0817d184d064e0c986fb031a3e1a457d03d24a2085c16280f711c515be76d80d084cb277c28789d881a3034431684e90a82065e310868b1fd60e9481e85891e22420c45740d18c421a2c7f580bb0c5a43142a083a501a2162415b82ee81a318b42748197218a18843458feb0a8e02ec1d2903d1fd216242cd84eb0dea345c1ba80f7071a03420cbc19709d218b47f58d990a8210e20cbc4e9017618b46fa848d092e12542a386f504ca162c34593170c4237ec762913f05e60c141778487032e34440cdc97312e2259c4b48f5f12c9065e31682ef0ade064e0c98a45032e066c5ff4a4583260604600456f9ac63474308856f1489358e68e8d630ade36945508365142909966fa86f50c5a02ec273848d0d821a2c9288ec5201e44fc77b81e70c1609947674da58ade36945714ef7892e3ccc2b94df589d218b42a08df51dee3c441228b149e230c9c190872911853bde2a08f109beb1bd405d83751abb0e3c86248ff8c5a487c47f8fbf2632143c6ae4bc982f605f45e44d999fda362e1de8fe88df735dc6ba86fb17f535766ae8d8582f605f45e94d5d97fe060c6c54cfb84c6) (ReplayFast.packedGroup 6 0x297e52583690c2614cc33f890d1096093c1c088470f36197c440870f0fd61bb457e8a3714ae286a51dc7cf03cd28de0b78adc946b28ec19c8a728d9b14cc36648eda02e2892366c5171de641822c2ca65067228da243ca6114be0ce451a41e78d9a079c5578a9325d9079e366848703ce2a9453c858502de2cf22c2cac30bca0da48628ae706ee2bcc57b8a490ce24a2a243c6cd090e2a4c53c8aab0bca2a9c5568b2f1545121e366848714f236742c288ed15870e4486248ed86d219c48f888351d6623b42dc8a9782de292a476c5e506d229fc4768a828b0b17941b48aed11da2c02243ca930d99079e98b868b0a2a141c23d84870b0a079c7624a938d163d9253cc6f71d4113ee28884fa929f143c2c88711107e4182465c4e90a911b364a788cb15f62be453c8b3d158e2ca428783690d9929e62f28a7915863c6455c4a79952e0da453c8a8f167e0ce45494a9786d2183453c8a8f15263ad47fa867514563dcc59d4a8f8a1e1b3253cc16f164d232e57d8af911962b1c54b83391c722c32465cb4d151e2ae4564867114f2232c28a85071e76121c2ee85d5156614444138853201220f452083770fee3c72547cb4d06d23cec547851120ae2c7e41a892d15012a3e58f8339151d2d365528a8106fa1a0469f494f929e2c5c746811e953b2a745a64e8da4062c4457885e51c7223b4582494f929e2abc7468fd116253a365578e3925d9253e4a78f750e063d7c28a8f3b15462a842998e8c9eeb38e47afcaab0c1a3d7c4238f13154616445534f5f9f2a3c2455d4e398d0e3d924a7c94f25d238e45868aff1e2319c420b4e3986d21794306816f15d23c445804d3f86d224b441a82fb0b7a1b3c28486871ebe34fc24382191c72140a4a7c6871eca253c1be8f1f82de2a0a4a7c6871eca0da40b78ae91e12211c3cd870f04961bb44a789111693144456e8f1f15f9253e4a78b491ee7081c8054f658a0e11ec20ac5d524da10527afc3690bca3bec19a8f41908e1c3c4044f338ce64402678c19519e13c7610c8f41085d3c4629991b688ef155c23b8f669e1b188c9144f0b8e2220fc82b4eff88fa407a74fc0dd1d3e11b277bd11d11a93bae71a8d31095638fa0e9c5e703a53ba6496883499731a1c8724831906232e25fec68305f63d9a5e7cd8d02fa30da292cce702f635e2165c50d11e5085e10b82ca833714940cd48a391462ff40bd8bce997332e40c18bf89dcf2ffc0c888be9dbb35e40bd818119ce125471d4ec38cda3b0a003c0db000d3b6e2e785d50c853b562ec84589da333740c18c249a1f179483b440b8d86173c2ea840b246934160d98d048ea7343c3a98d7c9d9f315c3a08cc0821f08b406d810e9d8723241b040259746009275fc0cd0406342a758c31b00493a4e7498c8d036231723c3c22d0f0d3a4e0da8c8c8b3b16748ea4d0f8ea6343a646cc8d035e34d273fcd4b03622e92727ce4f036235226bac5fb1ae932ae0a18149029e32aa66bc3eb07ce39fa0d2c1a5260506ae0d58cd68d4b1a943374e918ba2175c3234e8f82920442740c1b30372341a350c6a102aa46123a9c1a5034234d2140c7710ea6459213dc0f3050209ea092c32d024939d6264901f005539be07d912c9cdb3d942364bfb83162fea687c1b11a1d39a623d8f3b256126a633f868112ad1a7e34f866e934726a47bb89a29cc301e49054e398d0e161213bc277224938b618f8a6d0cda105428241e5846e07926fdc67120a137d633c90e10d2d371e87486468b8f0ffc28685c686930df44aa434786920d1a2dacdc70b6a28341b58aae9b8f257c4a6836712e536a612a802a8c9b19d4326411b8232046c01582e91ff5178e2aa85e3105536962e785d50c912a7654e92e715a12d665b7817d16b1367e5558d9d82de2bfa4decc49030633fa3f0c9bd0fc227026cdc95f12e20ce44aa4d99823e2a9c54183391601365e67481831859364e6c98cc5030630126c9c17b02fa2f6269dc10b25a634ec1b04c03a4e2352a5a8cf73034206946994acd959a357c0708c02959b039406f8c1a953f2aac9738a8695372d4456c92e7153d0bae023804d02410b9e45b845885cb0b94173808085d30ba4175808094d72b3453585b9153513ee27d88469b0b187492484549aeb42f43234347868e0202366ceb10d9a20d43ef8e9910210af6155934a856f0af415b85889ac7125c4b04b378bca2cdc4884c65836e3192637cdc7054e0aac637492187b62482422c84519a93136487932518990e761ce83d9078d35661f084609a3b1ec41e34d17880e3ee25b8c1e310cd2db68af81c88dab03fc36a4b6196c22dc40dc8b6c9a2719c47f84c09981218bc77541cf81b2073a05ec3db0179335e0a28cd69a2308d4785485f828a217a49dc61d127502de06e80b6920f17a448346d5827e1b522bfc52d0afd340e09e903898af051462b491f847e247a680c61d1f4516be2d7820299e3179c8774ced8c22494a639c20718e502f607180bc99af037c9324ba59a6606cc7294b61834e06945d2438996c205ec5b7437fa6b60e241bf8ab08adf45bc2b74cad81ca039c6f4477181121dc264ac32d0656346a641d0df1f72140a633c0e318cd31ae331856f8ade3afa628c407236131167428e911bf12ce62ee81eb116d1fee33581908847108c73e8c43083e39a2104c28f1d8601dc10445278a4e)) (q (ReplayFast.packedGroup 6 0x401c367836b143228742ae8fc51429148e96085228bc71c042f1861783ce2a0c5258aff070a3c8484e88470cea1c3c57e8fc51059178e79d8ef721be289c1bb850905d617e41b186cf106a3a6435a867f0b3b3bec2ce4099806a047c05f870101320ac61c580c91dea167c91e8279846a1f240e340998e0202fc0cf923f0bc60ddc77b8b051622143c380932714aa17942218611144a0dac1249079166e20f43bd87830fee4b5413c9045120e02642c583e91e1a11ac10587c50e5a0ac22f1c70116221c0499386231d722c1452a850f0bca1a1c512836b049241e4676883c882719fc209459d950e3c84527452395023c845244035817e357401a41e786d6286a01ac03524f602fa01ac1e7006a148c05f8b170b3a2be4529923f15de288c2f184d724d1178e20086bb1096115c8788b088b3b2be45298aef247e0bbc7df8401161e288c2f48249170220aa26bca53070a2a2a21ec671259d079e01a80bf09ae20fc05f40358bc602fc2ce8035160900de2fd843c806b0c0c79d923f15e2484c5728a55144a1e6c08f83fb03ce185c1248b11006a1f9c0f68037161520b656e8a1b0a2241ea3cdc36306d61e6a3abc2e30c3e4a52291c0bf105a224458b86bb06062be457785231e121004309884b0eae3f7c3bd8ae3031648fc9098a2314a6115c13c8b0923f62c3a448c82d017e224441fc50f15e22bec2c88711107e48fc83d8a24912320b405f84d78a1e48fc4488a1715ce0dac26b48918a1e1004547861306d63f7c50c482d905a178a443c4e9110d20b605f859d1059221e28f854a905b0c0c58288f71e76484c469923f15ca295408f836303ce4caa2cec0bf060619cc2ce4683a0f2418482b8a288b3b167435a868306c60dac50d879b910e234a35ad2e915e51a0e30985330d6a4ba434146b59e12211c38786ed25d2286c5a490788d07286c95d8b008ce748fc05f44d7a0f211d433f852909ad148e57c8aef0802184c291443f89d2147c75283bd087d17e646088d28bc74ba4581459da5d22ba2291c18d1fbd0b3e31282ce817f02fc23384f189e22ac42788aa50a4602fc1b984f122763b845508a0d01364b8c2908eed154e172c294850d0b39148e2788aa509e22ac405f913b017e1bfc278837325c6148c5558aa70b8e2a822ced2f91885148e30285232496457c3118fa484d309a4527436586ca3fd2212c2d5149109a61348a5086e702fc23384f1017e46fc55580bf09e22a8c2b0859d06e63b842124373817e13c4551859d0ac2109455884f1154a13c4507852d0c1e1b7442587f7100202fc87f84010a421afc55683730bf228342f18aa88bf3296450486650a8e3b9a2f1c5e90ce6163492b85e284f317a416a824904f10dce1b990fe884b100430785f915ae2adc565845f0a1a10c43f287f7084a226456a45f98c1e14b450786dd109617e43fb84010c1e2acc564845f0a1a22642128ac48bf3283c296860f0dba211c789847512162a822ced2e5154d13c605f846709e116162fc86ff0da5158629084fb8dfa232a278c0bf25ca13c429088cb101113c637e8808882719e43408a9883cf2bc4512845f0ac102fe05f81e7155d0f3e688824324a10f2630e930f23023b520f3c1e7017e3ae4979424b99da212a05fc1e70496122405f8ac309e2189c28e8aab154a29dc5568aa1147a00a434186710a223dac41d87f50d1643141bb902f141a31cc1e480c5037e147455688c70a96104c46888cf079e208a209cec50922123c191901706763ccc55443c9805214743138aad118e1164090841311a20f24762847f09922ce42be8215206623e4554854b0386163424892c5105913c628e8eb9017e2b0c27840bf8c4e1b04861851f11220bac0628c51076a1a2c86281bf017e152a278c4f10ce20da451b85f10a221b4441a8eb302de292c2dc8a8289e305bc580424b89e2079c1258013023d13c60f3824b09f6004c75c894f1549004e38084f1002513ee0f3824b1d7213ec40484f18192474c175870109e216747ad82e480270bac27884e911f643b400986b489f7243c1ca836914561e6c27d8fc50b0a093c30a833521f617ac54a479b9d721e6a515c2eb0e0213c447d8eae8f370e541b4879b101305bc6cc479b85d61c0427888fb06ea38fc70e8529147113ee1b48a49066a17c456d424b84962ac412581e71d724b82125c1e704962aac75c8d9c8497079c1258aa51d72183427d88470e1e2a9c287855d200e2a847e28aa889f718343cd424b9d72092c1b48b1f0bca0da419a86cf1012143c28892311639092e33f84fb02de48c432e824a941f19e433f8ac8929f2a9c7888aac8f373e5455345a789d23f5a27dcd9f06d2179419a8a9684974b841b4816f15fe2b7427d8efa83cf079c12584898df23a82125c1e725d2122412592ed155d092e30f92e904961e6c5688acb1582143c2c88711107e480c421894f15aa2b5c2fb85a726911e6e5538aa50a1e1a6c551424b82de4bac0b792e915d22bcc6cc865d24d2211c387879b06d2092c3768a1b11fa2bf232ec37d150512262448aaf25de12269748a3b145612245688acb15822b5c901894e89132a9c2878489157229042968f151e2e19742f58ab3141e295c56244898a1e3d5c2d98489157928ae0b78a2b25d22a72515c16f06d24ba45748a5f14c60cd43f585f10bd628ac58e8a571675) (ReplayFast.packedGroup 6 0x2aaa548c39715212a6670a844918fd2a4e09b8d9295030c0c88f901c903f244441a8e99103e41345404a198c1a44545498ef890db21b44514425884a286254bc1a71a092a56381855091b34a140be8c2889fb13f43a941ad8ea63a040d081ad11b12a4e33f89be95230a0c8c081a494eb19e47774a738a7214dc5484a718cf219fc4f841a594e206e453881a5036a31a2538ca71034e3192538c1a51af929be49e838712a9258e29c8537130924d649a896294cf18343098988851b0a34917490b8736040a09bd181120204dc65381388f8f0f843e343f187e23eaa41fcb3112151dbe1f4883e879f01dc1e7443f8c1210fa32cc51f0edd193e968920489fb069c7404419811e106221dc50b1dfa203c32783ff0cb210ec27e4a6598d602a21d6c6c50759298e1ee8b3488e717cc23947c7883e038c8c787c708e1298668e870a8c0306ec81b436786ce180252fc02912dd297607c81348d571dac3554a5982de2a82276c4ed16de06345b546ad8b0602021d0cc41030633da10dc2330d5a086a16dc11907423f8a004c00905b5290e1ba81030606484c67d4a4182d2059c553445b88b6192a51fc17d182118ee264849c8c17182c61e46378c6e18ec8b747fb8cce1fea51dc18319652366683817d17c9006e010801b003e096446c4a1582de2732292c525030a05fc66446d18da2318a45dca151b291c4e0c3818b17991abe357817f0e251abe6ad817b199d001e42880068bc31a2426284c7009a1abc2f0436191760d821f8c4cd00e618f41f880169473138426246fb8df6047a51accdd030e3862416ca35031a20b251bc2571ff928d667381871c75283e5078bd11a560cbc6e046178a7e185c3f94a2b88f21314263849f073e199c69d491d88f24442416ccfd030a38ea1d1c82d12390a1614a916f050a0e8c0154487890e28fa514cc6f1bbe36ec1568c78944f136c2a8488f9bce31e44478de4942f17447c64a1582fa30f2003cd4d1b9e38446fb8007194110b6079842c941f2f44196832b1a31253e01980311b6910b621a9234883310b420c49279e06325469342bd9bfa37546408c27045a0af2485cfe124b5148e2918a7491f737f40c48c2091c33d3c7fe8f4c85b3039416c474198ae1d023bbc77717e90a1614282950bbd234e6b38b0c918f0f9c9a948c1887248b46188fa491230374443c44908d91ae635c8c2690f710e445a8db090e733640c5818717951bee33c8ed2874b0e9437d818d17f5217e6bd817d1859210e0c38cbc8f93136c2a547c590e611142248c908e831d04767814319510f963e487c51cf20f9472d483f8c5e11c2416c17b02fa2f523bbc17b02fa2f1a372c6e50eed1f261f387c88fcb217c49387e490574aac6b9480b819a35b23f3caa315da4b9c53f47e59ad2051c0a58cc08f930f841f48e648f8b0f8c1f58e5e8b4735bc0bd8cdc8163168c058479b88923a7a3c1c783197605246b94783829a0514670477799be35c2396c3e702511c4e0c28cb68de3313476846e582fe061465f46d182f6313a35dc68d1e5110d6079935508691ae60c18ce28d6b21ec05f466582a64362330d23b0945185e39991868c17060c67945f98d16074a01ac0bf006a1bd41c786f10b9640b22f1cb13155e4b9c54545c7817e00d41c786f522f9170e35c861504923a6a2cfd31915fd148e51a8a4289af111c74f44139bae05fc6b0424b849614b42948ae6870b359c8758c6c85630ac40c0817d18350ac66af818b17ed09e691b818103162fe2125d2dd15d102660dd8458806b02fc6ae8013817e00d404c824b247e079c13c80131dee2c5c57c8a2315c62c0c04d852908ea30bc48584d70fca1c4477a92250ef6213416983630b863e52009c013162e104c1c58377247e2be452986151d722c0c29484750dca211c789890b15c609e628f9210849702fc01a8099056248fc13c82ef1f7e092c77b8523162d092e381923f04f23efc1778df9162e09e47df8af914a614a41258b030cca3ada158c0bf006a02641c2923f04f23efc17782b11dee148e57c84d7160614a46ee42b18d0e48fc13c8eb90562148c5338a6f14e2171c52e452384f23efc12542b18c460ac2125c61506ee188c9368af9161e288c33f85e90492148c581852904961b92291ca23161e0ddc18186c508223cec2fc88e115c64be41b18f710bbe198440c860b0416489a1c2c099162d0ac67d281bf110d079e30e915f1f4e4be204cc035017e02641588523070a167c0f34385817e00d43398279070a185a2cfc0c90b3e3cb465a857d1db5148e08f82b1806a178c0098035017e0ac401a80bf247e148c30bd2e90c2d178e04c8035002602fc15886730d6e2c4452a8a250bca18441b582491d722c1428786b50bc61ddc3bd883d0da219444058fc52651178e96a85e28d6b092430885e516161554421883d1206178e2d38ae4813302fc01a82eb013208669af859f1e5a086445b4099817e00d404c85e303cf48fc0f383858a1e0e1452885b314910e162098615070a2bdc50c8a810ce242021c2c50f0a5216cc389836b1441079e91f841303ce3ae452541e78c2a3ae40f38a8314362c041c285f31a25178e05f80350e0248fc2f182798716032477a82790b3d178e3808035017e178c291c5230c2a183452745238a462bd450f867f0a520dac38945238a1e179429188470e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c66c99207007a18b446c831d201e24ac3c28677118a07c446ec169160507c64d889ff13be026c6028c0f187e30e40f89096918b364c9038683106a3a6432d86dd0dc218541bb9283035a09744dd89b70b6626e2125c24b13d5222e953816913c5203e58b865b8cb61a0a342c369154a2a9c2d98aac803300644e6458f8b1e281200cc0190b6605bc4e1401993fa277400c89f08b1f1a144fd40c7804a1c042a84025818e203c01288dd0aa23d1474a8b0d0a2a142401a84790d1a4a4c8078a9d20c220d47598a6b02de2aaa012c02512e6237440780250a2a00d423c868d201e4bcc5574025901e031c28a8509004a23742c7847912e235744b2896b25261a34862862112aa0ddc33e8671259e20f447681d309f2222a2c7c96b12e235744b289690ce211d42c789670cf6189c34590c5252e0ddc4aa888b8ce22544817894d12be405c17d888512d915ce4c185b312f110a62948994804b179440780c70a2a142401288dd0d8200d423c868d25263ea44528f29062a1bcc5808671259e20f43e087f715d22b7422f83fb085e10a416988c526310096407850911ba222c01a84790d1a3ea44528f29201e1bcc52c8479114a0c54360868d1746403c33892cf107a1fdc3e085e507fe23cc22f88991e0a496421784290b160b4c04b8573004a2872479c16f1545222e0638ae111ba203c36085e5018e14241ff803508f21a349498fa9114a3ca48078315111620f43e087f70de62bb422f842f08520b4c6b388c5812e0092379c6270de623440e0845891172444803836b06d22b4c80b8a12901f1454462888b1696203c4d2488b918a145457f80c7118a23744e88b0d111623cc2958af491e72bd47788ade91bb031c54a48c5818e23144b9851512d62a544b8893d12ca142444588dc91db44144b348dd8ce24b3c41a87df1d8225a2462c0c70a2a231458188c502d22752462c515118a2a544e6851516021454284867102ce2a9c3458621218a41041bb8a4b205e286c8078c7306da124475648c58a1223142a88703111605a433892cf106a1f7c4e5816f086227044e48f2f0c4e26d434590c506ee40bc91f89ac918b05a44e9488b8d1a3ca481b8fa8903f28143068ac28fd3495456846859406278477889f4818f031c4b787e90a120cc423c914d0d121a148078b0f153a2c4456f8a8715563ba482b47e9903e3ea428a8abd161e2bfc3f48a86903f25bc35284910d0a14545438b1115fe1fa4407c16914011fa62ba85290a6227ba2bac9d11ea22b7a063c509018e12443428575101e1a24807897512e618344aa895f06fa1fa4804894d0cea405c4b6480f8922145428484d90d0a25d2371cf15087625da2bac0c709221a142ba85150a12004c371880f103e4bb42488689201e2aba40fc4910d0a004c344900f0a2a142440f8369122220d44968f1e903f2a9c296881f1222401c44585b4903f20d474c8a7715463c8488a8a3d06ee4852407cb0502de12440098689201e2ac2371c63d07821a24807881f0dc62c0c40788470e1e244480385b506d2222e80b8aa8901f3b34407865d0d0229ea371c60d11163d74371884b0f8605bc55a844d220a2afa445c43b14b1207e344900f24062c1440f816f15b1207e31e83c1122220f40b787c3156e11348828ac08d0b1b0482186a10d0915d606385750d4b1a2481b8f288aeb145428485750a2a142440f89230d4a18344e589cd0596271a352c9f513f628144f0902b0d49207e40f8915160a14ac4458b46903f23140b48b030c1a476437188470e1e207c803836b15fa405c50d48c5962e222e32d86a59222401c1b588ed16151a8618886a48cb720d43ef89d715f62c147608ae4818f031c2d6c6f70aa1031e7d480c70662145428485748b27256429489568aeb25d426cc60d068b25ac4b288f312d10cc6009865b017d031e7c085150a120cc42a886f71f52228406341ed82ca266429589a082cb14c429b8990818f3ea426c80c7072e15d2063cfa909b224041a2816521c63b0c462837706c6164c1cd852706ee23242c5866d01820b1406384c903d607b411f88dd0b5a268c49b87408b2725d430686e3108e1c3c48883e5933e26044798996868b19a47d486a90d420f9448090d5068a2acc2bacc010ea50d16445821d04820b342ba83450c5e34241498d9089b3251449f894712862524294843a86633e0419885510dee275c3348fa909b2438c350888b1202435431881ad0c5e2acc120856889b31aa437b8f810cd23ea426c88a1120243541cb81ac89b33e0433686691f523b0c45087e50d22240486a8593074618c441883e709b21f641cd82c5056a1ddc1a2886d80864c7a198cf810a2a15441988f811f522282198c60d1f520cc45618a930e8314c45a043319f521424436833121c61d0450c49158a6214dc579474187ca1d045628a93026e087412085310a6e164c1d18345122a160250cc5091d8623141bb83631a1e2862198c86d0d520594198486d8db60e5c5398dbd10d929ce36d827f124626fa198c58b0bca1b6c76188c506ee0e6c1b189bf122220f441a87f71d320cc450c911505a604dc5398d5501612b165598ec2937f244440f88351d32203c2cb8681137d2b0e4fc89f30596277a55ec5510dee2c4255cd2f112bd24de48888351d323bec88a89369567222c480913d059a15d46044a9d86d2) (q (ReplayFast.packedGroup 6 0x4a4c94788a5218a3ca4807839f019a1bcc37481c1119e04c420c808d22de24bc2b683751e6202ba098c305201e18c41d1828317660f9c1ba92ad061a180c5e287e51062156c268877710da1f62060c48f01ee02fa03ac019091e126428a802501821a342a88f29218a1ba44528107251e03341cf868d094a1b040988fd500ea04ec0d68393220a07c40578419126107c631883a3050620c41f38375255a24c48198bc50afa3ee43bb8bb30086088c2c041ad86120d440158283011e3b5c05740c78c4e0b9a060c515018200942a886f70df2006424c80c7218a3fb436086e70dd20e4c2c4903d056e0afc1fa87291fd2159c2ef841905062ee41ba40c7891e431431386c10dce19bc063918111a21162063c6c10dce0e4c337803911a2233c1cf8822818300942a88019091e3b9486240b38f7a21ba012c025018200642848515091e02cc3f085e3023e366400980c702de19c40d688350fbe3a64408858e835b4c1455040c7955a0da4547910515d902ce91f80190932145401280c10a12031c31580b2834b026c2fa40b3803615441d487030166196c6c981e703e102ce4f08a0513f6104c4d985f1056900962a880c10032126424780b3002618f434480cd201e00941b185b52066081c3548326804b004c247863d019a12647b980130d12403c34883750f060a0c37280251056460405680dd113e071c04187d3035a0e52059c019093214542a887010d22030428483bb0166069431e8f73019906964eb81fd034902ce0fe837505061b94012882b0f0602b491780dd113e020c35787d31ec602d4059844905460aac1cc8e1a8777006424784990a2a154438080c10a121b141dd89d7034a103e31e84cd019a0cfc0aa8cb887771b141b18a8086ff1a2480741a59246069215ac09b1e0e41720d6cf63054602ca0d2c1a5140227dc2ba8a86834b26fc40f40c18da2067c00c8499018206b415a82e30c3e42ac1bf9181072e06921bfc3f5056a0b8c12985fd033e0a6c1039177072e2d848f942b5833e0e641bf8752835b067c1ba8a908183006424c85150da2142491f8893018218ac0d640c18aa20974941861f0d8a1c040f38d9305060d8c1a884910bee12fc65a845501820ad42e7840f1b8e36141dd891f0b56005c19145f79202131406685f704f912460cf84909127067c449839b034a401494141ad833e06b41258d9291271b140cf861d03ce364c141830311160e6c4858a2b0bba12fc22a488b833e196c582852b15f51d0629c8ae88da31b4428a88dc826f1d0409b4753834a460445146d18da2145452046d1803214542848499091e15440b487030d8a2a0c57f8b0515ba0e1c88a88470e1e239c54040258506460436840198032009437c85508d0b290412bca151381006628a801912e61a1400c875304ad203e4b887ef92be4b9c4aa475388f21b364b2910512d63c5c4b34685803225cc01285510e020064284868512ea30044b885730be237ec3f785b312d11a162a887010ea625d410cc2190a4e1a14366421998020862214c4291339086653a89710ce215cc7b588351d321b7430a821912a11d4e4ba89710ae61d4c0b2c165128614a44a247538be229bc6fd46858ce21a1428b88470e1e3dac2b9c57312f51b364bf899d1e2e262a342c987130a3bc44bb468394de1b821d6c97f133a3aa44ca40198a2a00640098551004a1c0423c8683075a480c2f183691b322a8478b858e8d0715440128701075a178c0128019002615443808479075a047c2a887011b322a3c2c7d1050fcd104e830905716490eb600c80c78c56004a00cc5150032031c13f923f0035031e00c88dd06d21e140b48aa6803314540638019075a11e44ea89cd151e44144e443ad93ae031e28a8257018e006428488dd075a05a456e43ad88f2415c41a8e9902d22c0433c92b7220a2ba212bc0c7023d07c64e489d513961b344e941ada30202b40578901003e01d4099401b935a0dac4ea40198a2a00641258025018e14540f880190a12006c1b18257035a09fa12bc5fd04ae0eb20d6d2030d0a1d0200dc0250a2a07c400c801b124500762fe825305c6331c825401ba47e17f400e8413093e19a4336847d003600ac8fe81fb06464b144809181211e06b2209d207152e240418e9181035a0e641628892826f2d1c2958b4e803307c401285510a2a031c284923f00320d8c13f81370d05006600c81370bfa364c20992070c3e163a341cd932096481c2c7c3990ea500662c789d5202e0062209cd9311b2481c4808753063a422c1cc82c3053507c601285510a2a031c28481f106ea16d4209868313d62cac596857f0ce2222c55d816713c91a0e2da837503ce0a0c9038a971245104e7198e2b250a388446c8b9901ce00cc0bd80ad015e48bc0f38ce5004618dc03c8413240e38f41ea8d2f045e298c71241f18a2a031c28481f10f0a124632d84908cef27cc29489f88cb7245449144918cb62d1c5a7852b140907c601280c70aa223143c285150a12203c33b88470e1e1a0c0f89181015a02bc00f8075026624044f48613158507c62848515101e19dc423870f0d06364c24881f10c26237456146778cee460405680af003e098c03a928302660ddc4808a710dc119de28a85091b2612440f8900f0c2619dc36e48c5804a031c28a85510a12110c0f38d93092207c43c2c3632019) (ReplayFast.packedGroup 6 0x4604823915e813f22f40c5808708421c8404f43ad86821e5489543a3834e37e20b9c0f11d960e1c18c8dd902e606346fb4173870e37b42a18df107ce37e418c8dd906360c449a98d23037606f41ad8ddf0a4216d405f91cd253605ca1c3c15f01e2335407e81871bee37e42a181dd1bda37c40cf814907ce044c9a987391a463d8c0dd8c790522221a1c1c82118b909ce56d852b13c101ce38080730a361a241c0870112663d64139847909c61a847d443818e02169a1bfc381122d0dee26f86b286cf37841c3837b15610d867a58500864f15142a184c5017e1ad48318012861b1ad413540df807e037c01681cc8613435c7b442eb803215320b2c23502c90a362168435051906ae22481aa859701247d742b58bce4962135c26b002509a63388679254507c600c854a81a740147e080d283cf16f4496909a82e7412462641658466118a099c67f1f2a14a423a8832813714840b286d706de14840b286d30b9e140c0b984db017e14840b286d30c0e1b5c7708f23237e1afc27584e9013643540fc80ad015e41cc00f8e61026602440f181f113ed026e0b984db017e14840b286d30c0e3b8479191bf09d613a40f38269120a2d140ee80ed1cc2474c15a809b05950ad60148c45056a1fa2165c1f1164109a605f82cb145a00a451841e782e6136c05f852102ca1b4c3038f23237e13a426582690596079c51642cb82de1e22134c17309b602fc29081651dc2026c56e8169138d026e04d8c47030e358c5ed41e7935e28445178a1d070644e20b9d1bf09b6297c0b9419b94ea266433d89a682cb059437a81738a4213a43ba880e82cb1bd429084db04d61bd4274811f0dea151c29084db02ca4b940f3416589b605cc0b284db02e61bd41df82b682e713a44e9817304d2151c8df8521099627444e389cd0c1a3d2496185031d72273c42585cf07f227243e087f708be39f46788d8e82e709a437a85470a42136c0cd8f3b049605cc4e642698dea148426d826904d6275c26d84e70a4246fc2a386f504d20bac13582cb0c0a13cc0cd82b5117e125c21b8d8107f22f2420d830913a10b2e4eb8775138e0b2c30681f08613151c3068fdf030240446348d891afe135a175c2690dea148426d89cb04d71dd4278426989e61bd42a3852109b6079e0cf82b702e7067c35f8bc321aa067c0b988be83371afc26d819b21aa0d1204cc51f01324bd477089510236147c97a8549260213ac98d83448237171c0094099864e147c134847909b6152c08d826b118202640f4915f03ce10cc09082eb0982403c51e42eb899a072438190130729026628f826909b6152c175811b080e492c0cd90bd23a603b40ee830d0132133438142eb82b2408a135c26902360bac28f84db0a96120c23c8407103a028c0f390b7119e229438184cd10ae174c04c41e783de247208dc51f080e00dc84691430236079a134c2690df246fc7e28eb914962954526830914a509a61358a531f8a47ac134426b84d614747e28eb914962954526830986122922135c6c71f8a3ae428f870321860d841b38a4b0d8e1c0c1bf826b136a14ac524437f8b8e25421b3d0c3080e20744a885c722850d8628f88c084d70bbc36387030c4e1a2c8628f43149e00a42a581bf2286281c360826b07260d448f0882f12a10d167e2851f080e1ffc22c91d31db2174c2eb8ebb24590c2618489508237101c84680c50a3e305c1da8d010bf63b6449d80370c3a0bac23c84db0a96408c04c811b14ca131a193ceb9149605bc4a8430da18a06fc2a584db0b8e00a44a943098cea105a173c2591b51068e0d18cc5036e312a0d1c1a70346314a15fc0dd088e0f0a067c1c3038a0e4406742b79116248a15ac9eb0afe14a429889e2848b22dc7b7802a8433197455341fd8b161b7a00cc521003107c60b488f0835b00741ba4173a40e24020b2c533139503de0398fab048a0fc2060c369155902ce3628fab00de133204ec7f912a9006628f8018804b0c0c1b040198166009400c83a90a12123c04e855112e61bdc4b8869d018219c4364883d0f823d144b2886f11d9027600c8515016600941d4850901ee05942a8897312d22b3c4b586f9018225c44b2867107fe4c1441e87c1238a10ac0718671260a20f43e086b1106a20ec043867b0ce211d442c895f12aa05cc17d92d708ee431438483770e4a0d9c04e41658b5a02ca07bc019091e03dc05940c18bca17c44be40b3804a02cc4078019091e145401280c112ea25cc28489650be225ac78a88ec81831454012850912ea03044c0899f132e14a423a8e970e2221342a8870125822692060c0250a2a25d42a88701180225944b5843b12dd02ce00c848f0a2a009428480b303e225d453a80c11302267c4cb83e50a5211d434d86151d2e26344a8871124ee213434140c192ea29d40b280c1108e086434141658a4e059421492770ae619c44a888530b2502ce00c848f0a2a00941d4850903fa15441bf870112ea06b44ba8c010e0202cc93b89510c2a0d12059c2b512f6266c4c889870166165a15aca67056a16ec2f28fdf13250ad678a86e3131107f600c86c50a2a009428485510e02103c4ba84d912dd07c64ba86cd12e506b64d2860d07c904c633c868112b503063878f13075a15cc3388f6a80eb17442eb8642804b009436080190a2a126424780750aa21bdc06084a50d1a))) (q (q (ReplayFast.packedGroup 6 0x16f22efc6290d161baa2ded2930b7311e426d868d2626408a1c1c0a30705068e5e488bf021a068a2d6c9190302210a2d5c18519790a7e04b829e8b4f138c0f845a58a8a15040f8445f80d6411a023c04708bd118e023846283e3011c0f842eb808e0baa173c04705cd091602382448033011c00c40c7808e031a012c04700490b6e02382da8b27011c356458f808e18ea142c047050902c602380b08aff011c43d4575808e206221fc047087d15ce02388f88adb011c73a4347808e0d1a2b3c0471c590b9602382e485d3011c17442df808e0b7a2adc047243515460238b388a4f011c534451b808e1692278c0470db113be023919a89d7011c43244e7808e3b7a26bc04711a90ee602383b88993011c46743f9808e45721c1c04711990dce02388c88597011c79e4297808e13ba040c047117101ae02388b480d3011c264402b808e00aa033c0470101019651b90c8809b1b04346910c809343141c8838f06ee18b437a811b0dee2bbc5768aa3148e29fc17d83f8808f01a402386f5008e0b2c14b84d700ce0194035887500523f72023c0470596237a023c049008e013409088da80d7216c0348047009a0484165906306e5012627888f709ce3c2442587c3008e013402485330706216c034812105960dcc035836f236643fc256844d11ad01ae04d8069808e013409082cb052e216c033806500d201ac2739317002621ac43b887909d612443c0851510e113ae14b851a89cf135c47444df97de06bc5de429789be019c032829689bf011c024890089af139c033806503ba135c26f86c710b60b2c00944e7808e012427384ea8a37216c288850f10d23cec43844d790b6013402380490d3a1be465a8f250a162dc442d869d009a011c65a86f91e4a135c285c38f06e5137e47784df09e3019403381dd008e0124275c90110cd137e26f858489cf01247bd44df808e01240e1885b009a012419344d99a9206bc64d42cb89b60b2a26bc06700ca0772269c6a91ffd12463e28e72891f0bbc993800e818325c40608b12869f0bec2dc91af069d120e244848188ce046a20fcd1f1be612ac6f743cf94ee0da44aa411ba5be107c08d896e85eb0f3c17a445f919e19ba12ac60904aa177a20fc51d08be120417d8d5d0c4e1b0498b868b218a44fc1bb848f0bca120c4b889510ce219f43088eb925be25ac014896908ea0fc41b185b518e643e42488965086e4c14442883d12da1fdc80b841f21b512463138fa5037e07c2247c97309074b7c08d448188be120474e8a8302de2552240c5c712a911de469841888c70964173810514d1117e6ae92df0b8e257a22ccc2d18360a9c60844379156259221acec10a163c2a219c479214910b60d98d24885712e40c84429845a08c4319441f876e0b9a01cd16f00711066177800e882734bc0d08d768347240481b81a2881f435448043ffa03241c434690d686130c2425e902687f31794338836907e3120436543a383023d821c3cb43022107361ed81cc86c30f9c86542bf87ce053c38b4291900a25044d0852f131d073e869846c8257449c0954173862a19ba06cc10109a6479433740d1a1be0d8204fc0d91cda073a007c09f0a9e03446f884db1bf237b40078d23013e37dc27a82bf19aa061c07e8173033e06ec63c8291011211249a180b4857f003c8948d2281a3132c2a4809f813e37c42a18ded092a33540688d6501ce0e8c931409f801e348c02484cb003237e404f84a50952379c894800f1a4637b41f38df9170633540a480fd057e307c0789161000a31e41488449036e11b474f873108361cf4057838702210afe017800f1a4637e46f68153117a060c0b9819f03b606ec0028c79089211b485087311bca1c6410e8d0a82e7003c8388d22813f05cc0078d230092132c00c82bf183e0fc481b809f037631e21f8cded07ce33541f2c0fd22a50afe0078d230092132c00c8ded07ce37e45c1916118f20a442248089036e02d439887d7057e33541bcc14909a10afe0078d230092132c00c8ded07ce2e0c8b08c791bf206dc2248e9f0836464c00f817302a640dc0de84991bbe223c1bc88ea82e7003c6918049099600646f683e71bf22e0c15f916118f20a442248089036e02d439887d702e613440a78dd0870f33541c3802f029237440c28dd9051e24e438c42bf801e348c02484cb00320afc0dd903710890afe60f8c79108a027e0078d231bf237b422483e7206e067c24c8de5083e3a7a007cded057e37c41f383e518f2027c6b283a30a9e00640268de7095a003c89642bf857e027c47f43e5808e0afc04f854f092a006215fccd501f6027c6b280e7074605ec897409f9bda03fc04f85431bf237c40d984ab07ce44b204fc54907ca33540ac8df701fe37b46fc81b309ea027c60f80f1057e379c47183f907e2129420783ff2301103e6fb84f518f20a4485382810db609ac0ee43ff87de360404584971e710fe66f68b830886112463c90d522be44cc0df8253042d0fc60d980ff0a761fc43f987490f6e1ccc093805d00ae45942358c790836460215fc1b301fe0f6c22284af0a761fc43f987490f6e0afc0938c7900ae1e9c8c043e59bee152409e80ff030e04443a187ed0e721d3c6f681611bf206cc27a906d0a26027c3b884af0836107460f8c791bce41a46f280f10787342c2cd8ebe877f12ac1f38e6e8777) (ReplayFast.packedGroup 6 0x2148c78495032a2e4a05bc557016d009e3d78055004e2da205bc4470789027e5a9822d044208bc1138b8516ee2e6c5b981e10af60c3c034866e80df1344036c4ab172d015602b805480c71ebc3d6801716c60104028855507de238c10e806101d22dec025823b16ee45445b9405787c22e3a02ac42f009f2e5c3b587d5002e2d8c02884ab09a1005e02885570aaa005c5c5805516be040489484a500ae2e340278b9107c61eaa02bc05516be44a42528017171615541ce86ab0f65015602b8017171600cc2ac855701fa018c0dd8b5b007e022438287a500a9018e02b80171716014483884a500c61ecc3ea839d171a12ec5c883e309a1018e02b80fd002e2e2c01985590aae15543b5814d172212ec5c6804507b21c1c1d88089010e106c5ad877916ad015e0f88b9702ae018c5b4912916be05ec09a80f900ae067c00b8b8b00a201b45c693150886027c5ad81c101922e2431a90c5189901b60288555070d018e00b8b8b0aae155425284bb171a0f648ad405796d240dc5af8b9702f601ba013c7432165005e05b80172032007c0139071206e2d4c293848500c61a3c8bc4017816e40dc5af801716f601445b4817b00ae1d7c0eb4057816e2e3c2ab87b500ae409c25284bb172e46a45c640578f6a02dc81b8b5f16d205ec0178b8f002e2dec028855717220f9c02b8b8d00da0f1c9a38b8480af2e3c5c883e70ece1f2c3db80b7206e005c5bd80e916a6015c2528fed11424b448838443170a11bc11681cf076618b45ce8b9b16e61a7c39440579722015c5af40b7972e2e3c06f8b9107ce067c00b8b7b01d201445a98139171a05140de81bb17122d6c1558449016e1cc439b87d70f7611bc31784d1173612942bc8664828b037c0f84139971e037c5c883e700a2155c26a40df884e03f406f8b6902f6067c00b8b7b171e03a489740df833e2e3c00b8b7b0ab2155c0de81bb17122e5c5ad8921055600fc0448b8d016e013c39780f902021c1c0178b5e80db08b4072804507ba01b479b84a50e7e04e407c8c0680df069c49e406d8aae0f74530405f89a21f5c8954057a2aa00645c9401780ae07c402b8b69002e2e145c780510ab2155c0ab83f300be2e6c121845105962d6c079803f16ae00b4042806d026a44a407c8b5f05060042036c557094a12ec5cb8b8d1cd643448d4405f82ae039c02885590aae08c41f4805f16e608ec033888901e62d6c5ab803f005a432c042814514ba1c1202fc231006205148948b5f0766428c3cf40578aaa017c5c883f309d602040a38b9b04762ddc5b98057204e06f40dd8b8916b60ab485840578aaa015c8a887b880bf03d40a98017170a2e3c028855907ce017c025806716ee0874121823b00862e6c5b981cf0062200c3ee878d00c21c7434a80dd041e2d5c5ad82a3011606ec065405f8aae0fd41f68b9b171a073c40187b123ba2e5a00bcb8f16a6155c0aa824100be005c68583f3171a037c5b4806d06962e24037892103762d6a06fc1cb03e1017e5c780510ab2155c06a80f501de03cc5b48b5b16ae00fc042802d03562e441f383df00be1c2c5af8705031e03e49a780de835706ac213c49716bd017e02f80f316ae03bc5ad808501ea2da45c783df16be06ae0d58b9687bf2d4c2ab90372252067c2528311097e2e341e390d122cd05361f1814c876715642aa81f48543090c16541cf8aaa1a4c11883eb0b2905362ab85550765051e11a8080828b12ec5c6804500a2015c1ef82a080b7039c5c740578aae129425d8b8d07be0f1a02ac5570aaa399c5c7405180a22da409f8b63028a2d7c080814d172201742ab85552252013c2528497171a456c5c5405180ae01742ab8051170a053c0a3814117222d7c5b1903722522e5c0cf81bb094a12ec5ad8b8d0896073a028c42716be04f45b18149172203f402b805500a2016c5a985590aae1554184819f037a06ec5c48b5b01121c1c386872f0ed2452c8b481f505462ddc1198b72884f01745a98557084e1ecc2338b632252129418883c7097e2e32233c143085f2e442a38b9c884f016c3b185590aaa0c6c0fa8b7287f733ac0d88cb085ef36ac17b42f3991a06dc0d98c5885e305fc2d542d38d1211e480742af98c225ba14fc2df04a618242458299014a080403342758136128a0e9c96708ce025c974897303a625d2123c5390a6a26620e9cf1712d5025e53c846712ce213c04b868b0c420bcc49e8971048e14bc0e9827512e5091e3458f6512d5025e4af809712a21a2c750913f0b4a24f40b888a912d5025e15186c107f6179c3458621218a0ddc14f82d318c225cc4b88671048e25b480b9033040e0ea42c59259102a1efc387842723e2025c178429f849e1af41fd860f0bce10bc676881510261e743df880d0efe155432f82af12da0d8c2da820b0c06405c103858907520e7c87c842705ce0a7a233c5210ac2259c23389750a2e14b4299896b02f225a228bc97112ea145c42587f7113225b42ff9013101d0d261a4895e82570f9c255812a83330664857446381fe1e2a1dbd017040e436c1db8a6d0bb6118a2fbc1f103de10e2008c011228917d62fa92c8868b0d1412545f5a04e40dc860430b88fe0c2c33745dfa0c616f62d28774833b177c31486f50dee1be42de8aad15562abc552895f0ce202fc41389c1107a06745538eb9154614d42fc45bd8b4a)) (q (ReplayFast.packedGroup 6 0x5f460640b797da05f468640b589c61782055c1bb2391027e61e81891c61020e0418bec810b03fc19681410f2e0492041c1891a5901be0768c8280c7065c076806100c6020c07f806f033e06fc6cb832d066621cc0af806d094a021445883d709c242243058691007502166088183199901b60369031017d01be417819701da01840418063190601bc05d4083995e060c5f6406f832e07740b0860b07ce3b2c439813b00820cb407f832f036612ac2318d97024e0cf43a2886304ae432c8f1923f1822220c60d4063832e018407686a700de2f5c657802d031203fc35c85470c1616c404181dd1d96469c439882f017612ac07183e7025208a41168ccb00c63342041c19700c21a9c03785470c1616c4657819f105e04ac05d406f8306065c0308bed0d4e151c3058149105e02ec0d9812a80db02fc13591bb247e171c5214063850e0c4c90b92450b0a4cba030c0ed03764c8202bc1bd00ad01565f68c1b185a2394610400b80aa0184775806300aa38d40308d310016339c09e8f6c80c7015471a83e71c5d01560308d310016339c07d80631af20154036912f0016018c292406d8106018e0308d311c7e06cc2a18e3f00c234c40058ce700c61ce43a28807095e389c1f7806d1c7e0184698800b19ce1ce43a28807095e389c71d80d109ea25aa036c00b0a8620b2031c0611a62002c6818ce6801738bc031806f0a86002c64280dd00c234c40d7806f00da38ec71f84f5214e112436d8281061a123428083450dae0992005c06f00c6150c71d8e3f09ea018469881b301fe01b45cf84971c460f8420e800b03160c3486a8c2a80df38d41f3806e80db01b471184db1c6a0f8c037c0611a624d4c71f406d892e12642a4406391fe0baa030c06300da01846bc806f010a44a40e88ce6810b0184041cd79034e38fa037c0611db901b60308a2680c70bac030ce3f1c5e01b403084490c023212030c06d206e2e7c03680611c6a38bc1f38e3f00c612940cf81bb190a037423687310e6e1e8c3eb87a10a7638ec24c8e2309a246240a78e271c020c4425f406d80c238d47178e3f19ce05240368c8501ba1124037819f01fa11b4398873d022501b60368ce7173e4584250406f80da339c0a981dd01e21282036c06100c6129471a8e2f07ce0f946734063a0e2018471f81bb037a44a467380fd1c6a32140cf8e2f01ba112423687310e7a40c405f8e8e80c338fc2a18e2f1c76136c27a805b033e06ec1868c850112037422490a7016a1b6c397875102ea03f467389671802123427f405b89b6409a02bcb6700ee3b2a02ac0e71c5d0146183831e809f052401783e7266d009e63390a8802f12f488640118836247a000c027171600045c88011005e109a008c01116d22e3c00b8b6301fe06840278b5b0112018a027c01116d2005c5b181a1171e039c0138b8b00a216fc2e2804f0106021c5ab80eb00aa016c3a8805707464cd48ab84a50eb21c7c0308b8d1fda2e5c22184f50a7a43ec0bb4061971e00445b48051266a1d643d880e7004e2e2c0008b9107e6005c5b180410aae0f6c0e683c5043a027c2218e0f16f644cc0b182bb0572283a02bc02700ae2e2a02dc01116d2013c041808716ae03ac02a801716c606845c780e70eb64cf202ac02700b62e2a027c01116d2005c5b181a101fe009c5c5804100a215642ab87070eb6013c5ab80eb0116015402dc18100af46545c9405580222da400b8b6303422e3c073933c809f05f47714011804e2e2c0008b9107e62e3c00b8b63008201442ac855702c203fc0088b57005a021c382873900aa2d6c0768067009e42a45af4055802e2d8c07f81af00c5013e2ab8559002e2d8c07f801116ae00b402080870e0e1db45c780e3004e2e2c0008b9107e6014403b821d0e2a013c1f48b9a802300045c880271716109c0138b8b00022e442a18b9307e613bc078801716c603fc02080510ab2155c0178187022200443a180830fda01545cb84af0a262e3420d80cd0156166c1014055802e2d8c8368b9680032e3c02a8b69000201b402b8b5f07ce016c8aa8b9280b715145ce4057804e2e2c02b84991725015e02b815907ce014402d84d080af067c00b8b6316a600b45ab90d5035e2d6a000cb8f004e2e2c02b8b5f093201545b48b8f00ae2d7c0ac83e7002e2d8c0288b93010a0004037805b87ce009c5c5801716c6010402887d30faa1f643d887230f6e016c5c683ed00c20fe46858b5701aa03d407684211e6e2dec5ad847105ae4a82030c7db0ed21f3400b8b63008201442ac8555043a01840fa80e916e608ec5bd4085971e0f9c00b8b63225a01b600b806d16c5018e06e80271716005c5b1804100a215642ab870700be1d1c2218447024e2e342528fec80af015c5cb405f8ab2155c7e64057802e0efc5b14055802e2d8c02a8057171d016e2ab84ad078d015e07383e7002e2d8c0288b970956017a013cb8f004e155c2aa8e6680ab06a45cb402780ae009a027c01716c615640ae84e710522e141088b76804f01545b4805b004e2d7c01987af002e2d8c020805100c2013c5bd822d044e2e1418d8b72809f005c5b1804100a21ebc0198061043a013c5c8802716be05743b58b8f00c62d6c44483f7173608941158b7716e60ae41194063809e2e440138b5f02ba01545b487a90e4a1e943d88033016e2e3403180f316ae) (ReplayFast.packedGroup 6 0x2e840dc86c30d8a095a00bc00322be018c14493330076099c0cf923d00e2018401880170d820e245b78b7516fa0c641138b870296313415182d8802f000c01d80eb00da000c0318071007600c400b808b23020b1c8118479076a12f40234017a2be48f404580eb2302040418a912908f2005c45283b90ada313410991fc8063000c8c080712402457c0318061007648f414493331af616b46d98ddb01ca0c6418a8031044e380c0a591291ca62e8420d847910ae005c25f88a5023e36647268e430a5a01141ee92231c8d01c600180eb0076472403640638006457c01d900300c64354361868480c7000c8af803b2006018c038808500fe1b046268ba0810b000c0318071226601848af803b200603ac2298627189a01b426285471ca901fe8c09133080e01848af90b70c12022c07582551e7e3e8c036839f048a046404f4071810a000c8c0915f007603ac030807f0bb201c203fc06122be4604304807f216e022c07583bb08be102404f81050d1e01b204fc3070a360c84085820102be0d2c2428330810b000c8af803b230203ac2e985d500c64584038c1d90c120a7c76c8a3900d9018e031800322be00ec8018d7b00e22f72031c00322be00ec80181cb17ba018c038c071038901fe7fd82b923f901c68af80eb230244a40a8847900de0a7c899918b189901be03f84dd0771018e0bf8e188077000c8af808b01d602140df81c1216e48fc038839500de000c8c080eb011602140df915f216e07040389201033e182406482c505760b0c59991fd0afe018c14c8bdd17fe0c6c100811722f60f5c04f803b008202dc6ab403b808602dc6b5832f007502de0bf8dd51c3e37f40198816813f34b40bf8d0c80c7000c04281bf230207040378b3305760b14151819f22be099c999894f00c6010c04f8d0d1a8234e468f817b07c232bc40b83191a4d027e04f8d5f1b0636346a983e101d211840a0813d1ad60c64661409f995a04fc04f8da71bd235646f1409f82f6010c4a7819f04423af483f8db71b6a332c1f08319102e36b2031cda31b72346c6ab8dc91b96089c0728041027e468c3a58063094a1b52037c00301d6022c04281bf22be42dc0e08071247e067c276838916de2d94144831916fa2e1c037832f072a0b145bc40859d8e4352038c0cf0912046a037c13f01ca08b41d6406381be031202ac52d043100ee5418a7f0a5a2a32001c06300aa0e9418c805504f22d641d2803b00c601bc2e7809f206e02dc07f814101e60e9c1588acd045a2f3c0388085091a064428280bb094a12e45e1805901ce111409383db00061d2a05dc24b178502165ac8071045a0e9c5669037016e010445d831d017600c415f8773010a0e6a079c05500c62d6403785cf0b960e94079854b08561152079c055013e03cc86f82b7178503ce02a8b59074a00ec038806281cf361c0be8c3481bf171c135406f813e01ba062c50b04d5027e02a803b00c60e945ac80710a9609ac3478190810b0a8c16281df01bd01be02a8b59074a00ec031806f00e3152c2a786e7032101be01d805500de09e40319037016e050407f83a5178601642a5848d0a02092c252812707361d3415182c5063a1dcc06f81df017501be01d805516b201bc1d280630a96064403887fb072e0e6c18e82c5049a04642a840718dce153a037c48300aa1f2413540558076018c0768159265900ee02a806100c600ec02a8319062a0c745ac8071017609e401880d9117601bc0a79129094a12fc6c38085008a0f74566858080df05f402a8063206e067c01d831d017600c418c827900de01c445d808502962b340ea875d0fae226c8498c350afa0a92042c0fb206d01c6038831904f1015601d80630632039c037803b00aa2d6405b885f010a0ac44728278810b08d415c91ef051603e41d5407184520c7405d405580c603b40ac854703ba0c5403691130cc619a4263403b80c60e94300803b00de015415c81648077018c1d2815901da01bc0738237062222c40308ecb0a8e0d6c1eb8083033e02fc04f80ff0636129401d869102b501be073806301e603b40ac807120621804041806f1d96151c0cf80bf013e12942698cd7269901be03180f30c0201c481880ed01ce01bc2a380850189015647d808300aa06246498e18818b056426280bf03b901be0cf816902ce01bc81b8a7b124e2e92042c071013e23ec03180f302b203b4042917f032608c43498061010603fc60a834302223712042c07100c603cc0ac80ed063e29b433686011e8e126c26483ed03ba031426383d480e3018c079815901da039c2a3831d063201840ee819f00da12940388dbf1b8a346c6e68da31822372c493804101fe05040968229024901c60218111010a36b46108d271c1a382410f80ff00e204b4092c74506c102160218223010a34545f68d471a8200c41f380e3121102161118085185a34cc7268e47005a038c07f81410e5904464938d33065e380a079c063074a037c18c827901e60cac42f40f381e6037c03183a5063a02ec18c827904520c545ac80f9016e044400b88bb029e0d043c887930e3a1d8c446907f01f60ac41368458822344a403140fb81de152c26d806c81f304740e240f380c60e9418c8279063a02ec114903716a202dc0428063185a05f49438d7a81cf018c482815901da0774055806c81bf28fc6ab40bb9aa6)))) (q (q (ReplayFast.packedGroup 6 0x20ec41a90c500a620043fb87f51d660ddc97d834f02de0edc57e404d8df2039c0638671001a29dc54385e5079e255405f9293009a28cc17c926107e1039e00680e714ee25549748f1e81cf031c2d286f9001a039c00d817102ce052e974896a81cf039c9748aa681cf2aac00d90c50726067455085b900522a9429581230296128c81b80e71a95052e1d483bd155216342f680e78a1e257a063c6f7001a2ab406392e91601031e0b78970816f13f400d404992ce0124575400d801a4312049c4db03e1022e0d981b718b5021618192ca80e331ec0d78d28801b00340f8838f003601c4006838f0dce1694360808b09b6065c813840e80e300340f884db00523d12006c0850dee151c37c85a50dea0e3c03e86e7201e11f418186c1221a0f541b988a9016e0e344e286e90db648fc1af82ef06c601c404981910922064c4698fbf0b3e039c830883d1002031c00684351e1e279a063c439077a0ea42498385135620ba049c8a90126052c1574071a0e607bc038409388fa1b0488683d5115206ac6c58438810b1bdc1c791a7204201f42a3838d0dce1ba437c85a50dea1b0436d84430606403c05b8eb9221a021423e923f05de07a40498fa5018e4a6419191e1032a06a40d5c12b04ca062c5da41a9855e229c0064195832600342cf80e7084614ac00d4193983631d422e8df3083e185a049c6c1221a408407680cb2382024c191821b0946208c3949172832324f4157845c831f0f9c8ed417f8d0e161a01cc6230822096c01c857482f71c948c6417782ee30b40c48e1882ef062c0c68c2482bf13a4175413b94aa04ec51986810b3a3be43098a4725be292429b801b12a2004c3b280be82773b3482d86e11e4e293c528867f148e3ec452440fb84821a62079c321064a08f41a39198819f02741bb807b06ba0dbc91e825d020502ce1ba800a813b0d244ba407b813a25d2021d0331509006e03d801b13a2010c160801b13a21c04021c0b313a603cc00d89d125d2273406789cb0b66010a067d2e90c560322059c9d7003612244e8407b8036274403d848913ad01ee00d89d1237e275427489d30ce2136c4e592e90166273200dc01b0136275497489cd0ae2275400d92e9139a136c27489cb0052274c2d989d680374ba44e680cf13aa01ec4e5801b13ae18347ca88471e2603ec4e48591127903ee00d89d7019e275497489cd00f60adc21d89c713963f144e786750167105c49e401b8166204c00d89d32086147437b858b13920ad47eb89c680f7006c4e9868908f202cc41a80cf13aa1794079807b0d9d03ce06780f28167033c05980f3a5d227342b889d481673a643ef801b13a64ba44e680b313964b0421889d70a3a2722059c01b13a6033c4ea85e525d2273496f89c91e2a275c37b8f79253602cc1c9401ba5d2032400d851f019e275497489cd127a143c07d883501e619c42f28303009a272c1b889c90006430a00dc0cf127a03ec41a80f3107a1dec4e38f2f247e26d44d6801b25a903ee4ea86710bca4ba44e685710d9103ce4eb867925d2273474c92c311ea0adc96f89c8819f148427d85df0a4203ec37a87e080f7403c13f4043a37e2752020c04102a615145f981610082151462080410a8a31240208545118e30ea020c1d9008605640b0807b008624f40bb8c3702b2033c5eb80fd005e054c5f6815f1842010c09d8c4301ba0f9c0208449095603cc755833d1f9505de021815302b224f40bb818717a60f9c9a9882e80f730f45ea81871279010e02181b3187205fc0b08159008606c40d980ff035e01040cf815f00f62f644178c3f18462ef4617817d183a08b40749162808705fc0cf815302be05640b0813b00f62f045f58be317da474439f87430f9a05ec5f781b917ca424c5f8817d17c208b45f48be1005e0f9c07483791e6e12a40218be70afa2f7a0bdc17b176105fe0a9817f0a8a2fca0bfc1b302fd05f67bf817d20f905fe2a28c4882fb44f415d85fd075505ee0d781b717dd05de5f68187178105d62248445190d0596297853115e1058e0c5818717b505760db81b318bd056e0d78ca482af06e417941558a4203ea0a6c5451379052e7df850f0b3d051e24a8018826b04d41398b22828b4894119413f83a6259209ec42d1bfd04de09b8677140904e6251813d112e22a426d8275268a10e4353882f12c204e209ec275112e0b1c00986ef017d04e656d8265026a14ac29a8b2310722c6209acadb0a6e14a44ec41279b7a24d2039c0730662049c232412d8e021424465412b886e25ca094c2e90c89049e1b780be824b00c48c88bdc822f0c448f041159e7625aa088c5ef0c99043e1be82fb0d02079a052c67f08ea3fdc41a86cf0b6e16ec7ef40699dfe18247fd806904b20b9c08c858e80d318247fd8299053a080405180a500d20ee2085c68b1071041608f860d15423fd453e40fb8136152207cc2ef055e003a06dc0f901b6304a07ccc7101c22eda079c1b308c503ae35e8bfc81cf109457a40e585e2168a06fc63f04ed033e0018b1481931a144f640c58b8e142a05bc6c107fd027e074876e8117123480740858d8a0c2a03fc149030a0452038cf550cc100fe01f810e80db15bc91a4063947a0da4291404589d6152201dce071ca21a4c72c40318e261ae200bce511a6e392c4638e568007005c00190d5175a000c00b90d50076) (q (ReplayFast.packedGroup 6 0x1fba02fc62d00bd018e183830509920e7c278405f81ce11da024c5cd0bb60a6c0f4402382b63542005c26f010e1e1a003c0430016010c25380f10152023c281801f004620b48398295051e46040fc81390a920fcc97f84ef219a453c78d859b118604841868201243a001a005d02525ea012402f818d0015017e1869207230207e40f781e3040639a4283828f0baa102c49280770aa6057c24b9015209e02444ed851103a1012618692072302214400d404382c61a9a01dc51f0b4a004c27281c509b611e40ed8043014244c4818809700764b2c24f83c31ad900ee0218013038a16940ed80a1226240c404b8049001607f4060812f00be11e426d84e50932405c031847909b60f2c347857309860f4412c803b121e0b7c10b403b974e4c3401d40638796479c4148ec91452018a050d1c90025017e00980ab0389010e009847909b642942d280130a3e071426d8363043207a427281db04360184097804308f2230c260805f07863ea40b98b5d08922eaa02fc4c108f22ebc25f8173060a26f431282848087145400981c500c2076c89885a509b60d8c10c821b0546067c0218e8b1d0a395c65283e70252064404480dd01723a7c39b87bb08de10ec08f4043802614540e282190b4a136c1b1850903b6086c8988061054612940cf81f500862eac7258e7b19322ea40948191011202e427c87310e6e1f5c3d084cf0a7e4184338867910763d9c17c91128087004c0e2821903d2169426d836303b6086c898806104a6099c0cf8043014e327404488910e5e1c8c16782890742310424c895d0141010e2d2851500260714030800503b644c426d8363043207a4284847904360a8c252819f03ea0f9c0e08129032205ac0b7816d00862d7402f84d10faa1cec0898c55041f1a3c0b9405f829e052463e831918a9010e27c83e704ce1e6c06e889120ae17c439887350e6e20f441d87d70f761e843e087f509a2133c237853f0d62053c338860d0cf2017c34b8f671206010c17e825083830f9c00984a5033e323c0e0820e8437004c252819f072a313472b8e4b1ca20f9c9a98d3700c2323c0e08449041f224439887370fae1eec3d084cf08de14fc134820e843318ac00941fb83f61062109c4e91fc618f468585af019902d60ed80b4842318e431f827a826f2a5c2094033806604da095c0330255018e0198062835b00cc0d640c180660302107c0330bc5004e0198012840700cc13241038066040a100c033163507f6019920283f700cc7df41f580663eca073c03301cd07a6019837483cf00cc51141e180662b8a0efc0331515075e0198a5283ab00cc4b941d380662aba0e8c0331401073e0198b16834f00cc58741a1948a069c0d08bee839b258c123898e838b136c00c41c1991e037472540a79cf6037464e408d8066029c144808d020506fe01985b48357091c0f68eb912c6263a0d4ca17011a483a0d2c00d1d4106060c0818b16a906762878b04832b00cc581419392aa282c1b58a8f25be29fa0c8c0331eba2a6a04bc033012d05d667a8183187d03a60748954816f071405b4171872e16b20b3c2e71ff9055672281751912112c720412984322c12082c61900ce168409440e986fa47a475187fc813713cc08a403380660552022c54f1b4a011476d4099827e25ba01cd231013100ce2de803900aa003437e811f0072006c08287e70a7203a41b383970d7e00cc37f85a5237a0d8c04d8339154a048c2fa8d34820b003401c801b0dfa3ae46cc8169101d015602980c880731afc37e800d006617fc37f85a5237a0d8c04d8a9f216e3684074803910961fdc08f8339020a01540fe890707a628f2082c6fd001a064a02ac6fd001a1f9c08f86ff0b4a00cc8de8363013603a419c8a9f216e36842f486fb00a63664296840100aa28f417785c305aa2dfa02ac6fd001a1f9c08f80531b3214b435f80330bfe1bfc2d291bd06c6026c54f90b71b4203a401c884b0fee1f0c02a8105056a11342c583c121e501567e480328073047c19c92c30e3631341b380390fce3c2402a8053154900e608f803907a636642948aa481d31bf4006880f14ee059c00d80bf00a6202204dc11f155a2a24586860d1fea42dc5104033801a1bf408f80330dfe2c34306913b1b4205c44074033801a1bf408f86ff0b4a2a7c0c8809b003636f443f871b14b63a9c89c884b045a0f9c07484cb100243ac1d480331fe63f8c2518d99032a067419c8aa512262a820cec8b3121106562d285f681371bf400686ff0b4a064454f819501361f9c407811f017e014c7f18d99075214b44204195801a1bf496f8193817e203a0c8caa925ce2a120b8caad06ca2a2208dc5a5001d039e0068702818f147c97a40b3897a403a04bc5b5016501a62719238809b41d43aa81a48087162c2c6804280930c148fe81fb063e08dc8ff400d801a1bd40248aaf009a006c0b38972809b1bd4024800d1d2a013403489728093003437c80e70092025c57f850708f610547a2868d017d025e37c8049001a2aac0b78f4480930134073800d0092257c034c0bf0d7643140de81f0809b136c0144049801a031c073804d0df21bd408d80490b4a183c0b8926103e2076c08d809712ca179433890c505f60e444a883f106c616d417a806882e3179433e86710d8202fc1b4868d252611e426d90231fc61b2c0b98117107a) (ReplayFast.packedGroup 6 0x54c83890190052041c19f84bf001a006c07381f302ca1d045824033803600cc48a819c80b707b486f81cc803f007c12e80b880b31b1436180c8803b006c00e86c50d820e5c5b040298a0205e4450401d83e2006c00e805b12010076049801d01de07c4246900f0d16006c077903703e2123486a84971296150421c80590a0200a4095401d803a07c2014c0a50175007607790370036041404c810b03d202dc86a83970052056c065801d028e034a082c0ef206e02dc26d80190a9a00341cb40ef8126045c2a58309022e43540cb92e909d2026491f801b016e068402c8377129a0484077854f059a0034136827103da066c08280910dc2212c400812b0cb2086421c858b0752158c4b64121832e4ba400d8059020a04ac68b8036822f169400d894b06120062087c149004d0416073894a81d333ac0da8c528187055c74940b986524062053c05312d5029600d81a301d2144409a4015828e005408240a19cae06d46524047808e06fc0f381cf03be4b640e94047812e039c27481e9037e169402f801b014202944af80b9002618f47e38aa7106e11e43448f470a1e2e5402340a5814a043c51240a5a58e18347fa89550172004c0c98a82808f1894023866f022e030c12f80a524e9028602f80a1189a04ec2f281bf03d2374c98e8c61066a0482050c13b00be28f409481bf189a07a46e9405f803606940b780a1072a017c09680a725d2169407383030d8a0ddc0628857002503162f2894d12ea25ac4aa885704921a0488a8c011866209477e858b04162594343817f245245d491640a780be039c181812d0d8a0b5442b80c51299017e181812d0d8a04ec1bb8233001e0b545059115108e1c3c0fd80532632215c053843d00bd07ee06280f882530b5450640a180360e2c0508129018a257a094c38b012e039c09485a682df028400d816f0716074a0b7c01b034a07ec07381d500260b4c1ca40a1847a069400d80a1032a05bc0ea40a1869a02e4050423d834a006c11e860d06ee11cc087ca0b069a06fc08780a725d2286a11ec97501724b82074ceb900650136074804c81bb037402642118422013201dc62d007507ee31681fa820b041402641a983520132022c045009901e603c804c80e701cc026423b8f9e013203ac075009908de31682f681f318b407c4015802a0132119c62d091d08c61c0804c835b06b4026401d803a013201bc037009908be22d804c845718dc026422987fa0132113c5930099089650b804c844723840264221907e013210fc7570099086e8fd804c843335d402642179d22013206fc0df0099081e7a6804c84070b9402641ff85d201320fec4b1009907e68d6804c83eb160c02641f3996a01320f1c2dd0099075e908804c83a347cc02641cb90fa01320e0c62d0881069e7cb804c83233d3c0264173903601320b6c5a90099039e31680e682d71c0402641698c8201320b1c63f0099057e30f804c82b7186c02641478bfa013209dc62d05dd04e6171804c826f191c026412f8c960132096c12d1aba2952096c9510db60862090c1d71e8204ea086cd21035e31da03cc5a50c9101be03c806e818f06dc44840c5818a004a026c96f009a05a4097404d825a25bc91f801b0242004c26d812d0d8a0c0c42b80e705d6072c23c803b09360ea4811810d025e069c2878a1f018e0dac0268ade825b2aac097816f12dd048600d812d003604840d28137002625ba09bca2703b603dc4b7803b25e90486006812f034e2c4478b8adf024225bc583850f1fc904be9748afe825b12045754129837a1332090c51f00d73a940ff812121ba11fc0358fc282433a940ff811900d63caa08ac303063d01fe3cc905f00fd044e51a818519d1042e86a813705064a1c0a3928706c643541d2401f81da06ec00f40cb801a042a00fd019003e032a075c57309c2004a074c5450c91037607883c881831a9441b40b980a6004a055d00f03d1029e287894c814b15f41684099800225a2045c08b180500ae3048ffb070600aa000c1a512be07544ba800112a202643f5894c813306944ba84a50132300429980aa813306944ba867f000225444af890d108e1c3c0ea80a7200e25b4052896b017219c44b8843f11fa3ae404c40b983aa06944ba867f000225444af890d108e1c3c053900712da3dac52b8964814f02944b5800112a2257c0d289750c2a0dfc28480a70aaa194432b896d06c640cc1038f730b16159c4b8833b1be9029e052896b034a25d433f800112a2257c486884b0c2a093c0ea80a712ca2204055ceb912cd029e08a80a5800225444af81d5034a25d433f890d108e1c3c789884b100221241338615049e215442c86bd08ea3aa44b28a5712da15542f58675200e172444a8f670a121014201896706020bfc38293110ec20ea42af8565045607ca000c1a512ea0754252895f014225ac6008475014e25bc960843b109225940008a5712da155433a80eb12a900060d280a7014225ac4ba896f2582212c30684a5180207544af81bf03d22534052800109ed029e0d284a50142300405381a5094a0284600896b12ea075405c80ab014902e60ea81a512ea02844b582e308ea1294600867f06c642444b686750b8202ae096880e814f25d44af81bf01d22532050c0a11d72026c4b740a18f9e01da04dc09b027d01de03b8970812300344ba4077834a))) (q (q (ReplayFast.packedGroup 6 0x10ec3068077247e04c44a686dd109629bc4b8896504d2147c035889d12d900a60d28974804f069408f8077033e029c91f81d50bca0044306805f01f20d741b18971236e14b41e989668023003401489690b4a004400d809903aa06ac91f894d004e01ac048860d0cfe25b43c28110804f00a4008801b0356075409f89651d7225d421d896a802325d400880290132009c912923f00f625442d280e70052026418186c503aa318406240278b4a039c3068029013207541b1836d12d22534274896b180215740138a0912c900a607384e30052257c4ba802d0b4a02744aa8ab90d020bec424878f08f212742668151023a0cdc19d837b03e2076c058402d80a60324014c2d301cd009e4d4860d03aa04444b64023827e3ae4095401f863e01440fc83050ab6002c494880b017d007611f8238802f36ac28c812e80233ae404d400f8a1e144456e4005816e00142a18545002d00168e480051ca6000c00d800f031630bc3398b6c801f001405b800300360724076809909ae394c941806502550016001801b218a4724009809909ae3002001c19f0003006c00081b3003a000c002805921aa018494380ed03ba010451d81a525d20adc96f8290800b000c00d8001036606dc62f801d02a6077406a807d234e0fe45a290370022150c001801b000206e40db8005191e217464e8c55001e2efc02b83e7005e05248548c7d0e7e08b479b40118006006c0008059002205741848548802300cc001c0030001002e000800b0052002c00d8001037206dc647801d1d42002c00d8001036606dc1cb801f18bd002e0d2801d01da07740b09287001600442d290228023006c0058053003a03b40ee816100c2131402c90d50082021c94391a7000206e40d98d37196605f40c18d45044a0a443e3827d079a08bc69e400b80024ba415b4001803a00440d280010016007e83890190736041c084825d247e0d7c34780aa8017002c00e8001206e01f40a991a707f200b2008c01d0002016481b8011003e4354016401f802200740009037003603a40c38023036a007c72940238022006c000903701d2061c00e8c9f003f151405040118022007c72b4011a18a000400e801b0b4a008c72981b50022327a011c01d000240dc013801f19d639241f39155094a41c200fd0c5019d004600f801a800300048628023019e000402a8ddd1a6a006c02c80c321aa004401e8027003a4a1c99c803f07f6381473f8199045a1cec0278e4880ab006c0008059018643540088027003a2d140ac83fb007e39fc8e8873f0e4e113c6a181b11c9100fe000801b003a15146a881b11cad008e00d800100b2030c86a8011003a060c94383fa80232fbc0d88c2e8017015404c4001804e016400e91a70022000486a80ed250e4ce40be81dd00820694005807f02360202005c18919b6334c137800b129a0a8c91f83988003004400e801b000206140c4805c80030074000801a8023007400d8011014a0006000854500450006013801d0036022c011800109be00fc1f380e308424634392872b0f761cf423891d101ce016c3488159168a043404f80b9029e050c03886a91a9d02e621080e3231a1c943eb889e807f325c0d78d428003009c02c801d003603c40f78ecb1956016c03891d10e861f34849803f035e325c65183e7113e4554348800101ce48fc1159190807f47443a187cd01fa31746a183e7113e455401f869100020434073923f01bd0296008801d0036008c2d2808b0316061c02ec4df03de016e62981af1961004600e805921aa4a1c008802d829a20ba008c01d00b2435407681dd0082469c0be9339250e009c02d805d195600f4016808101c208b40088d4319620f9c7a9408199a637cc6f58421021d00461168010805b336c7058861021d0046070802d002233e46778421031e05ea008c0e1010e0044133877c802307a41a88323215e0a4c39f83eb07c60f9c3938e831cba00448cb405d803a016486a80ed03ba01040139339250e00f42a2811b19fe03f4709822d01c23a148b18cfe80b7007402c90d501da0774020802726724a1c8d3817d007a006c6eb813d1a5e08b407f817d1bae038467291631c55007e00f8126804f0694013801d234e01f402c801b00b6151c14b84e3010203b402e86a31236008a02ecc450395016e02c801d0172016c02e903702e9016e0138e8b0b4a030400e8059017230fc73b80e31d1616947438421231a1cac3dd87250e7a009c0b5807d0d0e016c06880a508d649f41f08e891cc616642bb8fed123603346a48fa5215e4a1c67a40a587821694221860f1fda10e44ba8adb026625ea02dc0270d0e007402c80b9187e038c8c6872b0f76469c03e801b1ce20f6c05e846b1936110c030933920de393c65c82c5059207047f74027804e016c73b405d80b2007400d80b91a9205d40d792871935009e00e805900b63a2c2d280e71d0e029405c8c3f010e038c21087c7231a398c39587bb08e211a402e83db088639c47f68433004e40dc67a40b9a34e01f400d83f921aa054c26c40a5830e062c67a81ef187d016e00e816103ba03b42a3805900360c240114033803a03b40ee81610a91000e00e85470b4a00340149287204600740768c830036016c01980028053003400d802901860e5c2d2808b00b20c0c889800d0b4a006c02d92e9006500a62d2801d00b2) (ReplayFast.packedGroup 6 0x2008c009000600040ec81db0022169400a40118002006c0029024801b002400280030452003c626808d01c9002600681e9060600240818011000a000400d9213037a076c00f902503b2076c00280030a8a0c9c00b88ad025d0046002801922be00340f48001038607c400d84b701650036000801b000a00340e28bdc801b002481a81bf0002000c03981a5033e00140ed92cb0cd600348af907302e6106c1ca8c4d0066150c00e400d800600040398005259607640ed8009206a06fc00d81a5001a00c42a19085037a01841038c19044d003e0028395189a228a004c009000601cc000400d800a0e540df86f0801317742ed8003001a002400780110026076c0004013800a004c0f4835504ba007c13080110bae1744001800103b2008428c81368043000c8108067042e0c8c0b692da803f36ac17640138022004c00685d70ba2001400180290062007c07a804c803f00040088005259619b433385d70ba2000c2d280790036150c0ec8c1900ea22b4261401381e23ff2008c00d000a0044009828322be071c0004013802200342eb8005000607a41aa826104c6004c191801f015a023410481e3035215ac2d28f00803f001400cc1970b4a22ba009c01103d2097400680090bba175c2ed85d1000a420c92081e500da1ddc2b482a7025a0002008c00d001217742ed8003001f48fc0e881a51899003600281a5001a003c0088357203a0214844908317ba03cc00c40118006069400685dd0bae176c2e88005072a009c12f82b300f20492007c5dd0bb6000c91f8010801b0d4c1ca825303d1002600280090b4a16b42a380012046006a004c001000a002401985ad0bba175c2ed85d103b601b402140098bae176c2e88005000601e414680750002228c121801b03b2076c2b982a1075d001600280010b4a006c2728003001200640ed800d002a025a006c0010c56006a004c495000b00e40ac8003034a0024009847900e605e400280f1001a03748c080af0152136c7e391c9247e00840478549078606f426181910cc60884626821102aa080404a8486801b00e400685470836056400181a50012004c23c819f000a03c408c806f1dfe0ee40b3800f22be47240de9283020606fc00e8c4d0406088a00ece171c3631fc70a83e715323a7a007c0a30ada08548fe400d8012069497a8012801300e40f78005807200040018005006e006c0ed85dd0baa10242068479008a13242a382db077207dc0f5801d046a078a002c001000a0e9418a802d001a070c06c81f0800b00340cf800302b2003c03981a50036076c2528005003e008c06d8c27190238dc6ea8025063642241a588b11b5e08746e1826d00110096640819f000623ec15e8177037a020c0a093410e961ccc0638e28804705640c48c1b17760224011831121123ac445881bf1822484c154812c8047067c00188fb045a4cfc856817705460aa41ca8c11028a045200fc01b000a05640018073226a136c007800d0a92058c0b48023004a0c0c18b801e804b000c039913503b6006c18f82051f8d008e00d8003034a01cc0f98491098a35b40de835b0fcd0016007800d02b2006c0ed80250056008c0d2831d062a0c640028479201e1a3c00d4005800607a41ca8c4d000a099c0ff8ba11916380c6168dc51b6603641eb80d718163932011c003004500ae00181f50095009618e801b08f2083c3628048801f22a400781950a1a0782006c0350376472400d40038002006c049800d004a000c0ac83190002039c00d81db01620dea006c0250006169400680390a8e056400080e7033e006c0ed868908f2130c034900f020201840238fe304263d1c8da802b00c603ec6854039800200d6049801a806728d40c68112804b000400d80030b4a20dc0734005872a3134002401b806a004a001c1a50002006c00181a50002004c05a85a68007000c81b9129034a136c513854903b603dc01d401b802600ec97a40038036000405f802503b603dc0018001034a00ea012c01b0002289c05f401b834a000c000819f247e004c02f80250d1200ea001c54f0a92000c00d80391aba00cc07540398036136c05f403383b648fc18182370a320832017cf7d02e100b60c08b58805340c40df4027802206fa011d27b035900460e883948017075401180110015008e0138023013248fc4a6402792aa4ba4013802d002208c40b580290d02008c4b4896b12ca11d475487e30fa207f2016c02305c200a2013c971029600a42f9826725d2008c04c801112d216cc284812b004e0d8c91289511e42212c0eb89510d6e00444b3840108ae086c4b6402780521b6c974802318024af48db80390c26259a011c62b0052004411d8d9a8023009c04c8011004600b41c5923f01f100b60138099247a009c04c8023002249ec07c402383aa06944ba802d0bca006c29b8597108e1c3c017803d00660d8c37686cf12da14240358022807b006c013801125a225545378f908067009c04c801106b23f4c07c402f805a006c29b8597108e1c3c1bb802f0a12008c01e8363006500f6376806b12d900ce016801b12aa048c29b80270022193c6a8402f8a6e165c423870f10921f443c7884b0fee19fc30685e50d9210f4329865512aa048c2599055096a0f742148f34805b25a4013c0010022009c27182eb03b603da013c029014e0754013801b0a62)) (q (ReplayFast.packedGroup 1 0xe00085a50012004491f81a5000a00ba000c0090006051c002800102be04e410f8079000d00060048003002248fc0d28147001e00341ca81a72572) (ReplayFast.packedGroup 0 0x580050002169400190250035))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25930 : (runProg 6 (evenMask 217) (s25930,get4 s25930 0) p25930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h91 h96 h104 h106 h111 h112 h115
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s25930 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z901 90),Z5052,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u53 Z1885 53),Z6788,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),(R Z7696 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4134,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z6997,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),(R (R Z7839 u64 64) u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4491,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R Z5629 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z7172 u64 64),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,(R u112 Z3307 112)⟩,⟨⟨(R u13 Z656 13),(R Z4847 u78 78),(R u13 Z656 13),(R u13 Z656 13)⟩,⟨Z1568,(R Z6489 u64 64),Z1568,Z1568⟩,⟨(R u115 Z2659 115),(R Z7462 u104 104),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z5124 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,Z6835,Z1939,Z1939⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7745 u111 111),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨Z251,(R (R Z4202 u32 32) u96 96),Z251,Z251⟩,⟨Z1128,(R (R Z5509 u32 32) u96 96),Z1128,Z1128⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7033 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3085⟩,⟨⟨Z506,Z4634,Z506,Z506⟩,⟨(R (R u90 Z1337 90) u122 122),Z5683,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7235 u111 111),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3372⟩,⟨⟨(R u13 Z706 13),(R Z4882 u78 78),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R u65 Z1692 65),Z6588,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2699 115),(R Z7488 u64 64),(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z5226,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u104 104),(R Z6877 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2903,(R Z7776 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z317,(R Z4358 u91 91),Z317,Z317⟩,⟨Z1167,Z5541,Z1167,Z1167⟩,⟨Z2235,Z7077,Z2235,Z2235⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z554 4),(R Z4740 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5794,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u112 Z2492 112),(R Z7279 u104 104),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3418⟩,⟨⟨Z748,(R (R Z4966 u32 32) u96 96),Z748,Z748⟩,⟨Z1765,Z6731,Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z7588,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4038 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5267,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,Z6934,Z2034,Z2034⟩,⟨(R u57 Z2929 57),(R (R Z7807 u64 64) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4438 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1211,(R (R Z5595 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u112 Z2273 112),Z7132,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z590 68),(R Z4818 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u77 77),Z6156,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2582,(R Z7431 u111 111),Z2582,Z2582⟩,Z3488⟩,⟨⟨(R u65 Z840 65),Z5001,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),Z6752,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R Z7661 u104 104),Z2753,Z2753⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,Z5065,Z913,Z913⟩,⟨(R u117 Z1903 117),(R Z6792 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R Z7719 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z4142,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1116,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R Z7003 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3028 121),(R Z7846 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R Z7196 u104 104),Z2348,Z2348⟩,Z3321⟩,⟨⟨(R u13 Z660 13),(R Z4855 u78 78),(R u13 Z660 13),(R u13 Z660 13)⟩,⟨Z1573,Z6533,Z1573,Z1573⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7471 u111 111),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z5135,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,(R Z6845 u111 111),Z1948,Z1948⟩,⟨(R u117 Z2847 117),(R Z7755 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4224,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,(R (R Z5515 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2194,Z7038,Z2194,Z2194⟩,Z3096⟩,⟨⟨Z517,Z4678,Z517,Z517⟩,⟨Z1344,Z5721,Z1344,Z1344⟩,⟨Z2413,(R Z7245 u111 111),Z2413,Z2413⟩,Z3378⟩,⟨⟨Z712,(R Z4903 u78 78),Z712,Z712⟩,⟨Z1712,(R (R Z6669 u64 64) u104 104),Z1712,Z1712⟩,⟨Z2704,(R Z7509 u111 111),Z2704,Z2704⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R (R Z6882 u64 64) u111 111),Z1986,Z1986⟩,⟨(R Z2909 u104 104),(R (R Z7784 u104 104) u111 111),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z327,Z4386,Z327,Z327⟩,⟨Z1175,Z5556,Z1175,Z1175⟩,⟨(R Z2240 u111 111),(R Z7081 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4750 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1436 90),Z5824,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z7284 u111 111),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3425⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4980 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u115 Z1797 115),Z6736,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2736 53),Z7608,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4076,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨(R Z2051 u48 48),(R Z6943 u111 111),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2940 121),(R Z7812 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4456 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1221,(R (R Z5600 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7141,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3246⟩,⟨⟨(R u13 Z603 13),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u13 Z603 13),(R u13 Z603 13)⟩,⟨Z1510,Z6309,Z1510,Z1510⟩,⟨Z2599,Z7439,Z2599,Z2599⟩,Z3495⟩,⟨⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R Z6758 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R Z7674 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u51 51),Z5107,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u117 Z1911 117),Z6814,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),(R Z7729 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4166,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1120,(R Z5455 u91 91),Z1120,Z1120⟩,⟨(R u106 Z2169 106),Z7018,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3052,(R (R Z7852 u64 64) u111 111),Z3052,Z3052⟩⟩,⟨⟨(R Z462 u42 42),Z4550,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u90 Z1317 90),(R (R Z5649 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2368,Z7200,Z2368,Z2368⟩,Z3337⟩,⟨⟨Z664,(R Z4868 u78 78),Z664,Z664⟩,⟨Z1599,Z6549,Z1599,Z1599⟩,⟨Z2681,(R Z7477 u104 104),Z2681,Z2681⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3866,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z5171,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1968,(R Z6860 u111 111),Z1968,Z1968⟩,⟨(R Z2880 u64 64),Z7759,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z301,(R (R (R Z4318 u32 32) u91 91) u96 96),Z301,Z301⟩,⟨Z1152,(R (R Z5520 u32 32) u96 96),Z1152,Z1152⟩,⟨Z2210,(R Z7050 u111 111),Z2210,Z2210⟩,(R Z3101 u122 122)⟩,⟨⟨(R Z540 u91 91),Z4690,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1353,Z5728,Z1353,Z1353⟩,⟨Z2417,(R Z7256 u64 64),Z2417,Z2417⟩,Z3385⟩,⟨⟨(R u13 Z717 13),Z4919,(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1735,Z6714,Z1735,Z1735⟩,⟨Z2709,(R Z7528 u111 111),Z2709,Z2709⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3959,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1044,(R (R Z5244 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2016,Z6897,Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R Z7790 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z332,Z4407,Z332,Z332⟩,⟨Z1181,Z5565,Z1181,Z1181⟩,⟨(R (R Z2264 u42 42) u48 48),Z7114,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3183⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,Z5872,Z1474,Z1474⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z7291 u64 64) u111 111),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,Z3443⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R Z4987 u32 32) u96 96),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u115 Z1805 115),Z6740,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u117 Z2741 117),(R Z7642 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4092,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1092,Z5308,Z1092,Z1092⟩,⟨(R Z2056 u48 48),Z6972,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2947 57),(R Z7824 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4465 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1231,(R (R Z5607 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 Z2287 112),(R (R Z7162 u64 64) u104 104),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u13 Z615 13),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u13 Z615 13),(R u13 Z615 13)⟩,⟨Z1535,(R Z6340 u111 111),Z1535,Z1535⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7447 u104 104),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3503⟩,⟨⟨Z877,Z5026,Z877,Z877⟩,⟨(R u68 Z1854 68),Z6762,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7681 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u115 Z956 115),(R (R Z5118 u32 32) u96 96),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1919,(R Z6823 u104 104),Z1919,Z1919⟩,⟨(R u117 (R u115 Z2833 115) 117),Z7737,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨Z236,Z4182,Z236,Z236⟩,⟨Z1124,(R Z5478 u91 91),Z1124,Z1124⟩,⟨(R u106 Z2180 106),(R (R Z7026 u64 64) u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4610,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 Z1326 90),Z5655,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 Z2377 112),Z7217,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3353⟩,⟨⟨Z670,(R Z4875 u78 78),Z670,Z670⟩,⟨(R Z1603 u96 96),(R Z6560 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u115 Z2694 115),Z7484,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5214 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u104 104),(R (R Z6871 u104 104) u111 111),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2894,Z7764,Z2894,Z2894⟩⟩,⟨⟨Z307,(R Z4338 u91 91),Z307,Z307⟩,⟨Z1161,Z5533,Z1161,Z1161⟩,⟨Z2223,Z7071,Z2223,Z2223⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z545 u91 91),Z4722,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1367,Z5751,Z1367,Z1367⟩,⟨Z2421,Z7268,Z2421,Z2421⟩,Z3412⟩,⟨⟨(R u13 Z721 13),Z4929,(R u13 Z721 13),(R u13 Z721 13)⟩,⟨(R u106 Z1749 106),(R Z6725 u104 104),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2722 53),Z7574,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5252,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6908,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2921 57),(R Z7796 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4426 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z5586,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7124,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u68 Z583 68),(R (R Z4805 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1495,Z6016,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7423,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3469⟩,⟨⟨(R u112 Z791 112),Z4994,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1822 4),(R Z6745 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2749 117),(R Z7651 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4118,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1100,(R Z5422 u91 91),Z1100,Z1100⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6981 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7835 u104 104),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z387,Z4470,Z387,Z387⟩,⟨Z1235,(R (R Z5623 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u13 Z2308 13),(R Z7167 u111 111),(R u13 Z2308 13),(R u13 Z2308 13)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u13 Z623 13),(R Z4840 u78 78),(R u13 Z623 13),(R u13 Z623 13)⟩,⟨Z1564,Z6436,Z1564,Z1564⟩,⟨(R u115 Z2647 115),(R Z7452 u64 64),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3528⟩,⟨⟨Z894,Z5034,Z894,Z894⟩,⟨Z1871,Z6782,Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z903,Z5055,Z903,Z903⟩,⟨(R u53 Z1888 53),Z6789,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2786 117),Z7701,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z175,(R (R Z4137 u32 32) u96 96),Z175,Z175⟩,⟨Z1107,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1107,Z1107⟩,⟨(R u121 Z2123 121),Z6999,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),(R (R Z7840 u104 104) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4498,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5630 u32 32) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2345 u77 77) u111 111),Z7190,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,(R Z3312 u96 96)⟩,⟨⟨(R u13 Z657 13),(R Z4848 u78 78),(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1569,(R Z6492 u64 64),Z1569,Z1569⟩,⟨(R u115 (R Z2660 u113 113) 115),Z7464,(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z5125 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,(R Z6836 u111 111),Z1942,Z1942⟩,⟨(R u117 (R u115 Z2844 115) 117),(R Z7747 u64 64),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨Z264,(R (R Z4203 u32 32) u96 96),Z264,Z264⟩,⟨Z1129,(R (R Z5510 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z7034 u111 111),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3086⟩,⟨⟨Z512,Z4638,Z512,Z512⟩,⟨(R (R u90 Z1338 90) u122 122),Z5686,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u112 Z2388 112),(R Z7237 u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3373⟩,⟨⟨(R u13 Z707 13),(R Z4893 u78 78),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨(R u65 Z1698 65),(R Z6589 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2700 115),Z7497,(R u115 Z2700 115),(R u115 Z2700 115)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z5233,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R Z6878 u111 111),Z1977,Z1977⟩,⟨(R Z2906 u104 104),Z7778,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z321,(R Z4362 u91 91),Z321,Z321⟩,⟨Z1169,Z5551,Z1169,Z1169⟩,⟨(R Z2236 u111 111),Z7078,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z555 4),(R Z4742 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u26 26),Z5795,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2493 112),(R (R Z7280 u104 104) u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3420⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4970,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1787,Z6733,Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z7593,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4069 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),Z5277,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2040,Z6936,Z2040,Z2040⟩,⟨(R u121 Z2935 121),(R Z7809 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4446 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R (R Z5596 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u112 Z2274 112),Z7133,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z592 68),(R Z4825 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,Z6193,Z1500,Z1500⟩,⟨Z2583,Z7432,Z2583,Z2583⟩,Z3489⟩,⟨⟨(R u65 Z843 65),Z5003,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z6753,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z7663,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R (R Z5089 u32 32) u91 91) u96 96),Z917,Z917⟩,⟨(R u117 Z1905 117),Z6798,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2805,(R (R Z7720 u104 104) u111 111),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z202 65),Z4143,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1117,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨(R u106 Z2164 106),Z7005,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u115 Z3036 115) 121),(R (R Z7847 u64 64) u111 111),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4518,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1280 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2356,Z7197,Z2356,Z2356⟩,Z3323⟩,⟨⟨(R u13 Z661 13),(R Z4856 u78 78),(R u13 Z661 13),(R u13 Z661 13)⟩,⟨Z1593,Z6537,Z1593,Z1593⟩,⟨Z2666,Z7472,Z2666,Z2666⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z5157,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,(R Z6847 u64 64),Z1949,Z1949⟩,⟨(R u117 Z2848 117),(R (R Z7756 u104 104) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z277,Z4230,Z277,Z277⟩,⟨Z1137,(R (R Z5517 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2196,Z7042,Z2196,Z2196⟩,Z3097⟩,⟨⟨Z518,Z4679,Z518,Z518⟩,⟨Z1346,Z5722,Z1346,Z1346⟩,⟨Z2414,Z7248,Z2414,Z2414⟩,Z3380⟩,⟨⟨Z714,Z4907,Z714,Z714⟩,⟨Z1718,(R (R Z6672 u64 64) u104 104),Z1718,Z1718⟩,⟨Z2705,(R Z7511 u64 64),Z2705,Z2705⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,Z6886,Z1995,Z1995⟩,⟨(R Z2910 u104 104),(R (R Z7786 u64 64) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z328,Z4388,Z328,Z328⟩,⟨Z1177,Z5558,Z1177,Z1177⟩,⟨Z2242,Z7091,Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z563 4),(R Z4754 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5833,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z7287 u111 111),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3427⟩,⟨⟨Z758,(R (R Z4982 u32 32) u96 96),Z758,Z758⟩,⟨(R u115 Z1799 115),Z6737,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u117 Z2737 117),(R Z7619 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4080,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,Z5288,Z1087,Z1087⟩,⟨(R Z2052 u48 48),(R Z6945 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2941 121),(R Z7814 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4459 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1224,(R (R Z5604 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7142 u111 111),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u13 Z606 13),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u13 Z606 13),(R u13 Z606 13)⟩,⟨Z1520,Z6312,Z1520,Z1520⟩,⟨Z2602,Z7440,Z2602,Z2602⟩,Z3498⟩,⟨⟨(R Z859 u113 113),Z5011,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1838 4),Z6759,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R (R Z7675 u104 104) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z944,Z5112,Z944,Z944⟩,⟨(R u117 Z1913 117),Z6819,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4167,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R Z5473 u91 91),Z1121,Z1121⟩,⟨(R u106 Z2171 106),(R Z7021 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3072⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4590,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1319 90),(R (R Z5650 u32 32) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7201 u64 64),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3341⟩,⟨⟨Z666,(R Z4872 u78 78),Z666,Z666⟩,⟨(R (R Z1600 u91 91) u96 96),Z6553,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2683,(R (R Z7478 u64 64) u104 104),Z2683,Z2683⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3868,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,(R Z6862 u64 64),Z1969,Z1969⟩,⟨(R Z2881 u64 64),(R Z7760 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z302,(R (R (R Z4319 u32 32) u91 91) u96 96),Z302,Z302⟩,⟨Z1157,Z5523,Z1157,Z1157⟩,⟨Z2212,(R Z7052 u64 64),Z2212,Z2212⟩,(R Z3102 u122 122)⟩,⟨⟨Z541,Z4692,Z541,Z541⟩,⟨Z1358,Z5729,Z1358,Z1358⟩,⟨Z2418,Z7261,Z2418,Z2418⟩,Z3386⟩,⟨⟨(R u13 Z718 13),Z4920,(R u13 Z718 13),(R u13 Z718 13)⟩,⟨(R Z1736 u42 42),Z6716,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2710,Z7535,Z2710,Z2710⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3994 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1053 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2022,(R Z6898 u111 111),Z2022,Z2022⟩,⟨(R u57 Z2917 57),(R Z7791 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z333,Z4410,Z333,Z333⟩,⟨Z1182,Z5574,Z1182,Z1182⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z7115 u111 111),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u68 Z577 68),(R Z4780 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,Z5914,Z1475,Z1475⟩,⟨(R u112 (R Z2506 u104 104) 112),Z7407,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,Z3446⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R Z4988 u32 32) u96 96),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u115 Z1808 115),(R Z6742 u104 104),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u117 Z2743 117),Z7643,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4107,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1093,Z5310,Z1093,Z1093⟩,⟨Z2083,(R Z6976 u104 104),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R Z7827 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4466 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1232 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z7163,Z2295,Z2295⟩,(R Z3263 u111 111)⟩,⟨⟨(R u13 Z618 13),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u13 Z618 13),(R u13 Z618 13)⟩,⟨(R u90 Z1544 90),Z6361,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7448,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3505⟩,⟨⟨(R Z885 u26 26),Z5027,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1859 68),(R Z6763 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z7682 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5119 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1924,Z6825,Z1924,Z1924⟩,⟨(R u117 Z2834 117),(R Z7738 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z248,(R Z4194 u91 91),Z248,Z248⟩,⟨Z1125,(R Z5484 u91 91),Z1125,Z1125⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7028 u111 111),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3076⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4614,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u90 Z1328 90),Z5661,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2379 106),Z7223,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3355⟩,⟨⟨Z672,(R Z4879 u78 78),Z672,Z672⟩,⟨(R (R Z1604 u91 91) u96 96),Z6561,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u115 Z2696 115),(R Z7485 u64 64),(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3876,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5220 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1973 u104 104),(R (R Z6873 u64 64) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2896,(R Z7765 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z311,(R Z4346 u91 91),Z311,Z311⟩,⟨Z1163,Z5534,Z1163,Z1163⟩,⟨Z2224,Z7072,Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z546,Z4727,Z546,Z546⟩,⟨Z1394,Z5790,Z1394,Z1394⟩,⟨(R Z2423 u48 48),(R Z7269 u111 111),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3413⟩,⟨⟨Z736,Z4934,Z736,Z736⟩,⟨(R u106 Z1752 106),Z6727,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2724 53),(R Z7577 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z5255,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6913,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2922 57),(R Z7803 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4428 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1205,(R (R Z5589 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z7125 u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3211⟩,⟨⟨(R u68 Z586 68),(R (R Z4810 u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u77 77),Z6061,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2560,Z7424,Z2560,Z2560⟩,Z3470⟩,⟨⟨(R u112 Z793 112),Z4998,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1825 4),(R Z6747 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),Z7656,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4120,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1101,(R Z5423 u91 91),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6989 u111 111),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3002 57),(R (R Z7836 u64 64) u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4478,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u13 Z2313 13),Z7168,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3301⟩,⟨⟨(R u13 Z653 13),(R Z4841 u78 78),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨Z1565,Z6453,Z1565,Z1565⟩,⟨(R u115 Z2648 115),Z7457,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3531⟩,⟨⟨(R u90 Z895 90),Z5035,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1874 53),Z6783,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),Z7688,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z905 90),Z5056,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1891 53),(R Z6790 u111 111),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2787 117),(R Z7702 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4138 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1110,Z1110⟩,⟨(R u121 Z2125 121),(R Z7000 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3026 121),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4499,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5631 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2346 u77 77),Z7192,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3317⟩,⟨⟨(R u13 Z658 13),(R Z4850 u78 78),(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1571,Z6493,Z1571,Z1571⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7468 u104 104),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z5126 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,Z6839,Z1945,Z1945⟩,⟨(R u117 (R u115 Z2845 115) 117),(R Z7751 u111 111),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨Z270,Z4218,Z270,Z270⟩,⟨Z1132,(R (R Z5512 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2189,(R (R Z7035 u64 64) u111 111),Z2189,Z2189⟩,Z3087⟩,⟨⟨Z514,Z4639,Z514,Z514⟩,⟨(R (R u90 Z1339 90) u122 122),Z5706,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u106 Z2391 106),Z7238,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3375⟩,⟨⟨(R u13 Z708 13),(R Z4899 u78 78),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R u65 Z1700 65),(R Z6592 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2701 115),Z7503,(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,Z6879,Z1982,Z1982⟩,⟨Z2907,(R Z7779 u111 111),Z2907,Z2907⟩⟩,⟨⟨Z322,(R (R Z4370 u32 32) u96 96),Z322,Z322⟩,⟨Z1172,Z5553,Z1172,Z1172⟩,⟨(R Z2237 u111 111),(R Z7079 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z557 4),(R Z4743 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5815,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 Z2496 112),(R (R Z7282 u64 64) u104 104),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3422⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4975,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R Z1788 u51 51),Z6734,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u53 Z2732 53),Z7601,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4070 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1070,Z5282,Z1070,Z1070⟩,⟨Z2042,Z6937,Z2042,Z2042⟩,⟨(R u121 Z2937 121),Z7810,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4454 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1215,(R (R Z5597 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u112 Z2275 112),(R Z7134 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3237⟩,⟨⟨Z595,(R (R (R Z4826 u32 32) u78 78) u96 96),Z595,Z595⟩,⟨Z1508,Z6220,Z1508,Z1508⟩,⟨Z2585,(R Z7433 u64 64),Z2585,Z2585⟩,Z3491⟩,⟨⟨(R u65 Z849 65),Z5004,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z6755,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7666 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5102 u32 32) u96 96),Z938,Z938⟩,⟨(R u117 Z1907 117),Z6802,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z7723,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4154,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R u106 Z2166 106),(R Z7006 u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3037 121),(R (R Z7850 u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z440,Z4522,Z440,Z440⟩,⟨(R u90 Z1315 90),(R (R Z5647 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2357,Z7198,Z2357,Z2357⟩,Z3325⟩,⟨⟨(R u13 Z662 13),(R Z4857 u78 78),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨Z1594,Z6541,Z1594,Z1594⟩,⟨Z2677,(R Z7475 u104 104),Z2677,Z2677⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z5168,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z6852,Z1957,Z1957⟩,⟨Z2859,(R Z7757 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z279 u78 78),Z4238,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1146,(R (R Z5518 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2198,Z7048,Z2198,Z2198⟩,Z3098⟩,⟨⟨Z519,Z4682,Z519,Z519⟩,⟨Z1347,Z5723,Z1347,Z1347⟩,⟨Z2415,Z7253,Z2415,Z2415⟩,Z3382⟩,⟨⟨Z715,(R (R Z4908 u32 32) u96 96),Z715,Z715⟩,⟨Z1724,(R Z6692 u111 111),Z1724,Z1724⟩,⟨Z2706,Z7518,Z2706,Z2706⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1998,Z6889,Z1998,Z1998⟩,⟨(R Z2911 u104 104),Z7787,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z329,Z4398,Z329,Z329⟩,⟨Z1178,Z5562,Z1178,Z1178⟩,⟨Z2252,Z7103,Z2252,Z2252⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z5836,Z1447,Z1447⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7289 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3428⟩,⟨⟨(R Z779 u32 32),(R (R Z4983 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1802,Z6738,Z1802,Z1802⟩,⟨(R u117 Z2739 117),Z7623,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4086,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,Z5289,Z1088,Z1088⟩,⟨(R Z2054 u48 48),Z6967,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2944 121),(R Z7819 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4462 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),(R (R Z5605 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2282 106),(R Z7159 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3259⟩,⟨⟨(R u13 Z608 13),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u13 Z608 13),(R u13 Z608 13)⟩,⟨(R u90 Z1531 90),Z6316,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2605,Z7442,Z2605,Z2605⟩,Z3500⟩,⟨⟨Z864,Z5021,Z864,Z864⟩,⟨(R u68 Z1848 68),Z6760,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R (R Z7677 u64 64) u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z947 115),(R (R Z5115 u32 32) u96 96),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u117 Z1914 117),Z6820,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),(R Z7735 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4174,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1122,(R Z5475 u91 91),Z1122,Z1122⟩,⟨(R u106 Z2175 106),(R Z7023 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4591,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1320 90),(R (R Z5651 u32 32) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 (R u106 Z2375 106) 112),Z7211,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3351⟩,⟨⟨Z667,(R Z4873 u78 78),Z667,Z667⟩,⟨(R (R Z1601 u91 91) u96 96),Z6556,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2690 u51 51),Z7479,(R Z2690 u51 51),(R Z2690 u51 51)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5211 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1970,Z6865,Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R Z7762 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z303,(R Z4322 u91 91),Z303,Z303⟩,⟨Z1158,Z5530,Z1158,Z1158⟩,⟨Z2215,Z7069,Z2215,Z2215⟩,(R Z3104 u122 122)⟩,⟨⟨(R Z543 u91 91),Z4714,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,Z5730,Z1363,Z1363⟩,⟨Z2419,(R Z7262 u111 111),Z2419,Z2419⟩,Z3388⟩,⟨⟨(R u13 Z719 13),(R (R Z4924 u32 32) u96 96),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R u106 Z1743 106),Z6719,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2718,Z7542,Z2718,Z2718⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1056 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6900 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2918 57),(R Z7793 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,(R (R Z4422 u32 32) u96 96),Z334,Z334⟩,⟨Z1186,Z5576,Z1186,Z1186⟩,⟨(R Z2266 u42 42),(R Z7117 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,Z5972,Z1478,Z1478⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7409,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3455⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4989 u32 32) u96 96),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1813,Z6743,Z1813,Z1813⟩,⟨(R u117 Z2744 117),Z7648,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4108,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1097,Z5312,Z1097,Z1097⟩,⟨(R u57 Z2095 57),Z6978,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R (R Z7831 u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4467 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1233 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u13 Z2299 13),(R Z7164 u111 111),(R u13 Z2299 13),(R u13 Z2299 13)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u13 Z621 13),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6388,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7449,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3524⟩,⟨⟨(R Z888 u26 26),Z5028,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1860 68),Z6780,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),Z7683,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5121 u32 32) u96 96),Z970,Z970⟩,⟨Z1935,(R Z6826 u111 111),Z1935,Z1935⟩,⟨(R u117 Z2835 117),(R Z7740 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z249,Z4198,Z249,Z249⟩,⟨Z1126,(R Z5487 u91 91),Z1126,Z1126⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7030 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R Z3077 u64 64)⟩,⟨⟨Z493,Z4618,Z493,Z493⟩,⟨(R u90 Z1331 90),Z5672,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u106 Z2380 106),(R Z7224 u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3357⟩,⟨⟨Z678,(R Z4880 u78 78),Z678,Z678⟩,⟨(R u1 Z1663 1),(R Z6565 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2697 115),(R Z7486 u111 111),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3594⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u104 104),Z6874,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2898,(R Z7766 u111 111),Z2898,Z2898⟩⟩,⟨⟨Z315,(R Z4354 u91 91),Z315,Z315⟩,⟨Z1164,Z5539,Z1164,Z1164⟩,⟨Z2225,Z7073,Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1403,Z5792,Z1403,Z1403⟩,⟨(R Z2425 u48 48),(R Z7271 u64 64),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3415⟩,⟨⟨Z737,(R (R (R Z4953 u32 32) u91 91) u96 96),Z737,Z737⟩,⟨(R u106 Z1755 106),(R Z6728 u111 111),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2725 53),Z7578,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4018 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5256,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2029 u111 111),(R Z6914 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2926 57),(R (R Z7805 u104 104) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4434 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),(R (R Z5590 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2270 106),Z7128,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z4812 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u77 77),(R Z6100 u64 64),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2576,(R Z7428 u104 104),Z2576,Z2576⟩,Z3471⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4999,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1827 4),Z6749,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R Z7657 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4122,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1102,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1102,Z1102⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3003 57),(R (R Z7837 u104 104) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4482,(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨(R u57 Z1250 57),(R (R Z5626 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2316,(R Z7169 u64 64),Z2316,Z2316⟩,(R u112 Z3302 112)⟩,⟨⟨(R u13 Z654 13),(R Z4845 u78 78),(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1566,Z6480,Z1566,Z1566⟩,⟨(R u115 Z2649 115),(R Z7458 u111 111),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3534⟩,⟨⟨Z897,Z5044,Z897,Z897⟩,⟨(R u53 Z1877 53),Z6784,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2783 117),Z7693,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),(R (R Z5060 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1900 117),Z6791,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2788 117),(R Z7704 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u13 (R u1 Z180 1) 13),(R (R Z4140 u32 32) u96 96),(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1113,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z7002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u115 Z3027 115) 121),(R Z7843 u111 111),(R u121 (R u115 Z3027 115) 121),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4502,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5639 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2347 u77 77) u111 111),Z7193,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3319⟩,⟨⟨(R u13 Z659 13),(R Z4851 u78 78),(R u13 Z659 13),(R u13 Z659 13)⟩,⟨Z1572,Z6520,Z1572,Z1572⟩,⟨(R u115 (R Z2663 u113 113) 115),Z7470,(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),Z5134,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1947,Z6844,Z1947,Z1947⟩,⟨(R u117 Z2846 117),(R Z7753 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4222,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z5513 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2193,(R Z7036 u64 64),Z2193,Z2193⟩,Z3095⟩,⟨⟨Z515,Z4642,Z515,Z515⟩,⟨(R (R u90 Z1340 90) u122 122),Z5717,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2412,Z7244,Z2412,Z2412⟩,Z3376⟩,⟨⟨(R u13 Z709 13),(R Z4902 u78 78),(R u13 Z709 13),(R u13 Z709 13)⟩,⟨(R Z1706 u113 113),(R Z6600 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2703,Z7508,Z2703,Z2703⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5236 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1984,(R Z6880 u64 64),Z1984,Z1984⟩,⟨(R Z2908 u104 104),(R Z7783 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z323,(R (R Z4372 u32 32) u96 96),Z323,Z323⟩,⟨Z1174,Z5555,Z1174,Z1174⟩,⟨(R Z2238 u111 111),Z7080,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3158⟩,⟨⟨(R u4 Z560 4),(R Z4749 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1435 90),Z5816,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 Z2499 112),Z7283,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3424⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4979 u32 32) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R Z1789 u51 51),Z6735,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u53 Z2735 53),(R Z7604 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4072 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,Z5283,Z1076,Z1076⟩,⟨Z2046,(R Z6940 u104 104),Z2046,Z2046⟩,⟨(R u121 Z2938 121),(R Z7811 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4455 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1218,(R (R Z5599 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7136 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3244⟩,⟨⟨(R u13 Z602 13),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u13 Z602 13),(R u13 Z602 13)⟩,⟨Z1509,(R Z6224 u111 111),Z1509,Z1509⟩,⟨Z2598,(R Z7438 u104 104),Z2598,Z2598⟩,Z3493⟩,⟨⟨(R u65 Z851 65),Z5008,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),Z6757,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R Z7672 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u51 51),Z5106,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u117 Z1909 117),(R Z6803 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z7727 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4158,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R Z5445 u91 91),Z1119,Z1119⟩,⟨(R u106 Z2167 106),(R Z7008 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u115 Z3039 115) 121),(R Z7851 u64 64),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4543,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 Z1316 90),(R (R Z5648 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2358,(R Z7199 u111 111),Z2358,Z2358⟩,Z3331⟩,⟨⟨Z663,(R Z4858 u78 78),Z663,Z663⟩,⟨Z1595,(R Z6545 u104 104),Z1595,Z1595⟩,⟨Z2680,(R (R Z7476 u104 104) u111 111),Z2680,Z2680⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z5169,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z6853 u111 111),Z1959,Z1959⟩,⟨Z2878,(R (R Z7758 u64 64) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z280 u78 78),(R Z4314 u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1151,(R (R Z5519 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2207,Z7049,Z2207,Z2207⟩,(R Z3099 u122 122)⟩,⟨⟨Z532,Z4686,Z532,Z532⟩,⟨Z1349,Z5724,Z1349,Z1349⟩,⟨Z2416,(R Z7254 u111 111),Z2416,Z2416⟩,Z3384⟩,⟨⟨(R u13 Z716 13),Z4913,(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R Z1734 u42 42),(R (R Z6708 u64 64) u111 111),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,Z7527,Z2707,Z2707⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3886,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5243 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,Z6891,Z2001,Z2001⟩,⟨(R u57 Z2914 57),(R Z7788 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z330,Z4406,Z330,Z330⟩,⟨Z1179,Z5564,Z1179,Z1179⟩,⟨(R (R Z2263 u42 42) u48 48),Z7108,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z4764 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,Z5837,Z1469,Z1469⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z7290 u111 111),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3441⟩,⟨⟨(R Z780 u48 48),(R (R Z4985 u32 32) u96 96),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u115 Z1803 115),Z6739,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u117 Z2740 117),(R Z7629 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4090,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1090,Z5290,Z1090,Z1090⟩,⟨(R Z2055 u48 48),(R Z6970 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z7822 u64 64) u104 104),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4464 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1230 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2285 112),(R (R Z7160 u104 104) u111 111),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u13 Z609 13),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u90 Z1533 90),Z6336,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7444,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3501⟩,⟨⟨Z871,Z5025,Z871,Z871⟩,⟨(R u68 Z1853 68),(R Z6761 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z7678,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u115 Z950 115),(R (R Z5116 u32 32) u96 96),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u117 Z1917 117),Z6821,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2822 53),Z7736,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,Z4175,Z228,Z228⟩,⟨Z1123,(R Z5477 u91 91),Z1123,Z1123⟩,⟨(R u106 Z2177 106),(R (R Z7024 u104 104) u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u90 Z469 90),Z4606,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1322 90),(R (R Z5652 u32 32) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2376 112),(R Z7212 u111 111),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3352⟩,⟨⟨Z668,(R Z4874 u78 78),Z668,Z668⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6557 u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u115 Z2693 115),(R Z7483 u111 111),(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5213 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u104 104),(R Z6870 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2890,(R Z7763 u111 111),Z2890,Z2890⟩⟩,⟨⟨Z306,(R Z4334 u91 91),Z306,Z306⟩,⟨Z1160,Z5531,Z1160,Z1160⟩,⟨Z2219,Z7070,Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z544 u91 91),Z4719,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1364,Z5731,Z1364,Z1364⟩,⟨Z2420,(R Z7264 u64 64),Z2420,Z2420⟩,Z3390⟩,⟨⟨(R u13 Z720 13),Z4928,(R u13 Z720 13),(R u13 Z720 13)⟩,⟨(R u106 Z1746 106),Z6721,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2721 53),(R Z7553 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z5250,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6902,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2920 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4424 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1195,Z5585,Z1195,Z1195⟩,⟨(R Z2267 u48 48),Z7123,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u68 Z581 68),(R (R Z4804 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z5989,Z1484,Z1484⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7419,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3456⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4990 u32 32) u96 96),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1818,Z6744,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z7649 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4116,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨(R u57 Z2097 57),(R Z6979 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2999,(R (R Z7834 u104 104) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4468 u32 32) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1234 u96 96),(R (R Z5622 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u13 Z2304 13),(R Z7166 u64 64),(R u13 Z2304 13),(R u13 Z2304 13)⟩,(R u112 Z3296 112)⟩,⟨⟨(R u13 Z622 13),(R Z4838 u78 78),(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1553,Z6409,Z1553,Z1553⟩,⟨(R u115 Z2645 115),(R Z7450 u111 111),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3527⟩,⟨⟨(R u90 Z892 90),Z5032,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u68 Z1864 68),Z6781,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2780 117),(R Z7684 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z5123 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z6828 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2836 117),Z7744,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z250,(R (R Z4201 u32 32) u96 96),Z250,Z250⟩,⟨Z1127,(R Z5508 u91 91),Z1127,Z1127⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7031 u111 111),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3083⟩,⟨⟨Z500,Z4626,Z500,Z500⟩,⟨(R (R u90 Z1336 90) u122 122),Z5677,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7234,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3359⟩,⟨⟨Z705,(R Z4881 u78 78),Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z6568 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2698 115),(R (R Z7487 u64 64) u111 111),(R u115 Z2698 115),(R u115 Z2698 115)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z5224,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1975,(R Z6875 u111 111),Z1975,Z1975⟩,⟨Z2900,(R (R Z7767 u64 64) u111 111),Z2900,Z2900⟩⟩,⟨⟨Z316,(R Z4355 u91 91),Z316,Z316⟩,⟨Z1166,Z5540,Z1166,Z1166⟩,⟨Z2230,(R Z7076 u104 104),Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z551 4),(R Z4739 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1404,Z5793,Z1404,Z1404⟩,⟨(R Z2426 u48 48),(R Z7275 u111 111),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3417⟩,⟨⟨Z739,(R Z4957 u91 91),Z739,Z739⟩,⟨Z1761,(R Z6730 u64 64),Z1761,Z1761⟩,⟨(R u53 Z2726 53),Z7584,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4035 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z5265,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z6916 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2927 57),(R Z7806 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4436 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1209,(R (R Z5594 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u106 Z2271 106),(R Z7131 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u77 77),Z6129,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2581,Z7430,Z2581,Z2581⟩,Z3472⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z6751,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7659 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4130 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1104,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1104,Z1104⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6992,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),(R Z7838 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z4490,(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨(R u57 Z1253 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2342 u111 111),(R (R Z7171 u64 64) u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u13 Z655 13),(R Z4846 u78 78),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨Z1567,(R Z6481 u111 111),Z1567,Z1567⟩,⟨(R u115 Z2658 115),Z7461,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3536⟩,⟨⟨(R u90 Z899 90),Z5045,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u53 Z1879 53),(R Z6787 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R Z7694 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25930 ok25930)
