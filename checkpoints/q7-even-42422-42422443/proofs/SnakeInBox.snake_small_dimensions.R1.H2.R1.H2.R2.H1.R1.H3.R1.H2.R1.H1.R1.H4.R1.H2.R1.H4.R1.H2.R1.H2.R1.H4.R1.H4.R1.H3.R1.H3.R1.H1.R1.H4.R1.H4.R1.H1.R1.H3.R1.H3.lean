import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s15448 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 1022405086409916438) (lf 548871) (lf 548871)) (lf 105015240155279) (lf 57731273252903) (lf 837764097616855084)) (node (node (lf 81000834017446539126980612) (lf 7010609501709550452748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 11511308765289616048152) (lf 8523735087) (lf 837765192095219742)) (node (node (lf 10805780629) (lf 10067083286) (lf 10805780629) (lf 10805780629)) (lf 103366442483872) (lf 1121531563521802424) (lf 918828888426643500)) (node (node (lf 3825541159) (lf 12751437886) (lf 3825541159) (lf 3825541159)) (lf 12396644407632368042000) (lf 3260743) (lf 1026922978078392378))) (node (node (node (lf 7158066364012550996100) (lf 15235022880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879686313) (lf 136904835916005) (lf 95666572345390)) (node (node (lf 5435957263) (lf 82472901722126) (lf 5435957263) (lf 5435957263)) (lf 1414164371881812010) (lf 1085498367919587504) (lf 1026922976333217822)) (node (node (lf 4093812749) (lf 118757993938976) (lf 4093812749) (lf 4093812749)) (lf 12027736542807803314182) (lf 3514795) (lf 837765194645454894)) (node (lf 1400875) (lf 14497120404) (lf 3424613) (lf 131948912312406))) (node (node (node (lf 1368199) (lf 15235252284) (lf 1368199) (lf 1368199)) (lf 12550824099) (lf 909355) (lf 112159246516300)) (node (node (lf 1543675923) (lf 108861181181966) (lf 1543675923) (lf 1543675923)) (lf 4094074925) (lf 135256306630834) (lf 125351037239326)) (node (node (lf 6509830161) (lf 118758396592166) (lf 6509830161) (lf 6509830161)) (lf 15638012103) (lf 3211543) (lf 8855473078959908634670)) (node (lf 33538124849165) (lf 6510321741) (lf 3391869) (lf 136347898544224))) (node (node (node (lf 1384593) (lf 5903624713299868942348) (lf 1384593) (lf 1384593)) (lf 9002857885867424759956) (lf 893005) (lf 1035953267681312868)) (node (node (lf 84023517438318590189256710) (lf 828743701471100948) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819325103) (lf 8121147479) (lf 6862972516317008347180)) (node (node (lf 6641602578041397330052) (lf 12348784696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 129756332400836) (lf 3309873) (lf 9150666023434607001652)) (node (lf 130304812884133) (lf 1859747) (lf 98965106622494) (lf 1022425976460066828)))) (node (node (node (node (lf 77978150488493595035746308) (lf 124804636835862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8781442908838841073806) (lf 128108608413863) (lf 94567060717612)) (node (node (lf 918813498284261508) (lf 104463000387596) (lf 918813498284261508) (lf 918813498284261508)) (lf 16711622837) (lf 1958119) (lf 1035923578652311582)) (node (node (lf 14563942553) (lf 6789194540624220913696) (lf 14563942553) (lf 14563942553)) (lf 1613893) (lf 208914994790492) (lf 8855473077860397006892)) (node (node (lf 3825606697) (lf 936857580318883910) (lf 3825606697) (lf 3825606697)) (lf 16174948557) (lf 3342673) (lf 9150666026733141884986))) (node (node (node (lf 565253) (lf 124805576359972) (lf 565253) (lf 565253)) (lf 16174686377) (lf 136904835899593) (lf 1026919680013271092)) (node (node (lf 3288604689) (lf 87970459942926) (lf 3288604689) (lf 3288604689)) (lf 12685107371) (lf 1085497268139327664) (lf 102263037575198)) (node (node (lf 1279072875734892564) (lf 792723700545093668) (lf 1279072875734892564) (lf 1279072875734892564)) (lf 4899528773) (lf 3227913) (lf 9150422825756193669166)) (node (lf 11745468587) (lf 48934106488855) (lf 3457387) (lf 1117019159478976598))) (node (node (node (lf 598033) (lf 1022435876628267088) (lf 598033) (lf 598033)) (lf 33538930286613) (lf 1941675) (lf 125353386082390)) (node (node (lf 1237139) (lf 127552879132686) (lf 1237139) (lf 1237139)) (lf 12685107373) (lf 958565) (lf 8456503326)) (node (node (lf 11208532131) (lf 7010609521500759752752) (lf 11208532131) (lf 11208532131)) (lf 14564335817) (lf 3375389) (lf 8486340042399976734772)) (node (lf 97318390292645) (lf 53332555800657) (lf 3506557) (lf 9150666050922397696102))) (node (node (node (lf 1646761) (lf 81373255860236) (lf 1646761) (lf 1646761)) (lf 12416508055) (lf 16175177933) (lf 126452763705446)) (node (node (lf 2214797335) (lf 9932865556) (lf 2214797335) (lf 2214797335)) (lf 12819308721) (lf 16712130791) (lf 9150368781461153497132)) (node (node (lf 8412526040113757855876) (lf 104466221613116) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 129756131000460) (lf 3277113) (lf 102261024538682)) (node (lf 8707655931444491223180) (lf 107598678076773038304280612) (lf 112159246352414) (lf 1044959917515800588)))) (node (node (node (node (lf 1597573) (lf 1022418281220735008) (lf 1597573) (lf 1597573)) (lf 62125695688749) (lf 8781695141208057757862) (lf 837765192095219719)) (node (node (lf 25840603750411) (lf 9395994636) (lf 25840603750411) (lf 25840603750411)) (lf 16711622825) (lf 62129454063665) (lf 918833285130780702)) (node (node (lf 1532043) (lf 846764697050382368) (lf 1532043) (lf 1532043)) (lf 15369543875) (lf 1711431637323710524) (lf 7527082325669036064814)) (node (node (lf 11879653543) (lf 127556637229126) (lf 11879653543) (lf 11879653543)) (lf 132505178579089) (lf 3277145) (lf 1035940071327055948))) (node (node (node (lf 1613957) (lf 1022418282294476848) (lf 1613957) (lf 1613957)) (lf 3959857203) (lf 9150666052579048063176) (lf 98964973010996)) (node (node (lf 10805715087) (lf 101164599672846) (lf 10805715087) (lf 10805715087)) (lf 1548349) (lf 974947) (lf 1080976068271767582)) (node (node (lf 34636831121423) (lf 846766896073637924) (lf 34636831121423) (lf 34636831121423)) (lf 5436416069) (lf 3195149) (lf 8412634127599762243630)) (node (lf 11745452195) (lf 53332287348809) (lf 3482023) (lf 1035953265466703968))) (node (node (node (lf 1253511) (lf 124809066020952) (lf 1253511) (lf 1253511)) (lf 93091568025196665124454420) (lf 130857723248810) (lf 125353386082400)) (node (node (lf 10182836929063844724740) (lf 6936696429023057936404) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1564735) (lf 2040053) (lf 125352782102558)) (node (node (lf 29140078338083) (lf 114361021104176) (lf 29140078338083) (lf 29140078338083)) (lf 51132458688581) (lf 3178785) (lf 1080962874132316212)) (node (lf 95119232770189) (lf 1585320401323098192) (lf 3408255) (lf 1022395190134030348))) (node (node (node (lf 5033271307) (lf 720652912367501324) (lf 5033271307) (lf 5033271307)) (lf 855785096216887446) (lf 15906480301) (lf 783720896249823262)) (node (node (lf 3825410069) (lf 828744800982728726) (lf 3825410069) (lf 3825410069)) (lf 12685090977) (lf 66527500640313) (lf 810742499382820908)) (node (node (lf 10847144904496058220550) (lf 972880879779774524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1958087) (lf 3473723) (lf 1026922976333529146)) (node (lf 1433647) (lf 134705812644005) (lf 126452897726494) (lf 15234875406)))) (node (node (node (node (lf 1335435) (lf 1022431475360464928) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 66528037642343) (lf 1026916381478387758)) (node (node (lf 1187857) (lf 666610816350584846) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 132507191877809) (lf 1080962874132037662)) (node (node (lf 6241394709) (lf 107762877497376) (lf 6241394709) (lf 6241394709)) (lf 8412634141899923931268) (lf 210015244632126) (lf 8855247898978539700270)) (node (node (lf 12416524453) (lf 1044953867785830488) (lf 12416524453) (lf 12416524453)) (lf 14564237461) (lf 3440993) (lf 112158642536524))) (node (node (node (lf 319495) (lf 124806918537272) (lf 319495) (lf 319495)) (lf 12148170899) (lf 9150666052579047833768) (lf 1035930175722176519)) (node (node (lf 14026940557) (lf 103363622961166) (lf 14026940557) (lf 14026940557)) (lf 4094124077) (lf 2007219) (lf 126450683002910)) (node (node (lf 6509830175) (lf 96768163708966) (lf 6509830175) (lf 6509830175)) (lf 7047159881) (lf 3293455) (lf 1080959575597514798)) (node (lf 1417261) (lf 12691900407449987383320) (lf 3449251) (lf 1080990361923141728))) (node (node (node (lf 1253509) (lf 5460875833932270125068) (lf 1253509) (lf 1253509)) (lf 101716973625493) (lf 7584194637) (lf 136348368306272)) (node (node (lf 1237015) (lf 738671708923527188) (lf 1237015) (lf 1237015)) (lf 69823216607263) (lf 2007221) (lf 1117024657037197342)) (node (node (lf 99517413499043) (lf 846777891189915704) (lf 99517413499043) (lf 99517413499043)) (lf 51132458639373) (lf 3457325) (lf 8855464075059188760628)) (node (lf 103915728511117) (lf 827491) (lf 3539327) (lf 1022407284762116108))) (node (node (node (lf 1171595) (lf 90169349013516) (lf 1171595) (lf 1171595)) (lf 1107989974287171734) (lf 8523751535) (lf 94564442800158)) (node (node (lf 10268893333) (lf 103364159832086) (lf 10268893333) (lf 10268893333)) (lf 104466222612656) (lf 136905775456473) (lf 8855274919476792344620)) (node (node (lf 8486285992611741450374) (lf 891817185998585918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1712209) (lf 3195205) (lf 102263037886522)) (node (lf 97318524510351) (lf 9003074085041039229092) (lf 8926511134) (lf 1022431474555158548))))) (node (node (node (node (node (lf 155659) (lf 1022418280549646358) (lf 155659) (lf 155659)) (lf 131403519221903) (lf 131407277777095) (lf 94567060471852)) (node (node (lf 112711552835723) (lf 846753701934104588) (lf 112711552835723) (lf 112711552835723)) (lf 1405189058262794264) (lf 16175194343) (lf 95663283355678)) (node (node (lf 12416393365) (lf 127553416003606) (lf 12416393365) (lf 12416393365)) (lf 4765294659) (lf 9187586568371679461560) (lf 1116987273641639980)) (node (node (lf 3288670245) (lf 114362363281476) (lf 3288670245) (lf 3288670245)) (lf 12396716465226405969936) (lf 3293511) (lf 8855473085556978401338))) (node (node (node (lf 106501) (lf 1022413883442593828) (lf 106501) (lf 106501)) (lf 11879686289) (lf 136905372803303) (lf 837768495663366196)) (node (node (lf 2214731789) (lf 6493974567954688507918) (lf 2214731789) (lf 2214731789)) (lf 1414163272303001642) (lf 8892402629997261095088) (lf 1035930175722176542)) (node (node (lf 6241296397) (lf 10738171936) (lf 6241296397) (lf 6241296397)) (lf 98531217821732469624815622) (lf 3383707) (lf 8412553062806469427246)) (node (lf 3154485291) (lf 16376332436) (lf 3457381) (lf 136347495694422))) (node (node (node (lf 1630343) (lf 124807723843652) (lf 1630343) (lf 1630343)) (lf 12550824083) (lf 13355938164704931299370) (lf 1080976069815566412)) (node (node (lf 10134659219) (lf 936826793993306126) (lf 10134659219) (lf 10134659219)) (lf 499765) (lf 2007157) (lf 126450683084830)) (node (node (lf 10625756950164884619280) (lf 11140825126) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14027399365) (lf 3277079) (lf 9150666020136072118318)) (node (lf 90673421238059478307651620) (lf 6510321741) (lf 3416479) (lf 8855473108646722584676))) (node (node (node (lf 1646737) (lf 6051198665889813790732) (lf 1646737) (lf 1646737)) (lf 9002839869819446395028) (lf 892973) (lf 1080989263955099748)) (node (node (lf 10256777027746147745798) (lf 846758099980615700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12819341497) (lf 8523800679) (lf 7527055302971760164908)) (node (node (lf 8412490009117514285188) (lf 127555697705016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114362968211596) (lf 3375413) (lf 1080962875072053300)) (node (lf 130304812884109) (lf 1876069) (lf 102258473943045) (lf 1022431474018287628)))) (node (node (node (node (lf 1138821) (lf 1022407286104293408) (lf 1138821) (lf 1138821)) (lf 8781505959783715651726) (lf 135805189808295) (lf 810743599364210734)) (node (node (lf 918828891447050372) (lf 107761535320076) (lf 918828891447050372) (lf 918828891447050372)) (lf 1515689) (lf 16040911023) (lf 1080959575597105182)) (node (node (lf 14564139161) (lf 96767761055776) (lf 14564139161) (lf 14564139161)) (lf 11953832472922519257092) (lf 208914994790460) (lf 9150666019036560490540)) (node (node (lf 7046832169) (lf 114362497499206) (lf 7046832169) (lf 7046832169)) (lf 16174948553) (lf 3424599) (lf 1080966173606936634))) (node (node (node (lf 1155205) (lf 15235055652) (lf 1155205) (lf 1155205)) (lf 16174686353) (lf 136904835899561) (lf 1026919677798285319)) (node (node (lf 5436088337) (lf 90169483231246) (lf 5436088337) (lf 5436088337)) (lf 12819325107) (lf 974965) (lf 112155958018078)) (node (node (lf 1279072875734892556) (lf 96768029491236) (lf 1279072875734892556) (lf 1279072875734892556)) (lf 5436416071) (lf 3260681) (lf 837765196658720814)) (node (lf 11611234467) (lf 12618104419557713788950) (lf 3285391) (lf 1117024657037197398))) (node (node (node (lf 79791760605869320014184452) (lf 124808529150032) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 31339638464533) (lf 1958115) (lf 126452897726550)) (node (node (lf 12013723795) (lf 5903633724897170210836) (lf 12013723795) (lf 12013723795)) (lf 103916399665325) (lf 958517) (lf 1035953265466703902)) (node (node (lf 12013838499) (lf 846773493143404592) (lf 12013838499) (lf 12013838499)) (lf 15638077641) (lf 3490077) (lf 8855274923874838855732)) (node (lf 103915728511147) (lf 53332555800609) (lf 3539325) (lf 1080990362862747750))) (node (node (node (lf 7379454317793767374980) (lf 5903633720499123699724) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12819259559) (lf 16175177901) (lf 126452897923174)) (node (node (lf 3825410071) (lf 720658409925640214) (lf 3825410071) (lf 3825410071)) (lf 12819308705) (lf 2040055) (lf 6862999537914772619308)) (node (node (lf 1368103) (lf 107764756545596) (lf 1368103) (lf 1368103)) (lf 1712327) (lf 3309881) (lf 1035930175722405946)) (node (lf 8707709976289488486540) (lf 107598678076771388835266596) (lf 9060401182) (lf 15234859020)))) (node (node (node (node (lf 1138823) (lf 1022420480244023328) (lf 1138823) (lf 1138823)) (lf 11215841098488869093392) (lf 1908841) (lf 837765197262700590)) (node (node (lf 9961376916589078724614) (lf 127552744914956) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 12416622761) (lf 13577312605488510992464) (lf 98961818288158)) (node (node (lf 12483444874) (lf 103364830920736) (lf 12483444874) (lf 12483444874)) (lf 13758963909) (lf 210015244697710) (lf 810743596210094126)) (node (node (lf 12416524455) (lf 118761215164496) (lf 12416524455) (lf 12416524455)) (lf 1080978823225868432) (lf 3318163) (lf 112158642454604))) (node (node (node (lf 1105927) (lf 1022431476434206768) (lf 1105927) (lf 1105927)) (lf 1482931) (lf 9150666052579048063144) (lf 1026922978548154426)) (node (node (lf 11879456911) (lf 7674692289463813898254) (lf 11879456911) (lf 11879456911)) (lf 33539064504365) (lf 974899) (lf 112158642372638)) (node (node (lf 34636696838159) (lf 103365099356196) (lf 34636696838159) (lf 34636696838159)) (lf 5973286981) (lf 3162383) (lf 9150503890549486485550)) (node (lf 12550791339) (lf 66526963769431) (lf 3252619) (lf 1080989262411497568))) (node (node (node (lf 1384583) (lf 127558583386204) (lf 1384583) (lf 1384583)) (lf 103915996995733) (lf 1941613) (lf 126452763508832)) (node (node (lf 12147925139) (lf 720657310414012436) (lf 12147925139) (lf 12147925139)) (lf 34638576082975) (lf 16712114357) (lf 1080990361923141662)) (node (node (lf 29140078370853) (lf 118759067680816) (lf 29140078370853) (lf 29140078370853)) (lf 51132727140421) (lf 3195173) (lf 1080962874132398132)) (node (lf 103915460059277) (lf 1585320401323098144) (lf 3441023) (lf 1022398488668962828))) (node (node (node (lf 9597722763) (lf 87970325725196) (lf 9597722763) (lf 9597722763)) (lf 1107989974287270054) (lf 1080994217999302828) (lf 810742494416699422)) (node (node (lf 3825475609) (lf 101165136543766) (lf 3825475609) (lf 3825475609)) (lf 12685025441) (lf 13872496543863466164312) (lf 7527109346167288709164)) (node (node (lf 11745435815) (lf 118759872987196) (lf 11745435815) (lf 11745435815)) (lf 1630351) (lf 3522875) (lf 1035930175722487866)) (node (lf 26941189316623) (lf 128108474179749) (lf 131948911771653) (lf 1022405086275698708)))) (node (node (node (node (lf 1597579) (lf 1022435873407041568) (lf 1597579) (lf 1597579)) (lf 11879702697) (lf 66528037642341) (lf 1026916381612605486)) (node (node (lf 1140973581) (lf 81373390077966) (lf 1140973581) (lf 1140973581)) (lf 1531963) (lf 132507057660081) (lf 98964502642718)) (node (node (lf 4093911053) (lf 891800693324169248) (lf 4093911053) (lf 4093911053)) (lf 56630687899719) (lf 1720444884563640382) (lf 9150395804158429397038)) (node (node (lf 15637749925) (lf 14496268376) (lf 15637749925) (lf 15637749925)) (lf 16443449493) (lf 3490145) (lf 8855473095452583051340))) (node (node (node (lf 581639) (lf 15235219512) (lf 581639) (lf 581639)) (lf 1532083) (lf 9150666052578913616040) (lf 1035930177937129530)) (node (node (lf 11879587985) (lf 855762000700489742) (lf 11879587985) (lf 11879587985)) (lf 4094124077) (lf 2023651) (lf 131948912230430)) (node (node (lf 53328528793625) (lf 101166210285606) (lf 53328528793625) (lf 53328528793625)) (lf 13490512069) (lf 3195157) (lf 1116988373153349678)) (node (lf 33538393350181) (lf 16711885001) (lf 3187075) (lf 1117019159478976608))) (node (node (node (lf 1384581) (lf 5903597691702104670220) (lf 1384581) (lf 1384581)) (lf 103915996881045) (lf 7584194605) (lf 136348502524000)) (node (node (lf 47830836387863) (lf 6936768486617095995412) (lf 47830836387863) (lf 47830836387863)) (lf 1564859) (lf 2023543) (lf 131949851967518)) (node (node (lf 125906229436579) (lf 8560136028093227171896) (lf 125906229436579) (lf 125906229436579)) (lf 130306155323589) (lf 3522861) (lf 9150611980239078457396)) (node (lf 130304812916909) (lf 1876195) (lf 9060728837) (lf 1022418279878557708))) (node (node (node (lf 11476787339) (lf 6936768482219049484300) (lf 11476787339) (lf 11476787339)) (lf 1107989973884518550) (lf 7584210991) (lf 1035922479140667422)) (node (node (lf 10805780631) (lf 855766398747000854) (lf 10805780631) (lf 10805780631)) (lf 104466222612640) (lf 136905641238745) (lf 9150422824656682041388)) (node (node (lf 1384489) (lf 114361960628286) (lf 1384489) (lf 1384489)) (lf 53331750395977) (lf 3342661) (lf 8486529196882861523002)) (node (lf 105015240155303) (lf 9003056068993060733092) (lf 9060728862) (lf 124804502618132))))) (node (node (node (node (node (lf 548875) (lf 1022425977131155478) (lf 548875) (lf 548875)) (lf 96218744414351) (lf 131407277777063) (lf 1026915281966759980)) (node (node (lf 112711552868493) (lf 103363488743436) (lf 112711552868493) (lf 112711552868493)) (lf 11511308765289616048152) (lf 1974511) (lf 95663954444318)) (node (node (lf 14563877013) (lf 6493992592248802672672) (lf 14563877013) (lf 14563877013)) (lf 13356277955) (lf 1121531562716496056) (lf 1080958476085887020)) (node (node (lf 3825541157) (lf 13154091076) (lf 3825541157) (lf 3825541157)) (lf 101553901350691461164236816) (lf 3342663) (lf 9150620990736868098106))) (node (node (node (lf 172037) (lf 1022418281489170468) (lf 172037) (lf 172037)) (lf 16174686381) (lf 132506789404841) (lf 98964972765236)) (node (node (lf 3288473613) (lf 7674566188674247294990) (lf 3288473613) (lf 3288473613)) (lf 12819341499) (lf 1085498367919390896) (lf 1080966172666970142)) (node (node (lf 6241624085) (lf 127554087092256) (lf 6241624085) (lf 6241624085)) (lf 1035937878814244998) (lf 3178761) (lf 8486340039101441851438)) (node (lf 3959791659) (lf 134154915709076) (lf 3178857) (lf 1117018059967332438))) (node (node (node (lf 204817) (lf 1022431477910601798) (lf 204817) (lf 204817)) (lf 1482805) (lf 1958125) (lf 112159112544332)) (node (node (lf 1220755) (lf 118756785979406) (lf 1220755) (lf 1220755)) (lf 499757) (lf 991349) (lf 131948912312350)) (node (node (lf 10805772432) (lf 828759094633889840) (lf 10805772432) (lf 10805772432)) (lf 14564270277) (lf 3293463) (lf 1080959576537169966)) (node (lf 90673421238059478307651596) (lf 794717) (lf 3441021) (lf 9150666049822886068324))) (node (node (node (lf 1384601) (lf 6936642381429482881036) (lf 1384601) (lf 1384601)) (lf 9002857884217955877012) (lf 7315497005) (lf 1117018059967332359)) (node (node (lf 83573018345606) (lf 103364025614356) (lf 83573018345606) (lf 83573018345606)) (lf 12819341489) (lf 8523800663) (lf 783720899605282860)) (node (node (lf 8412526037914533249156) (lf 7674701321951836094524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1062963875027648652) (lf 3424565) (lf 918836584336949306)) (node (lf 6936768500368374268044) (lf 57731139018789) (lf 102263507337246) (lf 1022435872064864268)))) (node (node (node (node (lf 1204357) (lf 1022408385615937568) (lf 1204357) (lf 1204357)) (lf 8781505959233624260750) (lf 9076870068535266394310) (lf 837765192095219717)) (node (node (lf 918828891648401540) (lf 114358605185036) (lf 918828891648401540) (lf 918828891648401540)) (lf 1515673) (lf 1958063) (lf 95665967710238)) (node (node (lf 7969822190145161576596) (lf 101165807632416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13758931139) (lf 208914994659388) (lf 1080958477025542188)) (node (node (lf 7046897705) (lf 118760544075846) (lf 7046897705) (lf 7046897705)) (lf 16174948497) (lf 3178841) (lf 1116994970625966138))) (node (node (node (lf 1220741) (lf 1022425978204897318) (lf 1220741) (lf 1220741)) (lf 8855234388183685070992) (lf 136905372803273) (lf 1080962875676033076)) (node (node (lf 5436219409) (lf 91268994875406) (lf 5436219409) (lf 5436219409)) (lf 12819325099) (lf 958547) (lf 112156629106718)) (node (node (lf 18144022421519) (lf 828752497564123172) (lf 18144022421519) (lf 18144022421519)) (lf 5973286983) (lf 3293449) (lf 918829987267182638)) (node (lf 12550774955) (lf 12618104419557713690646) (lf 3408241) (lf 131949851967574))) (node (node (node (lf 1106053) (lf 1044959922079203408) (lf 1106053) (lf 1106053)) (lf 33538661720085) (lf 1958059) (lf 9060728918)) (node (node (lf 1466515) (lf 6936651393026784149524) (lf 1466515) (lf 1466515)) (lf 12685058221) (lf 7852564533) (lf 1080989262411497502)) (node (node (lf 8338730055520019054755) (lf 103365904662576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15638143177) (lf 3522845) (lf 837768495193604148)) (node (lf 97318390292621) (lf 53332555735073) (lf 3359103) (lf 1117019159881777254))) (node (node (node (lf 1006739467) (lf 6493974566855176880140) (lf 1006739467) (lf 1006739467)) (lf 12013854871) (lf 15906676941) (lf 131950456062064)) (node (node (lf 5972893719) (lf 87970996813846) (lf 5972893719) (lf 5972893719)) (lf 12819243169) (lf 2023655) (lf 810742497369554988)) (node (node (lf 56628003282983) (lf 108864268189756) (lf 56628003282983) (lf 56628003282983)) (lf 1958097) (lf 3359035) (lf 1080966172667199546)) (node (lf 8707709974640019669132) (lf 130307766132933) (lf 9060483102) (lf 1022405085873045518)))) (node (node (node (node (lf 1204359) (lf 1022424878290599968) (lf 1204359) (lf 1204359)) (lf 11216124826914660876304) (lf 62129454243941) (lf 95666437881902)) (node (node (lf 9961448974183116652550) (lf 5903624714399380570126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 16711622837) (lf 13577312605488510992432) (lf 98962489376798)) (node (node (lf 2214764557) (lf 855771896305139744) (lf 2214764557) (lf 2214764557)) (lf 15369576645) (lf 1720444884563640382) (lf 810743596881182766)) (node (node (lf 15637749927) (lf 13959397456) (lf 15637749927) (lf 15637749927)) (lf 5839151171) (lf 3375457) (lf 1080976068271931468))) (node (node (node (lf 122887) (lf 124806381666352) (lf 122887) (lf 122887)) (lf 12550840499) (lf 8855486620552901755048) (lf 1035930175722176517)) (node (node (lf 10805715085) (lf 846754801445732366) (lf 10805715085) (lf 10805715085)) (lf 4094124085) (lf 2023669) (lf 6443155486)) (node (node (lf 1288063580436160534) (lf 104464611000356) (lf 1288063580436160534) (lf 1288063580436160534)) (lf 5973352521) (lf 3244303) (lf 1080959575597432878)) (node (lf 12550758563) (lf 12691792317210438467608) (lf 3408249) (lf 1117018059967332448))) (node (node (node (lf 1646727) (lf 1859676) (lf 1646727) (lf 1646727)) (lf 99517816152213) (lf 7584194661) (lf 126452897726560)) (node (node (lf 12147957909) (lf 87970862596116) (lf 12147957909) (lf 12147957909)) (lf 69823216705583) (lf 2007269) (lf 1117019159478976542)) (node (node (lf 55528894341157) (lf 11811913776) (lf 55528894341157) (lf 55528894341157)) (lf 44535388872717) (lf 3162407) (lf 1116991671688233012)) (node (lf 97318390243469) (lf 1585320401323032608) (lf 3473791) (lf 1022399588180606988))) (node (node (node (lf 1155211) (lf 6936714439023520940044) (lf 1155211) (lf 1155211)) (lf 1107989974287270038) (lf 1957999) (lf 837764092583575582)) (node (node (lf 5972959257) (lf 7674692293861860409366) (lf 5972959257) (lf 5972959257)) (lf 12416589985) (lf 13872496543863466164280) (lf 837764095133827116)) (node (node (lf 11745419427) (lf 12617220156) (lf 11745419427) (lf 11745419427)) (lf 1958031) (lf 3350935) (lf 1080966172667281466)) (node (lf 91277957943850287122169894) (lf 130307497435301) (lf 131948911771655) (lf 1022420479438716948)))) (node (node (node (node (lf 1335443) (lf 124805307924512) (lf 1335443) (lf 1335443)) (lf 11879702673) (lf 108807751456828358694338600) (lf 1080959577141149742)) (node (node (lf 2214731791) (lf 6936651389728249266190) (lf 2214731791) (lf 2214731791)) (lf 11584834534455804051498) (lf 132506789224625) (lf 102260353220638)) (node (node (lf 6241394701) (lf 108862389141536) (lf 6241394701) (lf 6241394701)) (lf 56630687883331) (lf 3162371) (lf 7527109347266800336942)) (node (node (lf 15637815465) (lf 127557845188696) (lf 15637815465) (lf 15637815465)) (lf 16443285653) (lf 3514795) (lf 9150666036628746534988))) (node (node (node (lf 1171591) (lf 1022424880169648188) (lf 1171591) (lf 1171591)) (lf 1466531) (lf 909421) (lf 102263507894330)) (node (node (lf 14027071633) (lf 104463134605326) (lf 14027071633) (lf 14027071633)) (lf 499771) (lf 2023603) (lf 136347495612446)) (node (node (lf 53328528793617) (lf 103365233573926) (lf 53328528793617) (lf 53328528793617)) (lf 14027399367) (lf 3277077) (lf 95665968119854)) (node (lf 26941055082509) (lf 16711884953) (lf 3219847) (lf 1117024657037197408))) (node (node (node (lf 1646725) (lf 6493893502061884063756) (lf 1646725) (lf 1646725)) (lf 6936804533563976614036) (lf 893029) (lf 9060728928)) (node (node (lf 47830836371475) (lf 96766955749396) (lf 47830836371475) (lf 47830836371475)) (lf 12819325103) (lf 8523817079) (lf 136347898544158)) (node (node (lf 99517413531813) (lf 103366441533496) (lf 99517413531813) (lf 99517413531813)) (lf 114912724033677) (lf 3457327) (lf 8855473082258443518004)) (node (lf 130304007577741) (lf 1892579) (lf 94567060045854) (lf 1022420478901846028))) (node (node (node (lf 1400971) (lf 96766418878476) (lf 1400971) (lf 1400971)) (lf 1515577) (lf 8523735143) (lf 94566456066078)) (node (node (lf 12416393367) (lf 104463671476246) (lf 12416393367) (lf 12416393367)) (lf 104466222547104) (lf 136904835801273) (lf 837764097147093036)) (node (node (lf 2751782949) (lf 972881979291402302) (lf 2751782949) (lf 2751782949)) (lf 62128917192781) (lf 3162439) (lf 8855464078357723643962)) (node (lf 97318524477583) (lf 9003074083391570215076) (lf 783720902088310828) (lf 1044959918052671508))))) (node (node (node (node (node (lf 286739) (lf 1022431474689376278) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 135805324288199) (lf 94566926499884)) (node (node (lf 774698310208405636) (lf 855760901188861964) (lf 774698310208405636) (lf 774698310208405636)) (lf 1515701) (lf 16175194287) (lf 1026916379263352862)) (node (node (lf 12416458905) (lf 6789140497428692369440) (lf 12416458905) (lf 12416458905)) (lf 124258103099587) (lf 1121530463204868280) (lf 1116987273641721900)) (node (node (lf 7046766629) (lf 127556503011396) (lf 7046766629) (lf 7046766629)) (lf 14027432137) (lf 3244369) (lf 1035930177333149754))) (node (node (node (lf 303109) (lf 1022431475628900388) (lf 303109) (lf 303109)) (lf 132503030833297) (lf 136905372803301) (lf 98965106982964)) (node (node (lf 5435957261) (lf 720654011879129102) (lf 5435957261) (lf 5435957261)) (lf 12685107379) (lf 1085498367650955440) (lf 1116994970222805022)) (node (node (lf 6241624077) (lf 91270471270436) (lf 6241624077) (lf 6241624077)) (lf 1646665) (lf 3211529) (lf 8855274920576303972398)) (node (lf 3959808043) (lf 16376168596) (lf 3309929) (lf 1080990361923141718))) (node (node (node (lf 335889) (lf 124807858061382) (lf 335889) (lf 335889)) (lf 33538930286629) (lf 1941731) (lf 112159246762060)) (node (node (lf 12013707411) (lf 9530212366) (lf 12013707411) (lf 12013707411)) (lf 12685107381) (lf 8121131109) (lf 136347495694366)) (node (node (lf 2617548835) (lf 101166881374256) (lf 2617548835) (lf 2617548835)) (lf 15638012101) (lf 3326231) (lf 837768493180338228)) (node (lf 90673421238057828838834188) (lf 761933) (lf 3473789) (lf 1080989263351119972))) (node (node (node (lf 1646745) (lf 666609716838957068) (lf 1646745) (lf 1646745)) (lf 9002857885867424645268) (lf 16175177957) (lf 125353252077668)) (node (node (lf 1677910037) (lf 104463537258516) (lf 1677910037) (lf 1677910037)) (lf 12819341473) (lf 7986798679) (lf 8412499018511429255212)) (node (node (lf 8412526040113556504708) (lf 8560145037491505184828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 129756332400780) (lf 3211577) (lf 8486421110491804434490)) (node (lf 8707709976289488486564) (lf 107598678076773038304280644) (lf 102258473943047) (lf 124803965747212)))) (node (node (node (node (lf 1335429) (lf 1022413883174158368) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 9076870068535266394278) (lf 837765197128482862)) (node (node (lf 25840603766799) (lf 118756651761676) (lf 25840603766799) (lf 25840603766799)) (lf 2039993) (lf 1974385) (lf 837768490630152222)) (node (node (lf 1532051) (lf 7010609512704666730528) (lf 1532051) (lf 1532051)) (lf 125907840311491) (lf 208914457788476) (lf 6862999539014284247086)) (node (node (lf 11342766245) (lf 13288308806) (lf 11342766245) (lf 11342766245)) (lf 132505178579145) (lf 3227993) (lf 112156629188684))) (node (node (node (lf 1351813) (lf 124805710577702) (lf 1351813) (lf 1351813)) (lf 1466419) (lf 136905372803241) (lf 1116991671687872519)) (node (node (lf 9731956877) (lf 96766553096206) (lf 9731956877) (lf 9731956877)) (lf 855787295844221098) (lf 958515) (lf 1035940071326973982)) (node (node (lf 34636831121431) (lf 7010609514903689986084) (lf 34636831121431) (lf 34636831121431)) (lf 7047028807) (lf 3326217) (lf 918829987938271278)) (node (lf 11611234443) (lf 1777753) (lf 3457393) (lf 136347898544214))) (node (node (node (lf 1187975) (lf 15235416144) (lf 1187975) (lf 1187975)) (lf 93091568025198314593337380) (lf 1859755) (lf 125353251864672)) (node (node (lf 1220629) (lf 82473304375316) (lf 1220629) (lf 1220629)) (lf 103916332548268) (lf 16712114405) (lf 1117018059967332382)) (node (node (lf 1351717) (lf 104465416306736) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 3490079) (lf 918833285802065972)) (node (lf 103915460059301) (lf 53332287299617) (lf 3383707) (lf 1117024657439916144))) (node (node (node (lf 2885787659) (lf 6936696424625011425292) (lf 2885787659) (lf 2885787659)) (lf 16577257623) (lf 15906676909) (lf 136348502573176)) (node (node (lf 2214797333) (lf 96767089967126) (lf 2214797333) (lf 2214797333)) (lf 12685090993) (lf 2039929) (lf 8855247897879028072492)) (node (node (lf 56628003266595) (lf 114361826410556) (lf 56628003266595) (lf 56628003266595)) (lf 1712271) (lf 3391803) (lf 1116994970223034426)) (node (lf 8707709976289488437388) (lf 130307766132901) (lf 125353386082334) (lf 124804099964942)))) (node (node (node (node (lf 1597575) (lf 1022425977802244128) (lf 1597575) (lf 1597575)) (lf 11879702701) (lf 66527500755045) (lf 95666572099630)) (node (node (lf 783705509597364358) (lf 6936642382528994508814) (lf 783705509597364358) (lf 783705509597364358)) (lf 16711622825) (lf 13577312605488510795824) (lf 1026919677798285342)) (node (node (lf 4093911061) (lf 104464342564896) (lf 4093911061) (lf 4093911061)) (lf 15369609413) (lf 210015244697662) (lf 8412526041208705155118)) (node (node (lf 11879653541) (lf 127557308317776) (lf 11879653541) (lf 11879653541)) (lf 16443449541) (lf 3408225) (lf 1117004865827766348))) (node (node (node (lf 188423) (lf 1022431476971077688) (lf 188423) (lf 188423)) (lf 12148170915) (lf 9150634525732254580904) (lf 1035930177802911802)) (node (node (lf 11879456909) (lf 8560136005003482988558) (lf 11879456909) (lf 11879456909)) (lf 4094124085) (lf 2007267) (lf 125351037157406)) (node (node (lf 1318945) (lf 11006607396) (lf 1318945) (lf 1318945)) (lf 7047094345) (lf 3260687) (lf 1116988373153267758)) (node (lf 6862972516324592599178) (lf 12691900403601495359512) (lf 3424633) (lf 125352782102624))) (node (node (node (lf 1187973) (lf 15571116136) (lf 1187973) (lf 1187973)) (lf 103916265447573) (lf 925805) (lf 131950455947360)) (node (node (lf 810731505810817156) (lf 6936714443421567451156) (lf 810731505810817156) (lf 810731505810817156)) (lf 69823216705567) (lf 16443547829) (lf 126452293746718)) (node (node (lf 88253503491431971867082756) (lf 127555160834096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 51132727140365) (lf 3309863) (lf 8486529193584326639668)) (node (lf 130304007577765) (lf 12986944727638820388896) (lf 3506559) (lf 1022405085738827788))) (node (node (node (lf 11476770955) (lf 738667310877016076) (lf 11476770955) (lf 11476770955)) (lf 1107986675349635222) (lf 7584211047) (lf 94563771711518)) (node (node (lf 5973155865) (lf 846759199492243478) (lf 5973155865) (lf 5973155865)) (lf 855787295642878112) (lf 13872496543863466033208) (lf 8486340038001930223660)) (node (node (lf 15503581351) (lf 127555966140476) (lf 15503581351) (lf 15503581351)) (lf 130855843971214) (lf 3547567) (lf 1116994970223116346)) (node (lf 91277957880799342247591950) (lf 9003074085041039229124) (lf 131950455947294) (lf 1022424877485293588)))) (node (node (node (node (lf 1597587) (lf 1044959918857977888) (lf 1597587) (lf 1597587)) (lf 16174686383) (lf 132506789404901) (lf 95666438127662)) (node (node (lf 3288473615) (lf 675618015605342222) (lf 3288473615) (lf 3288473615)) (lf 1414164371881812018) (lf 1085498367919587536) (lf 102261024309278)) (node (node (lf 6241624097) (lf 114359947362336) (lf 6241624097) (lf 6241624097)) (lf 12027664485213765386246) (lf 3416479) (lf 837765193974366254)) (node (node (lf 15637881001) (lf 15570108508) (lf 15637881001) (lf 15637881001)) (lf 16376332484) (lf 3375461) (lf 1080976069211586636))) (node (node (node (lf 1237127) (lf 124807186972732) (lf 1237127) (lf 1237127)) (lf 1466515) (lf 892971) (lf 112159246434380)) (node (node (lf 14027202705) (lf 107761669537806) (lf 14027202705) (lf 14027202705)) (lf 4094074925) (lf 1859763) (lf 8456421406)) (node (node (lf 6509830169) (lf 936839988132839462) (lf 6509830169) (lf 6509830169)) (lf 14564270279) (lf 3162391) (lf 9150611976940543574062)) (node (lf 33538393350157) (lf 136354006106264) (lf 3375485) (lf 131949851967584))) (node (node (node (lf 1253521) (lf 639588119074684940) (lf 1253521) (lf 1253521)) (lf 9002857885867424759972) (lf 7315693613) (lf 1035953267547095140)) (node (node (lf 10256524826167014998022) (lf 6936804515414115024916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1564847) (lf 8121147495) (lf 6641611587432091074604)) (node (node (lf 125906229502117) (lf 972878680756518968) (lf 125906229502117) (lf 125906229502117)) (lf 130306155323533) (lf 3211569) (lf 9150620987438333214772)) (node (lf 103915460010125) (lf 1859779) (lf 95666571690014) (lf 1022424876948422668))) (node (node (node (lf 5167751181) (lf 6936804511016068513804) (lf 5167751181) (lf 5167751181)) (lf 1405154423310975000) (lf 7449927727) (lf 810743593928343582)) (node (node (lf 14563877015) (lf 936831192039817238) (lf 14563877015) (lf 14563877015)) (lf 104465954111648) (lf 1121531563521933496) (lf 918828887755554860)) (node (node (lf 3288670247) (lf 118760007204926) (lf 3288670247) (lf 3288670247)) (lf 62128917192721) (lf 3211591) (lf 9150611983537613340730)) (node (lf 131403519221927) (lf 1892455) (lf 810742499852582956) (lf 15234924564))))))
set_option maxRecDepth 524288 in
private def p15448 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x173422681ab05fe1294139813706f212e428083af0c2a0f1428583d70adb170c2e043518ac60d442b682d505a617e22b6c63d05b217921a8c56306a205ac303400f8ac6003c127c02b005e0ac412785ff0c460b04300424f844a07ba007c2d10ac600c41fb859f08c6003c30586290c46068c2648631009b1204221400f85a200c41fb800f0c3218cc2b8856d0b9e16fc4d5400f89d6132c23182d102aa003c3078231034a0a742b685cf09a2093a007c1550016015c0268097051e003c017805b0c3e24cc0bc82e50b99187e01788ab0bb20b9449381f31255167e16885630b3e187c31189c10c49187e16885630c0e0b440b54607899600c41fb85fd0c0218142b8845d0a4505ae2b1802b005e08940f485cd089e05ac30789c10c2905ae275803107ee181c0b586328c0f181c31b89c10ca5181e22e84cb1409167e31882d106a300c41fb86670c0e089452085cd08260d443344563809a016c007861e849f0f642cf856307d2093c209827d09fd1916264845d0a1515761ee855c8c3f13ac11d8a4302f2108c51f45598b6215622ecc02d005e15ce49988e504962572132c02d005e134c1324571834e26d22aec42309d228f20fac1cb08a105ae240803107ee069c118829d0ae215cc2d885770aba1764501865f084628f42e6816b041e07d22e6c42309061282221c50b13da17321a8c45d07b2132c01580310c7a110c30f81a704620a742b685cf0b3e16fc1f3851106a20da432245238a4615b2502ca050a15110e31e861f034e08c414e847f08850866015802f043206a40f4458789a6161a522c44d0949161e016802f0466161a521c28f05b609ca520c02b005e128422681e8947f13442d94a3d8906103a51dc487043e12822d9c28f09d613fa1fbc3db099e109c1fb45a38b62168a2c3c28f04c5025601a809305b20252294c5b30a52012a293c5870095055e025852702ad28e62d085b90b8907ee0fd81788a7f16ec29f453b8b7a14ea51bc2b70de91bc637882b70df9038606080e0946b00fc020827a8a6716ec2994a33851e1402298c5bd0a6128c601f804104ed17fe15d82b70bfd194605e806a8c9f0ef428045538c9e194403545278aa6149a1dcc3b9080b012c20285908b0f161c294458f8b1e161e2d98586845708ac114806a945f09ec13980c901fa0392512c3c5144928b6182839e8b1716e42c549ef8aee15ca221c44313de15c22e6c5cd0ada1454259829c94570af42b74a2988ca16fa513c495041e081a2e1c5c30b2d289609c83d49447138c23e8512944305dc1044a1f897209041cf830d004128761c4837694371014025456b8b2615aa50cc4790a25285e24384a48b5316a42214a1588d6282228fc51f0b81148e29185bf0a15284e0d9845094230c5c1b04a0f875e0e8a4ebc06300ce05122cdc48513ad1486290859a941b118c50085129417118c2874a09890a1142503c509140b27c4501c4e308fa1452500c9f10a1d27fe1ee83e102f127f60d6870984761c224fdc3df07c200824fcc5c10b8616b24fbc47113ad27d648b88e7022a22224f9c1b3041527c64f685cc93df16c42d449ed8b9e16fa4f5c5b10ab927a6275852b851e140a202c5ab0a5507fe020840503fe05e2133c02f031e05240b2425d84ba12e413340c7818e13024f3c235055d2796119827493c700b4119823f01ad2786016810300d5277e0a4816293bb136413041ab808206a40d5817893b706440c781e693b32764192836b060a0d824ecc33b067a0d824ebc1ad08a12756244845093a7031406b49d182260ab422849cf818a040c06b49cd810e02244e5c1a908e211424e4c9250922247a4d9c1df010d26b6062825901ad26a6043808908e2079a2bec2a50225021e01580868aa716f42a942998b7615f214bc297053201aa369c34b00d50aae15586d288cb173c2b641c788ca071a1f5c3d9099a117c1f54265846a09923e5c3db07ed1e9e14a826085571f2c3d382aa8f8708ec260479b93421652384c2db055d0aae155878308a70b5c15e89c0855726cc4d482ab0b7e148c2e68519090226b2155c3c508661c24155850d0a1e130c26584c908a611843ae87c30f36271e0af89b987b60c5c1fe42ab878a10cc38489b909921f0c23782aa93730f1421985090e12114c22e82ab0f8526ae2658463137126a64d481b3035a1d0438484810a32173429185bf135526e6160850a93570f1421949a984760aba3d3c9a90f921f2c3d382d70f0613ac1478139078a26e42e0851f0b2e0f4c1d784d10a011e9e3e589ab0f061e9c29185bf078a26e6158850d0a1e132c231875d05961c223d3c5cd0f96145c27287a693570ac44e0456f9372148c2df89ab0ade147c4e2c5d11387145c28c84ab087a142a4d5c29f095e26aa4e0c3c51372148c2df850d095612bc28b89bf853e26f62e889bb8b8615ba4dcc56d0b9a26de14f84b30a2d071e03f81c6936b08c414e49b385a20b643a089b1847606cc15749af80fe22421f5c15507d526b6170874093530f144d449ab854210fc28549a99352170428f859702720f4c1d987a693531314284850d08a6117423187c30e120aac15e8782934b0d1c21c42ab835a269415882ab05861d7426b815f134f079c174825e934b0ac4157823505861d724d1c4c508c2142a4d0c5cf0b9910ce23182c50a1d10c621880690865) (q (ReplayFast.packedGroup 6 0x1c4e4e383af08ae2ac43d3871313ce29a61e2850e8e2711e4389871109ca1e6e551879b0a251e9e55883af08ae11e41e2850f0a120ac425584c90a2617542eb85890a420f441e98379027219fc3d3839915522aba4f3c23505a20ac453489e69563115c2658aad878a14224e3c3c5138d2a9608889fb15492aa61cc84d10b8211b4209849306f20d824e3c3af08f214642eb85211546271c22b850f0a120f4426484cb06f22aa45568399155e11b41b04aaf86c20b1423886e6955b0ac426883a7062e1e9c38b4aab8802267a554c711046a1cc4553c3db14d52a9627584c095470df41e083d08f4f134411a87a6938f115c1e2850f0a1212ac26484cb08f214542eb852109a20ebc1e8837d057a0b1438e87230e1e1b8423889c695431b8c15d871c945f11bc51744fb85561ee2007c42f001e01aa27cc4fb09f21302065c0cb09812a7e03980af010e022404b848d13952a762458206953703040684a9987da0d6c18c4a9788920d9a54ac01d0032044a544c34708d22a222bcc467086d151e2bc8546952701941df4a91817e0e4a4cec05f077d16be2d7899c951f12d41d14a8d888a0d9a545c109077d29c61198a70897b13b42458177081d0d7e1af845084f30614013803701d6286a138c279097a09c21cbc39709812a261f68318950f03342604a858b560e9a541c23309812a0612a80d694ff0fcc21d4a7d84da130253dc075011129e618b84d5074d29de11f802094eb12fc25d827694e714544dec9bd053929c6275827291af236c46b81bd10c929be51c83d88b570cec2d54a6d83aa058a535c4eb049d29a6275844f049d299e0a781c694cb13142864a63943616441db4a6189d628d252fc4e50a2d2976230850e94b703240724a5989b21302266c155099a0fa252bc2d90a2d294e16c8a5294ab0a1c11989dc94a7120428c4a3389d628ca49ac2c91269294605d8144949f08f40bc4a4d887e0a8a525c2330512097a519c4d11465292626585ce8bcb135c2f24a478a1227c428b45118996118c2884a4388c21e52520c073004128fe23185088e8312043a04a0785ba281a318c4cb0c6128f60af89a7055d28d626982950a0128be0af83f88a230b042884a1f89aa271a508c15f07f9281e0d9866893ff0b0c4f6c4cb0a19277e26285ce93b30b0c15e874a93a701840328144939f0b0c16286ee939b0e8c1d084d506312706186839e936b017c1c949ad846a09820f0c1e108a126a60af846f07f92636246845092830b1450642438222090a49ac1ad055d0e0e19b818d0a4e0e0a493c45d09921422454c1ad0cd1152e03b8086825717242a5812a90f3194c1e94669858e279a333c4210b81197e1d983d28ca7165c2ca851f1342142421e85128c9f27c4285463d8bb2170418b834d077e04141d346338a1628a414f463185861442314c30b0aea012a312c07b06ed188e189839e841b06cc106461f84fa097a305c079012d181e26883bb0a0116d628f85b48c0b067c21a46018206035a2e0c46d0b8117fe06380d68bfb249449084f1121917960af825e8bb30c5c1cf421d88da284210dc21d043601aa2e7c3c10b9b118428445c388da13542e0c3170f9516f605e81448b7722a409788a08b73065c0b445b7833a10d22b0c223044201aa10ac52d0ac208522d8c4610782281a047c3b309e5002604780088b5f2504200898c8b570c1419245a9882e13ca004c0090a49090e1218a1e80f700f403d45a7946a28ba2d0c02b1399167e01589a88b3b010c4ec40e1806e03820fdc04103f5160611d8a428afb040c4d643e780ea15f21ecc3d907cd0c2e014830a8103008c04040e3806e038a06fc03701bd034601280d0812700d40494171807205c2190c03b06410c8e01d8322863f00ec18f45378b5614da2bbc5ab0b01156e2bb855a8a9b15dc2a6454f8b3a153a2a5c59d0a95164e2d885a88b1316c42d745878b7216da2b2c5b90ac915ee2dc85a08aeb15d42bd45858aea16222bcc5750b09158e2c985a68ac3164c2b045578b26155a2aac5bd0af100262dd80088a5f16ec2aa404b8a5e012a296c52d00951496292804a87d30f641f4405b88d6016a0d5c469035507fe0c881fe8a3b063c4ef451b805a273a283c02d13a505e60208178864b010c1924163805e058a045c02b011502260158088829b0f840a6430787be0c1a06bc02d01ad039601f80e4812f00f404b408d805602321fcc3db07f10fee1ed83fa88230f74208440f87ba103a206c3dd08190586017816082d300bc0b44165805e05920b3c02f02cd0c66018831887fb0f6c1fe4505808227fa0dfc1bf037621e224fc2d907ad002628e800880f7025c03d845088ff0c941ef84c0841706cc170820a841300f4020820887ef117c0aa81c287af11fc271851a844f1344327405b844e016a1a8c505096a141a148c0ff01fa1402127c4d109810866275842f052213fa0d5c4850712129202dc485071a129202bc485085a0e2c24f400f8b0e015c02c800f043e016c10c828f05be0d4202dc21f05ba0a3c0a282fe801f161c2b1803107ee093c007860b0c52188c318845d099201360d382d50099003e2b1824f001e06ac02d4351859e0be20d5c28f03720b3c2ec416b82aa24d202dc56300620fdc02d86190c66181433382d502d5016e22e84cb005600bc02d83510bfa08940f484eb051e) (ReplayFast.packedGroup 6 0x10fc539442b84660a1c2154427884e2a9626785b2954702e404648bf868e22fa294c48d06ed0c2e0c680f70a510006000830a816f02dc4f34aa18166182a369c53d01a1079e222844d03cd06760ce86d294ff01f42284a7d817a0e4a49ac0b9126908de11b802094b3121451ec46908a128c608780208ca303ec32849f993f2125a214c233085128be1d0839f09b2141a001c5330a7e024c00180de933b018c4ce49db84760b6c4ed4a25850e279250fc4b904e9284605a89e780ea021a4edc28f04e9275622b84ac938f1314254456388ce0fe22afc563083911b6236855e93730d7c04449a786060ca418547118e2213ea49ac35d01110e461c8831883df092c39f41e583ca11240f7454781c6151c19148c5848a0342460c109040522fe1f9843686830d0419248ad816a0222455c19f00d52286075818d01be0a0c2b58544900b01b43fec09b01251f4e21384670941032e06580e4815f01cc05780888f73030c07245f98bf617e4035400d801a0054035400b8016004c035462980760c0c31447b384ae146a03bc07708a11e6e1f983188487063c121475f815e021a101c02b016a01aa0fcc1f9040611423adc1bd01011d661a38a7e8eaf03fc072427f8a5a15ac13f45578aae05c239fc18504fd1b4e05f86d286430a64190471787b60f743ab875b08321d620abca1b09e2055a140c7170ebd055e2b48280828f051c0ab4733814602ac3f142598026013c044419984b20662398c33f0c5d1c6e24888348e2f10543b047158a0e014415746e781f21b9a0ccc3db07c20662389c7110f62106c3dc4711882e10643d943e587ca2052374c03b006e2012372c6e5079e0f3442846e590960f2c424466587b60f840cd81648ac7158c296462f87ba0f7c192462b86860c6223fc4bb097e28c2157c02d055d102e1a180b906ba0e4a202c4050fce04543fd4405823204743e943fb87f620743f381150dc61fea1fdc3fb0fae046437187d287f7047409186e30fe506660cc8164873b214c08c811d0ffa1fa4157c0c500ea27ea137c4d7145d09a601b8269114109b620283b484d300e445687f100762304136840b14fa00ec4608039115a09b420488c908160abc3f884b909aa09a413388b111560e744628397073622fc372889a84db0abc01c88ad007e09bc1368269116200e4456803b118216ac45f83fb09a2135413388ab08fe23241ce83e5118a18ac1cd86e888ff065431743fb807623042d588b1007222b423f8069067e0d0430388c507f6099c121846f0f950fee46488bf11560fec332462f868210da1cec4d509a2199427888bf0c5e0e74374c24b11351b9e06180d6855f136401c88ad0fe20aba332c4f107ca1992372c24b07ca18aa157c26f14f9090e0a48160848313b413a4235848206d41574011802208d425c8243061a0e9c371c1050a0d0ab626382ac8dbf02f405f82fc8d0f02d41b346678162182a311c49b0932114230ac4d10c29187e11a8a588953193c28944a789521114253461b8a1218662da84f28c2b13ac3e14613883613ca307c3dd13a915be21185b28abf13544dc44f9835a0b24384442b89ae057c214c2cd04bd0ff6298855e862b0d1c18c425d8842140a12ac1e703da088c044415b88e2287a06cc0d908ae056c32284c905620b1416182bd0a120f1c39082550e2a136411a8111021e185430b86e50e761cbc14a89fb08e2097c127815909d200842ce830d060d0956264845708f2106c21484dd046a136428985d50ba6168c2c383e909ea053c30f415b82b6036412a82bd0e4109560ad80d908ae143c28583c70986131426587150e5e0954391856f05ae1a1a12ac3db062e170c23685d907fa0e9c12a84f90e75056e06c845702b60ac428584cb058e1c520adc0d908ae09741e3815b0a16130c26284cb0e2a08d418a83db046a10ac535873288570c5c2368a1102220da41b080b9010d0c5630d86190e7e043c552415b878e0b14161871502b627f4373415b82b611b426b831714221b920adc4d7046a1b8c0ad8935035a11bc4d3425d81b2115c28782c513fa1b9206cc45701b20f14130850f0a120ac416284c3098a132412e86e90e521cfc11a81ad08de28f2156c41b07b1097626284cb0e35036606c85cf0956115c1e0850f0562132c26484c306fa11e413082c5055a183c309870f0e461b8414a815f08de09741fe825f01aa034c1888315046e00842b081af03cd0ab616282b1055a10a64fe86de855b0b1411a82ad0dce24d416886870a2a175c2908a24855b08d45534265856229a20aec46d06c20da43e580b9085610a403540d982ba036422b84d104ca0f1413085090992176439142658e3a09861e282bd0a1d057606c845709a205741e285090992132c38b85d90e21057622b8a6901b2115c15883c5058a14242648265046a134414a826104be03540ad871302b60ab4333847102be057430d862300d6158404281ea8e2724d4333c5d90dcd056e398815f0dc503664e383af08ae11e4389879b01b21e9c0ad8a688b8313ac14489e482b7132426582bd09a20b4438787230cce0c5c2e0846d07fa13f4215815b02f229c23d3c45715590366168871d0e5a1394289828f0ba6162c06c8711095b132c15b850a81b313ac1198a7113ca03641d584ad049e142c223844f0a0a0ac44ed8aa08f37173c25584790f35))) (q (ReplayFast.packedGroup 6 0x3943bb82bb034a115c0b585d11376147c28584af02d20a720b5c0e50eee0aec0d2847908ae05ac15fc5150956110a0b5c0e502d21dda026c7c108ae03943bb82bf0eaa275415b84cb0b7e01344d0816b0e750afe21584570f8203943bb87b509920af4026873b059a0a1c10b84b2846b03943bb82bd0469099e22b850a846b191428787b5078e056c3cb416b94ee1eec501816985ae1b1a072c2db01ca05a43aa84cb09f21c1c23182bf0ded05a611d84d9050e0b1c12f40e582d604dc27c80e5050e19a416381b50ed60bdc0cb877281cb05ac09b826709f2039428d828b02d218f413e89f481cb13e4121816b026e043c13382710dce039402f89e713e905ae08784f90ece08d416382f102d6090c13880fb01c905ae0b5846d0cbd05ae11a82c70eaa1d9c4e9826709f21c1c3da816902d508d63a484f90e0e197c16287671422274c087811104ce196c32c8235136200843b9875502c224bc0aa81bd0f6a252418780bb06ca08b23b9c23b09b20a1c31e816304bd1d2627c8707058a1d9c50882670e922202095c12b0a21197e27c87070f2e01fc3b582b1058e1d541e3865e8ed713e4383879700fe09f413382c511011d9e13384f90e0e1d24162890e8e930b1c3aa84cb09f21c1c23182b10def1f04133864e8cbf04ac32f46a391f204b445c464f8c9e145c27287a284cf099c3aa8a070e761b1c16c87c084cf1b1c3e082d90e7606cc27c870708c60b4432d8659091a044408789fb08a2099c3de84791356171c2df85891342122c51187ba84cf0b441228707043e28f423382070f2e09f43da8267078e01fc0aa88768cbf0f1c23086308c7701d4010463982aa071a21ec43d15a229b42854637916223cc096890c8c6b00e40a3408f89c2023a319c56d124d186e09c865e8b9b27c428c42a185a60a82259c2df05f110b615e842d096618ca2cac4150da9162e20a83108a4b121c51e451389be115c20c861a875b0cdc13f437b89ca144a11cc33f064904ee351877302720f1409d878306f61d9c1be82390b9214841ea423986f61d9c3b9813b0f06115c1e286310a1e1d2415882c504721bda1bdc77302761e0c1e286a302720dec2e885d70a3e148449383d30ef60ebc2be413b8ee60f14351813902761d9c2348ab3071212143b5859d00ea1e1c27283770226165454f80c507a612dc50743958272248a09dc7870ee60f14351813902761e14268839507a60f541d7837907460e7c24285ab06ee0eae062807902250e563b983c50b2e147c2e684ab0b2904ee3b983c5098a1374329813a86f71dac392878686430db4228413d844a2b0a09dc4c509ba1dcc35186390c6a11844ef8a470b8a162c2c3876b07660f4c1e884f309ee04ec09e812f06f606341d683ab0a4a0e5419042398c6e18ec1e385cd124e13143bd8785052a08e2455c34b11551c962728a188a0713ac28145958b2a194c4d084c50992144c3c2877b08ea12043e9821f0e4905f626a83f8828f05f40a34ad783b202da56ac1010a0d2b061c48360947329c451c892690af0c2406783a688bf117c560425587b6215a00bc11504a9004600b801094ef0b7c53b436588d20d92266c45f0999179620f85c2862311dc249423982be08e4237815b0622179411b81af03d9184e182831887fb12141bb421387fa084a0ebc4d9073e0e8c18981d6871f11a41c7831309460d341d042ad855a184c18483af073d184e263861295a70d141d341d781aa01aa0e4c1c903ae1142568c43d08592b3e22b8508959b017c1164acb820e051242bc3dd0862215a456c0751159285e10f8a1694e70b5424081a714e52b2653f8112937f0b5c4df85148e03116c22c8700958f08cc1438272958b11340f54ac388d607aa560c41709991ec620d87b08ae30adc2b84a778352085c27a423d847a29da55fc97312ee13c44ae4abd890a0e242514abb831e05e255cc487139527be23c89a88ae327bc2b84a13890e284a040c06d013602024e3c487138d2ade088810f13f52ad649188e9022a2242559c46907120d9a558c8bb11f604b448a436587120d92557c46906cd2ab620f84bc955313b41a0408b80ee022a525c26f0f011036274840c89a705240bc414d847a053200fc4d31495006e00d801f0225220e4718883022a244212ac121024624420f6c25500ea07b2553c47b0929103e21084e9081d2a7645a8911025a23da4d8c2e11361161602585850701157e19b855e8327064c0bc4a998172279a312c44d089e189227ac177153909f603a808a837711ac25241b18b4616241f481bb092905d60bb84ed097a09cc209827d09e905360d88175029929c622e84c907d1289e23883688917122c25e81770826289a536c5bf08822a9a4e3c1a908d611422cdc46b0b350fde16081a3042226ac1fb855b8ab6172a216c64f0a290a7e11882b5053d003e216800e82bb133c0ae4629865218a2185c33906151cfe074873e935313744e3463d89aa18f2328c03f0ca110a614384288eb702943ad48bf8142024a3dcc19b117d1e6e1a58a9881f303e43dc475983361d623afc3470f350ab622a82ac8bb30a245384581832e29b22bec4d50bb1038607380e083f706440fd451d89d6160226bc02d0af901ce039875e84d300d4134423989ae26a2017c02f0a3908de11c823693df27bc2e5850c954f119414e443d887a) (q (ReplayFast.packedGroup 6 0xe1401b8526828f07cc0eb811910a500e601d847f007213f438540398426111c23f803b0732145c1b381d703e603bc012834507b60f7418584310b5210d428a819b0b5600e4136811913ce20e4414882f108e06e4125832b028d0c2e0c3844b088e1292136c1d708fe00ec1cc86048427061c0eb80ab015220ca0f9c47f00760e643ff41958cd210120c3c47f00760e640eb840515ae061c3fd811f0fe9061e0eb8119022e20fa01dc1d7096e163c1d181870e2e047408d883f0f6600ec0eb8187028204e425b83a3004604744288853107218ec3f7803500da0c2c29a87fc830f12dc1d181d7032a008c051811d0236214441f80f50c761ecc3f78839006a00ec429833909e206341dc403b83ae047425b847f00760d0c1d1863b0fde01b408d883f0f6620e405183db07be0c641a7849d030e199441a882f0db220a40f981bd04261d6a0cac58f0fd5061e02081950722140201dc58f03ae00ec428811d0fc900ee0eb8187015611fc1ed83df088e163c1b3831906760d1c19380670a2e1b9407a826d076a16441ce875d023a047c3f087dd0076141c12d87128ebb1f9c4238023023600ec41f8a1b0f66063441c439d83ae11fc1ed83df088e0d9c18c834700aa00c41ce426d83ae11fc1ed83df088e163c1b383190676019c1368755908e04743f0426d8752296c3ea811d1011061e23f83db07be111c2c7836706320cec1a383270a2e075c37288490fc6213442280f50046028c01d81870eaa09b20c3c18d030e20dc0cc88268eab0ea407c88068b1f12dc2c783a28c0b212c08c87f88b1f11fc334844b0c761d9c1574381866a0e042c783b487230d1c1ed83dd0c0a0e4438547138e261fa43f287e70fb203d41e5818704d91c5e3f283cb0fcd00e601d803910591c4e01380230fb10a061ee871705021d5420d875c8d0f141425d84bf04f5075e0eb88208ccb096c33241d788fe0f6c1ef89d703ae0c6422380bd0d0d0a061ee82810e2d16de389804c83af075c0a2449d87b60f7424e85b68a2f0f6c1ef84b70a2e0c620ebc03107b60f7c033806500a2017c084831903ae12dc18983a30202003406b466987b60f7c1a186688f0f03ec52d4785807e032430547838fe6207409187d68ef702f43bbc10902891dce25b83a28ecf010c1bb4761820205122f2c03d148111fe2f287f70ece210c3b085e50fee047c08e883d0fbe1ecc23f82ae8ed702d40a247678bca1fdc22584b7073e18ec39883768eaf04141a483be8dfb0b3437e471387b60f7438940c381861d5a3b0c8150e9b04042de463b807a1d3211ac3dd07be08d2305c3e107be00ac31d4505832207f428241ef81e207ba100c2010c1517960678229896e0e9a007c44b088e08a400785e50941003e00784471476285c0cac19501c9003e10f828f05be003c17f4515897612dc28a84fe8eab105c20a812a8e9b00b41f083df00f20314010474985860af43a646fd855e013c4f34401902e2034200881e87cb0f9440f4087858a0af437e400b8016021a3a1c19f01c91cee225844705de129238dc44b088e0bbc25046f18de20b0415d874c8e170f6c1ee819f068e10da383c19502f1003e23f800e84e703ec0a2400f897612fc13a827301f6112c1ed844707ba1294250834b017a065400784368def20c441281bd0fb51b660c28189104508a61ee83e10452087c0bc4501897612dc28046c78a0a29d2334c35d0631197e23083c10a1d0e4601883db07be0d0c1c8829683f712ec25f83dd07c209d40fd8a7487cb0f944054659896e0e7a327c71b10a518c6415883b04961ffa2f2c1950a0916a61ed83dd0a9f018c03084348a47065c0b14517868a0e8a28ac4bb07b60f7425b8431032a1404289c34d086913d6124824b126103961a580e489bf137c46a811d10d1137e08c812310e50f3e491899b079e2652259c913023a2212211c3cd0796264a206c4c50a250cf62428043007a2872187c4df0b510a86211840c83f30b0c133413583f201ea046c089011a11ac03b412b809a1b6409c84b30f121b6409a87cf067a04ac16c874309f226c450381b30e161d8428889230b7e0bcc4d084f514461f22095c4b30f1204d40958743140e1d8416182a0826b0f14026412b8f9e1b6402687ab09ca295c2e885d70a3e153c09a83c509661e2427c87ab067a04ac3ce891513ae2844545897d075225e41b58a970cd20c3a19ec4b305b61e22095c4b30f120b6c28a86d9067a1c2c03f804d078612cc3c481390f9e0b643a18a0713621d84158812a8a2b0cf41a7827d067a1c2c03f804d0786221a19ec33d09671f3c02684530db10c3e4ff876081fb03f452d42a18f9e0a844f8830e88870aec0d282d5057f120415f4365949a18c219ec4f90f110c3e287850d09961d8426487c508c61184385815b0f390a8628b84e50f5508d619e832482d7148c1514169834e0a82072c3dd07b610da026c16908c21e5c22e87b508c61c1c0ad875507b601343de80e515721cea072c0e50eee0adc118816908ba1ed42308797009a1ef43e08a7309c617943dd416981ca1ddc15e87c101ca1ddc0b487c102d611f43dd84810e7601343de8aad0f6a1324327416b8f8203943bb82bf034e069439d870702d616fc4d08a0314ee1eea0b5c0e50eee069438384ad046a1d52026c7c1009a05ac38342bf88860afc25789bc82d7) (ReplayFast.packedGroup 6 0x132195c32b132e0cbc4c5432b866e0cac4c840a38146228c04d886c8b4f10643d840a38146027442e434d869a0efa2c8c369072511ce32284c914dd0fb61f68472813f027c452458f86ba1d7a052c09f014a216a2b4c0c101c51556481812d1191000601482850ace15a42aa80011435055e19c815686b311a4560435586aa25140c1892c86ab06140c4892886a724ec0bf8946838307041aa889106a6222a1aac35506ae26120e0c983111a0d644ca41bf830a062449541bd838206fc0de458383da0d9a2c0c30d00410c1e18380208aef248c09388728ae313641ee84ed15050f9608380bd07c915860d4844387b611bc22843f388c6110a124c0eb0182092406841ff86862a420e4c44b06ed05260a481ff07e60724017455780ca2b322a9c48906ed151e01f804104e1052e0a581668a6b018c034822c8a4f1c3c16c868e8a2f0b5c51545158bb200bc144419585aa065222cc02f04c50a26119828904c5067e03389b48337066c0cf8262862311641be831084030804392450595a60e8a27ec47d08f21d02279c4ed0b55127603b89b881230adc0484383815613dc279849d07050cee27184db09ba1b5411d85f109a20cea269c23304bd127e2748421099e13fa249c74b0df213343be418f831e134a1a5c34b07250c0e23082c5078e0c0c0e3447f8b560dda165c211154d08f622b8a010e4907b603a811282bf11bc0d682cb02be056c0f6402d805a08f221fc02d0ca108de0168236833b00b40ce415d805a057210dc02d043510a60168560845700b41154021805a0082035c02d00d50a5e016829687d30b6c08943d981d605ba0d7c1eb035e06b408941bd910a06f449943d78b9a099a1eac5bb026604c447640df81d6037a1c0c0ed07520e0206ec0c501b90c7e084831e8787009c31a431d80fa11fa077c32901dd00c61708030863713644d6429d89b210a212fc4d904bd079e53f89d0836311243124195899615c20b7c0290c5103760808507140e044a06dc1d5016d024628f89bb046212b421f829c801300f4021800906ee14a422584850912024406d86570c3a13ec16c83d70ba2147c1e280dd098a132c09584010c59037627e85cf043a190a06dc009008600f40488377091211d42948051009e014c02a80db01ba185c32a849f0baa17442d185890a3e115c567850b056205bc2a9841507d206540d8814f041e079c301416f878e0874320416d93c600aa06ec0db001205b406e8a2282db002406d8043007a0ddc244864b0e4a03762e8851f0f4d036e021803d06ee112c06d84c50996196c200862681b712ac00480911432175c29080db02da037431f416d8992087432440dd86fa0f041ea40db8956002450c85d70a420244028804f028a010c01f8139078a246c47583a907a50246021803d06ee122424284750a5214042f685eb0bbe17dc2f887250baa17442d185890a3e02442f483610612115c10e85ef082a13241ec409186fa116424b84930422104c20a85dd0bde09bc52485e080672404463812d12450026282803d00861404004864706c21214244865d078a00cc02080150026147408940338c9a19ac336865d00a2014c02a866f134a0efc20c83b31331002628284890cd61214336848d0c42176c2fd865d06fa19341e18043008200cc01e803f11fe24fc4c488c301b603740b7816d06360c7404880088a0b00f43b34501888a0dda27ec9270cc512e6028804f02890f5601e803f11fe230c09683d4893b03d407984f688ff00b40da8a30880308cc535426389b2098a1f2c02d11550c7e4eb83be812713c444740058a6e15dc0498005063d0ee649a83a0874b2a8c04481dd00ed0e76031806108710e461388a4f04e90e1626883a2867700b455b84c0864f116c0d1821103850c8e15981a5046216fc23282a2861703b4075895e810711c40d7808303d10c0e2ac85c70a1d07e626581f88383253443e81c1125501760d1805c857f0934125887e846b0b5411a42a189ca12a2136c483054108d60d382be84532864100c9f1159d07ee23289a105ae26da0cac479092900b60ca802c82ef11e422b84a880bb055416081c680b3055451c4031847605dc27685a6805b0164016803100ba0efc1d04195806200b426883a6830f12e41d3404988ae143a023c4b90749011626c8a8280770cec309402b87361302003c00703e602643bb4007800e00ec01c830907b60f741f080451032011c305802b0082010c3f6809f101e16040a383e508021982023c039018a0652022c03b0132028405687ed101e0804343402b80560f841ef85e4800f1fac1148007014a00ec40780990ec21dca003c1fb0fd6026c01d80070a0a0bd43f6400783f6061c0a38229046a00ec0228049008e00e413682f510362034200881706060ea419185470b06001c2ab426d83f600ec17a8800830f1fac05280a7007620640c38832845302643bb803b1041084e01c8309088e0da20f9c039061219620ebc039032b0c24114418785ea07ea01dc0a3013a00ec399836f0fa100ee04e803b0fe1051e1a5849c81df0c0c18f403b807a00e418484b7055e0e9a01cc1d708fe00ec1cc840510aa11fc334803903ae0f34427403983ae11fc01d8399032a00e40a380390426111c23f803b0732145c1b381d703e603bc0128187069e181408c8785066e20d432788090316)))) (q (q (ReplayFast.packedGroup 6 0x23a21adc4dd09ca1dba13dc5d10a3e03620c9c19304f50d46272845d09510d06243821f0fa50cfe5488a7d05fd097627484cf04b90cbe262861914c90c86082833e862f245c4b48119023a239c44487b30bad057618b815c851b22141468974863b0cf412c41178786045c4ba430b809a0cbc38842f78302062449c42c18312062c4ad42bf90ca0afc43a42ad87420d0c4e6422192f60f244c041b188ae290a07ac2c1083103560f98002801b174c2c385d50b460ab2001c0f500060354087807313620b6c55082f7050e180400b400381ea000c52d80f900be279c00b4003801a088407a81b105b6000c09782c50cf106c618581b086270b1415e86f48363000c0d8831d050e08cc269812f13ba03140f68313022600642a784670a460c0207ac0f509f2035207ac221001a03d2097c12f0b022ac218ec2bd0d3d03d627c80f50617032407c85e081eb13e41858003050e0c52001c971122203d4001430b89f20c2c001831504662774062814383da040a001c91111ee22d454e809d0006050a18ac2bd05861d1a0acc15909a50886110810309650c4e26c8045050e134c1cf84eb0eb201340818abe85a70d6c190429387ae1e62146c11d12250886146822105a609f426c89c105250c361e3879885a701d40f6801b018a0c52146c22105a60a32174c4eb13b50b4e4f3805f04fa28bc1868293863a1c22146c221001a279c02f850714b62a7c1c2804d036211b4305422189f207b406283c283ff1a7c364867907e61a120d8c1b1058228da0d8c74705761bb20b5c4cb046205aa05fc0bf0361065e05c8197154506c61d281dd032f152c1af411b86260a2a006c3cf001a2a6421181038aee046c08f8890801b13e40068423022e031428d84d7020628bc149819706861b7c4f0419785d207b40f241178786248c08b88e882af12d450f400d801a0f3a06aca9f00f206c2006c2fb05be0b6c00680d506020db405f822d0a6a155c1b5819709a6055a006c2fb001a0f3a086c48d0ac100360ff847106020db40f380bf04420e1c06480c5021a003210dc0b914f507fe06a819f060207fc517419d85761aa20c8c4eb072101c61f582d280df01c4037859282af0bec16880bf041e0de40ce84290322086c1a884110846055c14686f08007000c2a8428d89fa0a342ea858908ae125a0abc4fb025617fc2d783cb0bf903de07b8156851b13f428c40d5879e03541c6838b05b60a3218ac287046d0a3617d828b851a0a2c03540d581aa0f3a0dbc2c50dd503561c480d5079d06c608980c5002d03560d880d5043e126424d8a7f0c4606dc00e8ac881ab0c5426c839f07460d0c06a838d0a720c0218ac38b00360c0428d89cc836308942358a15090a006c4e38ac9019203141d083a309aa0c54559838906ca0e3c04281b106821094035828d02190c5618a862b0945153e24281e68697153c1a544238b9625d21e7c423079d1876268839e8bd711844d4430b8bd60c2c4754617818a2b22211c42312420f2448f45cb92e60f2c4894539852601aa08ac115114d0fae2e582d70a7109461f5885704a11816231860488e711cc3b8461388e61eda305c6950d3e19e42628463046218160d2816a825f1814097812d1175181647d8131113d180e382877507e61ce22ffc98f1556250a2e5c6a505aa1a2a2a6c3c513fd15261e283d30ada27fa1b2c469157904a611881290a92153423285cb06c914e616c872685a71e2c36d82d30e89012622b89f9009111de23c84770dad03862b58538800b0384002854287cf1ecc06283e705fd14fe07c85e4815314fc05443d788f20f5a239c45d08e50b2e22d82ca8b9f039c54d4569819a173a054c0e70ad1027e054809e8bf704043b5442d85ae10b22f7c86b0246232a27fc85b0246225220ec4d109fd0f66486890b11da247448c818907b10cde19b841c82cf059c48281851211058e0ef89b300c2058a2f5c0f301d223c22f4c45713dd17860f6801688ff154c23f424791c6238412388d88bb71a6c339868f07e619fa23fca8d08fe0d8a056c5e901590f0e1e185e111a90f0e08c85da814b258449b88e9128603c41e140a3814a028a236c6a31225090e121846c8aab155449245e9837e258a2f2c4df1569178608f88e48bb7049448945d785f62b5c17f45cf80ea0a9c089416f8eae0e641b140a581520292056c96312ae265c4c88987120603ac056816e84bf0a5412f402b873600aa248c87d1126124444645cd80aa01441df45bb89b2095c27f45a9932a2554248899e83fb07f413845a78c3e169a2c0c8eb0266229a22cc459158d045608a8898860f16041834237846e27720fac1db03e901a60348a92830716a40c1402b8056094c2d344458e6207220f5c1e503d6031a0eec1cd03ba11420f5c447089e07aa063c105018e2a0401541e1888a2b1200bc5bb03c2005c430812711a516ee2dd811b022e047c43345bb9106046408e8864802f049400b887083c321bc00b88d0839f073c0f045a982720cba1a2c3450631169e08285fe8787092c1e1459588e20d9a08ac1150232217a0c3c275005a0c340c34419856e19d2013c025004e008c431418383061b3c20c86ca867f0cfc1df4183883616520b3c1830312241a04fc0ad013d052e0a5816707c213020c8c041032201aa1eac3d5117a245c09688fc82af06340ab432f8b4e) (q (ReplayFast.packedGroup 6 0xb4c1cf409386c611fc1e785ab080e024a03bc03b00ca296201dc0f701f2000c16384fd0756096c12b806500c20ac4122803b00ee0b941ea8069112225844808923118e24dc40280e10e7d01de07c801b09fa000c26c80a305fe01dc05683cf009a025c0498033073e0c341f68451131a11d43018701135102b6051800309b20e64082832103820d3428083d9015a1f2c3078183061604e4358407784d203e4062800309b209141b6875703ce0e7c3cd8093078a22444b0899b00ee267a049c04d012e17f431b80330aaa0474049403b80060b1c07b83ab00ca136450484670206188c1fe803b021d040e00182c701ee019450482530756040a087c321073d040e00184d90982006c08183fd1552129a081c01b0116000c26c8757073d03de001828700c2179400182c700ea2a5413e856904c618f40b1408b88ce11a4544862b094d01de01180f680e7101c2a9406580c2019422684490116065c039807700060b1c26c811306c22a1c22684f306ed03f622684490c2d02de09583b30d75019600182c7089a112453f8113018a1792030c2cd0007019407e8003021e2a642258447016e0f741ed89e700c2018c21b84a3108209541618280800703f40a68065000601cc25d844b097e0f741f08785054a2b5c4f98102829b0b24001413185ee0d4a08dca99043606b41af40fd8006019407e84f91421043e27c800281fb03f40878065000613e416d80b713ce2a6417e82b10236025e04b804c8237017c03183bf079d0456467812d113503f600182db00ca175c54f80fd07a9043e032800309f209f405b8a9908d2116c5044103832609d2032c06502062b540eb410387f607ca066c4050f05021616182c50ce50196032849d00ca01ee081828c80cb01941788003054a0a9c18f8ad50f0e0e3a034c3c500f501960018069054a0b242f286e70a0e146c371806500be0bfc116808503fa0f3c158804d07aa025e36285e90d910216032805f045a01440338003021e0444548836b0afa0c1c2dc814c80d301a42f2407b878e1ab2034c003054a0aa428d82ff0c462abc10f8aa10dce1b8c1e78069009a0b24158807b010a0c3416c84810bd61ab2042c12f0d5a26bc33c407b85620c5a00ec01d13ea04c409985ef025d01a63978685078e04ba00ec115084a13fa001c00300d2007456a84fd036e0a32001c01d0006088c3b0822500d2031428386e309fa044c03381f300fa01ec1e78315051901ee1c982d3144d01a61678003003a01a4062811300fa1b8c0f9850700be019c1d584f105e60b9417782b10dce085c0ed81f508ea01ec1e7804d07aa0c5c03886c908ae26a203dc33f05a61642034c225059d00760018085016e085c03d80bb00ea025c11281cd03aa0bcc3bb82f505da274c4eb849b03ba0db400e8499019a01a4057c97512e60f244b74085800601ec179838a80f7045c0018ad70bc9000e057800309d2146c08b8003015e0b8c26781ed002a05e40f181ed002a006c03d808502360d820bcc0b904360e1c14540698e9201a41d240af8006146c057816185e20e2a057c0030a36179204fc491024e16a2041c4a70af2129200ec4390876154c2018442800700740018083015e02d44568777013e05844eb89d314f210ec24c83c512ea16a44ec4161815e000c05a877700ea020c1dc409f800602bc0f68015016a1ddc13988ad00ea020c173809e819b08844bf40af81060e2c0018083015e0b3c2ca801b13ae0c7c4e640af803a000c4eb89d3010629f421f836d015e0b3c1c540af84262a542388ac9019a0e2c10989cb13a60b9c138824102f1029616182bd0d1d006600c816080d30b541618526803b000c034801c813f2a3c0c34069942201d4273401d803a020c1c5401d859e000c041801d08d6275c4e981bb08b6129c24181e90f7210dc1f883a6803b000c3bd808300362acc15640038006020c2f2400383da005400189e7133a0b3c06a40038106000c0dc83010562077c0e981e30c1e0bfc24d848705a22a7c208898d06e20db404f81ed003a006c034807b94f6018c4ce89cc80d30d8410e830908620cac03d83cf00d205e41e280a480f70c2c3098a2b08e5000e0f68015015e01ec4f3899d059e000a03dc0af090a11ac208807a815f00e4184835914f6086c05780630c5e072203dc48503da033400a807501aa26740eb8a7b0b4201ec1c4836107fa13cc1cb41658a760922041c6e709fa020c56a86e30a0e006c062806703e6044c03c807d06020bfc15882d1059e28540cf83cf02ca013418c844308ea06c44d486c9061a00ca0b2c39f0382130c149879481072b543718507018a15f4180806502260b3c00c8165010513f606281ec89e3076416744e9816a2b2a273c05b0356022226bc133116d133e05b82cf05f912d61cd85a6893b2b541c5c38b093a049c0928868896706b42a5449d910a048c472449b84aa18c41404499809a0c5455f449782322402243c8dd121604644aa445b88922912214c8df10fe048c4ac4425823a046442c44238172127220cc4f1114103c607880eb119910460e981e308a106de16181b6806b00dc01a889c87e7084402443eb89ba131411441b7857a06da1e1c48114190e9616182bd0e1d0a5e14b8219044e01aa1c7ca8f04e90e3627384e10f99071622d82110346071218bc31713010e2e44889750242) (ReplayFast.packedGroup 6 0x1b2402b869f005e01b43618a230ba2147c0fc869500eb0b6c0e48287140e0b1c03a81b501f2030a036c02f0d6a1c942e8851f03f215c434a4057857a015c06a86950d92132c15e802f08ae11e425484e50d69015e0178457009a000c2b8847713521b22017c6c90d8a00bc036846b0bda016c02b406d805e13e434f82bd00da01344d186450d5a1b040ad800280db13e434f82bd009a171c2d180610d2a10ac14e86c1029e117453882350826105c036868480c30914001402f8d8a19e4017869f00c2013403c86c101261a1416284c500621b0c23e83510d69024e33c82c508c6024a03cc679058a013423180790d0a024e24089a880f300bc34f846702d501b625e86c280c31b14017819b0d3d00be03084eb00da01e4017801f803e0a240158a3480f3109c030402f80c219e423182b90d8200bc26485d90aba0b4450286c280db1a5433c8463064612b2030c679034a01843568303029e028a030c29b03fe065c001807301fa024a00cc11f1216255400c88af021601e4333887d01ba04da00cc9550032047c48580fb11de04cc4a782e7129a049409388dd0bf621f200cc11f121603ec47781d712a603b401b801911ba04042fd87610b7a21f404c895100460cd4036894d05e2251c56a824504b60182036c11f1216006446e85fb10fa049c4aa401980322534036812110f901b600c894d023e242c07d88ef09d2251c06080df02ca150200cc11f121603ec47780c113a60bc4173894701be151c2a285410a8615ac29d81ef1256077402f8019023e242c178887d00da2544053836f115d029e08f890b01f623bc060894701be150c29b880480db047c48582f101f6251c47780c101be15142b581ef1256150c29b81d712a610644ab802501da00dc19a80a7143604c403688af0cce1234102816303060fbc01741dd8a6e047c48589d713a616f40a2820312a202c443e88af00db01b445f41d792aa075c0ee811f05e2242a0ebc1dd023e242c4a6812703ad077608f890b021207744a68145016a049c43e41dd823e242c4eb81dd023e242c1738547118221f408f890b01f6048c00788dd0b822b520eec11f13a6242a0ebc4e910f902362058485011903ee4aa80fb0ed621f407c81378246237208fc955026e121c08f811d129a0f9c43e408d81720d7404640198b9e0924122894d1366077c00c41d5818209e412586d280af13442758057052d073611386070455070e14880ca8373118c0dc855b03850726163870883631aac3c783c5039a1d3c16181c90dfe06c42df89a108ca073c3b2879314a6288c39680310f21073e11881a5054507263c981c90f1d0736355878f039a1bfc3c981c988a607220e6c6ab0f1e07343b284530f250736503872d058a1e3c1e2811b09b60f0c3c941c989f21d920dfc2d7056e07ec04885bf138906ee51184fa81870a1c06141b988c6142a0c7c18f04ed06c637f85110e9d06b623d83f2800f001c21140fd800e03f2039c00700e5067e00384b48337001c30a416d800e05b20ccc00705a5065e0038524817f001c05f4193800e2852022c007008900ae003802a830f001c56440cb800e032a09ac0070269060e00381ce818f001c0634149800e0522046c007011905e60038a6a82e3001c504416f800e27da0b5c0071425059e0038a7e82c7001c4c6414d800e271a0a3c0070b35046e003861e821f001c3e1410b800e2a7a081c007049d03de003845081e705c40fb40e589921dfa06dc2bd058a1bea06ac0070801033615e842d095612bc4df4075858e0c6a032c68905aa04ea01dc2b702d500e60508380800f07cc066877b0072001c2e681f2807321540eb8007055e00e43eb8127001e204a01cc85503ae0abc003811f023a003c3ee400783e6001c08485bd03e6001c0848a510896111c252800703e60f6c1ee84b713a6144c2d94007800e01ec00384bf007200ec06d825e8077075c00380cd055e014c03a87850172112c227859f0412066436340398e2a075a003c0d500ca075c0f980d507f6095c01d83dd07be08e4374800700720334079832904b60914184844706d213bc25d83db0b76051c1a5848f01ca059c1aa86d9023a1f6a079c755102d039601c80290a5a15ac14288310dee085206ac1f303ae1bf437140cd83e6075c31d8444819301540278392811703240f6407380e603840668a9f001e121418e811b01160352066c00f00060c6c26c80cc81c301cc03a800f00061364089801b09fa005411b80cd8746141408583be81872794269827109da2aea056c2c513e2282a051c00f0006025e14384d281170c841fe4073801e01ea032c0cd018607ca01dc03b102203ac400403b81d203cc401400f801e00ec12a85b7078a2152007c03b0116003c001807300c9022e39d87430e3501ce07c82cd097612fc1ed845880cb00ec25d800f144a000a007c03b001e0b8c25f844708960b942508003094a03940cd80f914e901860df827e807700ec00182c709b20c7c03083ab07450186001803b063e136403082530745018600182c700760c7c00d89d700c2284417984d90982025c12d874d0ec20e7c0398065011613cc280408b86ce0fe418c40738036022c03940978006024e26c8077863e0e8a039c0fd14110196039839c807703dc00182c7075601dc01d84d904a6130407c84fd04ae0194158816f0126))) (q (q (ReplayFast.packedGroup 6 0xd601a809b0abe135c4b340ad805602841bb8529091202b40c840ab81560c7a056c2e7071500fe346803f0d0502ae268807b05d102a615d860480b31a3c35080590ce9001e08d80070005029e34180310d71005651185d10a3e1532005c00b01a60052051c6450b6a0142048c0910ba20adc4db8a291385018e08e8ad7111100e6026803900c61cda01cc6bd007216fc4d08a530f5d00e6051876f0072000a051c003078a028a031c04d078a02ac05380a900c602b438140ab85c2029a054c8a90005029e35e876f0f5e114c02640638d7a1ebc5118a5300c61ea2051c92708661e940af870280c700c439b4039878a0af4219892714ba1c0c3d2815b036100ae3b0806302020efc3b080b5017a0e641b1839b017613ac0cf81c1007200ac0638001037a0af437940a1850e015a04ec0f9025d0096012869a813723d44b281331165012e16689fd059a089452a846b0095015602a824680f703fc03d408d89d613640e185c0811305542bd856504a101fe143804280f713ac065406b801e000c00082bd00ea1a9a030c3c5005d015e083805680b7252c43d812311b5015e3b58ad502c1015627a892d049a2562014c029004201ca029c02905fd012e06284fd035d007e004863c803b13142e985d10b0e147c4ef8382800f001c0814009803a0ef42be40059466002400f819b059e001200fc04b09b215bc00f404b884e066c14784eb05be053402182cf14c2012c28a400980a628cc02d800880a70a3c275842f0839001614780290602274c4eb819b02121ddc00985bd0132116c09e81b70009007e14a84d909d608cc00f81c3031d007e275801e80670dd40194051898e0c3a027c2b3039d012e082816c80870be401082fa807300ac0f54037856a04a2019c0b3026900261dd83bd001100a614784eb0065008617a80bb0ec2008417681570eee0e8a012c2b70d51008e16b82d9009d008605d82728003001401c8001004222e4050809b12de221404683a08043042c000838a800b00a401c80af0086015401c897311f20dac4b683a9117200044728021000a11b405e80c101ce00dc011804b12d603bc2bf82990a7616340688053076d008e0128a6309de008a010c029007225cc1d8802080970d0c0bd8051020e0022021c36f005200e40574029807225cc02a88f900860ea44b6804b06e600a2025c03912e6015447c83a912da0cd40254029808600e402a8029117225cc47c83a912da000447280e700ae25740ea8933071622b4508847103a2183c2ce4057805e015447c813300ad010e010803912e6015447c800111ca039c1da80a90b19008601c897300aa23e400088e50182039c19a83330672010c4b7896b12ee045c01080e30a8214ec03085730b9d01862c7838a80af0bac4b4404b86d625ba01cc029021200043b5838a8053000408b4023804a286c001853d1189000601480010e9a25ba000c0290ec200a44ba8ad509b2091402a88f900c6026405d80b1016a006445c888500460d5c01c839912d60c7c19884ef052a25740758189000100e61bc805511f200dc4b980af01da0cd401c896d145a0c9403085848053244c03f8973073225ac4ba806b079a25bc0148329013900a603f8973020a01ec489897500d60f344b780b9069200240bd839912d600a402b805511f203a401b804b0aea02241a789a7013b0dac4b64089922625d403583cd12de086c03d406b80d600ba03fc06b122625d41e5802e80d701ec02a810b08d901860c5817f12ee102449e40558f0e0152028c95d030a01444994057815602744b7836f1171015607c811680a713bc030405192ba06040c4818d127a25340a4897680870cb4199896d060a25aa020c69b02aa19f201ec0430e420f1401e84c5009e091438f83b309c2184430683d307a204fc0a080410b8a161c27b808f031a0eb2020c721078a00f4262804f13be249c51f871d00821c8a021c721078a00f4262804f0e3e16642cb85870a3e023c4938a3f0826010c391404f8e3e00f439083b30e1e1a0409c854880930f1443c404384de1b82020c15b0dc100fe13d8724807b00f4393872b01b216fc4d087250e3d00f63948721007a109c39184c9051e13ac39584d1006615bc0d5813b0b621c7201ec2d109d60a3c26881c30ade08641c84011857606940dc400782220044003400d89b20032016c1a70075001e003802c8067001c0e64021800e0f9200ec00702b9005600382368027001c460400b800e0082004c06b000f002401f837900160ac4019800700a2013c01e805300aa0b242fb802f0bf2177423c83c500da01242ef820f00ad002e25c8117001600cc028804f002a014c06b88a9140e08b43a682fc8017005400983e8800f0024003803f0066013c020803d00a60db406480bf02de010c106822c800f00fc028804f00a6015400e8259001612cc23880070011007601f8051009e051400a8043003a035c16382fc8087013c01f8051028a0a9403d400786da001a01fc0150026044a00ec0150026044c01e803f002e0a9400e4033897200cc1e283c7067a1902019c07f0066010c039826d002a004c08985f1028e138c23e89410bb900ce01e803f006501fe028804f002a004c02980550cba0f1419e80890c8e044c2fc813910e2051c03f860881271c940dd407988aa162a036c2c50359015e246820a805f) (ReplayFast.packedGroup 6 0xdc3548025000a1b7403089ed0b8a161c00e86bf0766023c02884130da2170c02786b308c2016c07b81a10075001600a869b006e009400284cb04ce172429085c70b12171400a86a9046205e411f8065003e0024368867d00f211c41bc858280cb134400a8005005e0a3c359806106220df42098503075e0f4201bc015047600dc0bc86dc806f00bc1e280150d3613e433e85110b8a161c2e385590b460214265801d08be1b4402780370d1a068c35f808f0826170c0be8a670d6500760178015081a0ecc35f40098996002426880890da1005600e82bd002a08cc0bc8059801e000201ec0fd00e1007600a8075002a00bc2f185e7046605e42b8869d0d4e0d6c09d83c5098a0ecc51186530452007200ac06100da026426580650a1a16fc4d08069002a00f40ca83230ce1005604c806d002a01840328069011a01bc25e806b00b101be04c806d002a01840328069011a132c28685bf08ca26842e385a300de0dec220809a80df12f4035841300dd0236265823d0d3a024c33b4069802a018404c8069032a023453b8682811b018404c80690462132c032850d0b7e11944d0837b08820a8a034c09909960184032850d0b7e2684036808d00d200f2046c23d0d3900f601e848106f61a72032c2c3013100560328099002a00ba032c02f078a01b404c813b0122019426580950cf606a404684e50d710236114808c812b0264265806d0276024e11880a880df19dc26686b680b3104c02c406d89f20264017854d0b7e26842e385890ab20b0c511806d03e206cc037809302c6013c04a8441006219ec36586390d5d0256511829b06f60272037c2dd0366132c22b847902ee122c19d406d813200bc2a685bf1342288c2e3858913d6156416183c50996028422b8479047a05dc1f583d709621a0c33b806d038a0c9c10882cb07ee068c1bf806f02a6054419b85a50a6614bc04a80f28143001400140998132029404c808589f2021204cc00301321a5c32285bf1342001439286928133000c01780a101320f1411e8692814319fc0028457046a1a3c053869701421a441be83c1035a13e433940a788ae120426482a10d25028633f800508ae08d434784f90486147204ec0a70d39026e11880f5054500de0b580368097012c01b4005800a00da04cc341006d00a601480368107020c01b407380e600da049c197006d02360c9803681030d9401b407d891e29f203dc563006d01c60b8803680d72ab401b4069829a00da031c41f006d016e242803680ab11ac01b405388d200da027c467006d01262478392808f123c21d404189ca0e3201bc0370f4201043a982c3099600bc3df84e5000605e4117823b0eea0b5c21e4041805e01d43ba85170f7d00de01b80750ae20354022812b09b6010402380490f5a114c3b64049827213141e283b30c360124319879f003e1f1a023c12b098a0f142fa85f30d761b6c05b80930ca600761e8801d0091010615589df0b7e268402086bb01261b6a020c9df0b92148423084c5078a010430d87ac806f00dc35d86990db60b0c2a685bf1342024c1bd84810d1600c453b82cf000100de1e280370ea21d8c22984e50e9613e402986ef139e0f0c38c4037899600dc3d681bf0a9a1db42e285bf04760b6c2c389a102f2288c529812b09f61cd426e8174806f0f1401b8047047605e4095861b0ada1532023c0710a9a16fc4d08465053e297c3c5403780a604e41e2854d0b8e16fc2e485a31342119429083d30c360ebc09584eb051e05e4268852b082600dc3c5809304ba29dc2494037891a08bc16f82c302720f140df8037009e0a8c067870d0342011c0868a77042e081c1a381730869014e11d89b102f2003a01ac301006a010a020c5090b7e2684511403f833a19f201ac2e50042045c16d80c505ca000401081428067045446a402b8826106c52540238d521a6c33e84cb01510046015800f00220b94010802315ae137c29f83ab07a9008e008802105ca008c01982ef00a60ac449181390f7e115c28785bf08ca05a439e8217006900ce3bc83c50729008e00882e5004200ac01f82cf042e076c0ec8023122e27d40198063013900fe172808d001d00ae0cd800e802300a4158802f005601ac008803f08ae010402a85ad0a3e29a202ac6d708ee115c10784950826105455286d0808300ac03582b1005e004401f80410b7e26840498a230d71010622b8265005d00fe15586db1446174428f86450d9a002432f86b0802300ac03582ef093e004422b845d0d990046008802b00d600bc15880410592085c5348055046a00fc345405580b61a92020c011005601ac01782b100820154534805b8b7e2684392819b0d3901560cd86a480830a6c015806b05ca00d604682ce80230bbc015806b093e0b9410786d10992066c35480350cfa00440468040806b076c0e5860e805713bc0074027863e134403d84ef0212051405a80b10b7a00ac01080a1015613ac06a8027069e00242ca814b059e06dc02d842901e2062414188f90ace14c429d803500aa048c15f85ce80ab225c43288d7010100d647180550b9d009e055831f02f208fc089807d09a200ac1d3801b01aa01ec2778109028a02d4058809913a616f401080a1068a0f8c0568371150a061c22183ff1442103c21083f5059e06dc135802700b610a407882c111f200d42ed806900a9)) (q (ReplayFast.packedGroup 4 0x115c23c8005019a007c3b48771001a1c92001c007033601d400140118b820b7c119818f012d00260258007800e00444eb89d300260024173849c802328cc0014009800e00240138ad5070a003a004c00700ae010a003c0070012005c28d8034801313f408b8007800e1794283805f00ce03f437180090006187400881990091004600184d10dc61874008850700ce03f400382cf0036165418c846f03d21d7c4f44009800e0b3c02a803d0bc9001e56b8019059e022c0e981e3000e0b8c00480f70ad22a5400a81630c1e0db44e4800f09d61c1c13b4015859e074c0f1807080130014004812d0116125c00284fd0116042c0194009800a13f4045810b0012046401940098216231a003c10b000a022c1ea4005802a001403a86a90466136401780070dae0024368842b0cfa00fc23181a5078a09842e3855902f2007c35f86dd00821acc1d9832f038e1034209814f00f5002600a80050d7e001c36b80750d5208cc01781790dba0af41d980a2800f15c4002c015000a1b5c276869b005e002435484f900620f1433e868d0a22171c2ac8007021e1acc26a805d0da100260048457002a1a6c118829b000a1b5c011802d14ee1a32004c0150d3608c414d80050dae00a40118a770d1a00b422e84610da21acc0318080800b005434d84cb005e) (ReplayFast.packedGroup 3 0x1800514aa0a1c2b880f9000213ac0084001800601d40004005801e066c2758045000d00060038005001e002c000807313ae274c0108a5500b60022000c00707d6000401c82bd01b610ac07282008017003c00280070016000404382bd012e10ac3c6802b029e28e43c0400b800e003c02580870001002608085710b7a020a002c3c5001a0014003800f002603844eb89d300420bac0008159001201f400d88ad0016027c0f281e102ce0fbc0234013801e0c4c000400d801e01fc0034005800a1de415e8058800b0014029800709b201c403980fd00ed001602684dd000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15448 : (runProg 6 (evenMask 217) (s15448,get4 s15448 0) p15448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h62 h64 h78 h79 h91 h96 h103 h106 h109 h110 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u103 Z2429 103) 109) 111)
  have u107 := (R u111 (R u109 (R u103 Z2438 103) 109) 111)
  have u127 := (R u111 (R u109 (R u103 Z2441 103) 109) 111)
  have u13 := (R u77 Z599 77)
  have good : Claims4 f s15448 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z6174,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1163,Z2623,Z4134⟩,⟨⟨Z251,Z6839,Z251,Z251⟩,(R Z1418 u27 27),(R u53 Z2821 53),(R Z4923 u79 79)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R u96 Z1658 96) u128 128),(R Z3101 u128 128),(R Z5131 u112 112)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2052 u39 39),Z3647,(R Z5576 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6346 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 Z1219 96),Z2694,(R Z4252 u127 127)⟩,⟨⟨(R u4 Z341 4),(R (R Z6916 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1471 u13 13) u61 61),(R Z2907 u128 128),(R Z4973 u79 79)⟩,⟨⟨(R u14 Z669 14),(R (R Z7482 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,(R Z1788 u39 39),Z3337,(R Z5228 u112 112)⟩,⟨Z1023,(R (R u106 (R Z2184 u105 105) 106) u110 110),Z3778,(R (R Z5798 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z6566 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1279 121),(R u53 Z2729 53),(R Z4488 u112 112)⟩,⟨⟨(R u1 Z389 1),(R (R Z7021 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u62 Z1518 62),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z5036 u79 79) u112 112)⟩,⟨⟨(R u14 Z773 14),(R (R Z7626 u64 64) u128 128),(R u14 Z773 14),(R u14 Z773 14)⟩,(R u68 Z1854 68),Z3424,Z5303⟩,⟨Z1093,(R u62 Z2362 62),Z3874,(R (R Z5851 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6733,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1337,(R u62 (R u53 Z2761 53) 62),Z4676⟩,⟨⟨Z515,(R Z7124 u110 110),Z515,Z515⟩,(R u91 Z1590 91),(R u57 Z3002 57),Z5059⟩,⟨⟨Z911,(R (R (R Z7729 u64 64) u110 110) u128 128),Z911,Z911⟩,(R (R Z1971 u101 101) u110 110),Z3550,Z5412⟩,⟨Z1120,(R u121 (R u117 Z2551 117) 121),(R Z4060 u79 79),Z6002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6218 u110 110),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1178,Z2649,(R Z4188 u127 127)⟩,⟨⟨(R Z276 u78 78),(R (R Z6855 u64 64) u128 128),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u91 Z1424 91),(R u117 (R u103 Z2844 103) 117),(R Z4932 u79 79)⟩,⟨⟨(R u68 Z590 68),Z7423,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1712,(R (R u62 (R Z3179 u61 61) 62) u64 64),Z5183⟩,⟨⟨(R u4 Z987 4),(R Z7819 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u103 Z2059 103),Z3696,Z5581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6386 u110 110),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u96 Z1226 96),Z2706,Z4290⟩,⟨⟨(R u4 Z351 4),(R (R Z6945 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u77 Z1481 77),(R Z2911 u128 128),(R (R Z4978 u79 79) u127 127)⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R Z7508 u110 110),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,(R u4 Z1822 4),Z3353,Z5232⟩,⟨(R u117 Z1053 117),Z2198,Z3806,(R Z5808 u107 107)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6654,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1300,(R u117 Z2741 117),(R Z4600 u107 107)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z7036 u64 64) u128 128),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,(R u96 Z1528 96),(R u62 (R u57 Z2951 57) 62),(R (R (R Z5041 u79 79) u112 112) u127 127)⟩,⟨⟨(R u65 Z840 65),Z7643,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u68 Z1862 68),Z3451,Z5335⟩,⟨Z1103,Z2465,Z3878,Z5863⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6747 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u91 Z1375 91),(R u117 Z2782 117),(R Z4706 u127 127)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u96 Z1637 96),(R u121 Z3027 121),Z5070⟩,⟨⟨Z916,(R (R Z7740 u64 64) u128 128),Z916,Z916⟩,(R (R Z1975 u101 101) u110 110),Z3585,(R (R Z5552 u107 107) u112 112)⟩,⟨Z1125,Z2582,(R Z4076 u79 79),Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6306,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1186,Z2662,Z4199⟩,⟨⟨Z295,(R (R (R Z6880 u64 64) u110 110) u128 128),Z295,Z295⟩,(R u91 Z1429 91),Z2878,(R Z4940 u79 79)⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z7449 u110 110),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,(R u106 Z1746 106),(R u62 (R Z3183 u61 61) 62),Z5196⟩,⟨⟨(R u68 Z1002 68),(R (R Z7832 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2072,Z3729,(R Z5675 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6450,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u57 Z1242 57),Z2713,(R Z4310 u127 127)⟩,⟨⟨(R u68 Z365 68),(R (R Z6991 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1500,(R u57 Z2920 57),(R Z4998 u79 79)⟩,⟨⟨Z713,(R Z7527 u110 110),Z713,Z713⟩,(R u4 Z1831 4),Z3373,Z5252⟩,⟨(R u117 Z1062 117),Z2247,Z3830,(R Z5838 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6674 u110 110),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1313,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z4652 u112 112)⟩,⟨⟨(R Z464 u42 42),Z7072,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1553,(R u121 (R u106 Z2975 106) 121),(R (R Z5046 u79 79) u127 127)⟩,⟨⟨Z869,(R (R Z7677 u64 64) u128 128),Z869,Z869⟩,Z1929,Z3469,(R Z5386 u107 107)⟩,⟨Z1108,(R (R Z2475 u47 47) u64 64),Z3882,Z5954⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z6789 u110 110),(R u1 Z182 1),(R u1 Z182 1)⟩,(R u91 Z1388 91),(R u117 Z2789 117),(R Z4904 u79 79)⟩,⟨⟨(R u4 Z560 4),(R Z7244 u110 110),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u96 Z1644 96),Z3072,(R Z5087 u127 127)⟩,⟨⟨(R Z941 u27 27),(R Z7759 u110 110),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u111 (R u103 Z2020 103) 111),Z3594,(R Z5566 u112 112)⟩,⟨Z1129,Z2601,(R Z4104 u79 79),(R (R Z6098 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6326,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,Z2671,Z4230⟩,⟨⟨Z334,(R Z6897 u110 110),Z334,Z334⟩,(R u96 Z1439 96),Z2895,(R Z4948 u79 79)⟩,⟨⟨(R u14 Z665 14),(R (R Z7467 u64 64) u128 128),(R u14 Z665 14),(R u14 Z665 14)⟩,Z1761,(R (R (R Z3235 u47 47) u61 61) u64 64),Z5204⟩,⟨⟨(R u68 Z1010 68),(R Z7844 u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u106 Z2177 106),Z3760,(R (R Z5692 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6518 u110 110),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u121 Z1271 121),Z2717,Z4403⟩,⟨⟨(R u68 Z373 68),(R (R Z7000 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u14 Z1508 14),(R u121 Z2934 121),(R (R Z5024 u79 79) u107 107)⟩,⟨⟨(R u14 Z762 14),(R (R Z7577 u64 64) u128 128),(R u14 Z762 14),(R u14 Z762 14)⟩,(R u4 Z1838 4),Z3388,(R Z5294 u112 112)⟩,⟨Z1076,(R Z2268 u42 42),Z3861,(R Z5843 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6713,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1328,(R u53 Z2756 53),(R Z4662 u112 112)⟩,⟨⟨Z493,(R Z7091 u110 110),Z493,Z493⟩,Z1573,(R u121 (R u106 Z2982 106) 121),(R Z5051 u79 79)⟩,⟨⟨Z895,(R Z7693 u110 110),Z895,Z895⟩,Z1942,Z3531,Z5404⟩,⟨Z1116,(R u57 (R u53 Z2512 53) 57),Z3886,Z5974⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z6805 u64 64) u128 128),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,(R u91 Z1392 91),(R u53 Z2808 53),(R (R Z4914 u79 79) u112 112)⟩,⟨⟨(R u68 Z574 68),(R (R Z7256 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R u96 Z1654 96) u128 128),Z3086,Z5111⟩,⟨⟨Z966,(R Z7778 u110 110),Z966,Z966⟩,Z2030,Z3633,(R (R Z5571 u112 112) u127 127)⟩,⟨Z1158,Z2608,(R (R Z4118 u79 79) u127 127),Z6146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6190,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1165,Z2645,(R Z4164 u112 112)⟩,⟨⟨Z264,(R Z6844 u110 110),Z264,Z264⟩,(R (R Z1419 u27 27) u32 32),(R u117 Z2833 117),(R (R Z4928 u79 79) u107 107)⟩,⟨⟨(R u68 Z586 68),(R (R Z7292 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u1 Z1663 1),Z3102,(R Z5162 u107 107)⟩,⟨⟨(R u4 Z982 4),(R (R Z7807 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2053 u39 39),Z3649,Z5577⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6354,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u96 Z1222 96),Z2697,Z4258⟩,⟨⟨(R u4 Z345 4),Z6934,(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R Z1472 u13 13) u61 61),Z2908,(R Z4974 u79 79)⟩,⟨⟨(R u14 Z670 14),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u14 Z670 14),(R u14 Z670 14)⟩,Z1789,Z3341,Z5229⟩,⟨(R u53 Z1027 53),(R (R u106 (R Z2185 u105 105) 106) u110 110),Z3780,(R (R Z5799 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6614 u110 110),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u121 Z1280 121),(R (R u53 Z2736 53) u61 61),Z4500⟩,⟨⟨(R u65 Z415 65),(R Z7023 u110 110),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u62 (R u14 Z1519 14) 62),Z2946,(R (R Z5037 u79 79) u112 112)⟩,⟨⟨(R Z783 u32 32),(R (R (R Z7629 u64 64) u110 110) u128 128),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u68 Z1857 68),Z3427,Z5307⟩,⟨Z1098,(R u14 Z2363 14),Z3875,Z5853⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6734,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1338,(R u62 (R u53 Z2762 53) 62),Z4680⟩,⟨⟨(R Z517 u27 27),(R Z7133 u110 110),(R Z517 u27 27),(R Z517 u27 27)⟩,(R u96 Z1633 96),(R u57 Z3010 57),Z5061⟩,⟨⟨Z913,(R (R Z7732 u64 64) u128 128),Z913,Z913⟩,(R (R Z1972 u101 101) u110 110),Z3563,(R Z5414 u127 127)⟩,⟨Z1122,Z2560,(R Z4065 u79 79),Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6294,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1179,Z2659,Z4190⟩,⟨⟨(R Z279 u78 78),(R (R Z6862 u64 64) u128 128),(R Z279 u78 78),(R Z279 u78 78)⟩,(R u96 (R u91 Z1425 91) 96),(R u117 Z2845 117),(R Z4933 u79 79)⟩,⟨⟨(R u68 Z592 68),(R (R Z7433 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1734 u42 42),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z5187⟩,⟨⟨(R u4 Z989 4),(R (R Z7822 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u103 Z2062 103),Z3719,(R Z5583 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6398 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 Z1228 96),Z2707,Z4291⟩,⟨⟨(R u4 Z352 4),(R (R Z6958 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u77 Z1485 77),(R u57 Z2914 57),(R (R Z4993 u79 79) u107 107)⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R (R Z7511 u64 64) u128 128),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,(R u4 Z1825 4),Z3355,(R Z5234 u127 127)⟩,⟨(R u117 Z1056 117),(R Z2212 u47 47),Z3823,(R Z5811 u107 107)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6658 u110 110),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1302,(R u117 Z2742 117),(R Z4604 u107 107)⟩,⟨⟨(R u65 Z427 65),Z7038,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1531,(R u62 (R u57 Z2953 57) 62),(R Z5042 u79 79)⟩,⟨⟨(R u65 Z845 65),(R Z7648 u110 110),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1863 68),Z3456,Z5336⟩,⟨Z1104,Z2467,Z3879,(R Z5865 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6749,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u91 Z1378 91),(R u117 Z2783 117),(R Z4708 u127 127)⟩,⟨⟨(R u4 Z554 4),(R Z7198 u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u96 Z1638 96),(R u121 (R u91 Z3029 91) 121),Z5074⟩,⟨⟨Z917,(R (R Z7747 u64 64) u128 128),Z917,Z917⟩,(R u111 (R u103 Z2008 103) 111),Z3586,(R Z5554 u107 107)⟩,⟨Z1126,Z2585,(R (R Z4088 u79 79) u107 107),(R (R Z6026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6310,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1203 u32 32),Z2666,Z4200⟩,⟨⟨(R Z303 u39 39),(R (R Z6883 u64 64) u128 128),(R Z303 u39 39),(R Z303 u39 39)⟩,(R u96 Z1431 96),(R Z2880 u64 64),(R (R Z4943 u79 79) u107 107)⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),(R (R Z7452 u64 64) u128 128),(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,(R u106 Z1749 106),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5199 u107 107)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7836 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2082 u112 112),Z3756,(R (R Z5679 u107 107) u127 127)⟩⟩,⟨⟨⟨Z88,Z6470,Z88,Z88⟩,(R u121 (R u91 Z1265 91) 121),Z2714,Z4398⟩,⟨⟨(R u68 Z366 68),Z6995,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1505,(R u57 Z2922 57),(R (R Z5001 u79 79) u127 127)⟩,⟨⟨Z722,(R (R Z7530 u64 64) u128 128),Z722,Z722⟩,(R u4 Z1833 4),Z3382,Z5255⟩,⟨(R u117 Z1064 117),Z2248,Z3854,(R Z5839 u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6694 u110 110),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1320,Z2753,(R Z4654 u112 112)⟩,⟨⟨(R u106 Z476 106),(R Z7078 u110 110),(R u106 Z476 106),(R u106 Z476 106)⟩,Z1567,(R u121 Z2976 121),(R Z5047 u79 79)⟩,⟨⟨Z875,(R (R Z7681 u64 64) u128 128),Z875,Z875⟩,Z1935,Z3489,(R Z5399 u112 112)⟩,⟨Z1110,(R (R Z2477 u47 47) u64 64),Z3883,Z5958⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6792 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u91 Z1389 91),(R Z2805 u126 126),(R Z4905 u79 79)⟩,⟨⟨(R u4 Z563 4),(R (R Z7247 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u96 Z1646 96),(R Z3073 u64 64),Z5103⟩,⟨⟨(R u91 Z948 91),(R (R Z7762 u64 64) u128 128),(R u91 Z948 91),(R u91 Z948 91)⟩,(R u111 (R u103 Z2021 103) 111),Z3596,(R Z5567 u112 112)⟩,⟨Z1135,Z2602,(R Z4105 u79 79),Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6330,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1213 96),Z2677,Z4232⟩,⟨⟨(R u4 Z335 4),(R (R Z6900 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1447,Z2901,(R (R Z4951 u79 79) u127 127)⟩,⟨⟨(R u14 Z666 14),(R Z7470 u110 110),(R u14 Z666 14),(R u14 Z666 14)⟩,Z1773,(R (R Z3237 u47 47) u61 61),Z5205⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u106 Z2178 106),Z3762,Z5698⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6530 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u121 (R u91 Z1274 91) 121),Z2718,Z4404⟩,⟨⟨(R u68 Z377 68),(R Z7005 u110 110),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u62 Z1509 62),(R u121 Z2936 121),(R (R Z5025 u79 79) u107 107)⟩,⟨⟨Z765,(R (R Z7587 u64 64) u128 128),Z765,Z765⟩,(R u68 Z1848 68),Z3413,(R Z5295 u112 112)⟩,⟨Z1087,(R u106 Z2282 106),Z3866,(R Z5844 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6716,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1331,(R u53 Z2757 53),(R Z4664 u112 112)⟩,⟨⟨Z500,Z7108,Z500,Z500⟩,(R u96 (R u91 Z1580 91) 96),Z2999,(R (R Z5053 u79 79) u127 127)⟩,⟨⟨Z899,Z7695,Z899,Z899⟩,Z1962,Z3534,Z5405⟩,⟨Z1117,(R u121 (R u117 Z2538 117) 121),(R Z3970 u127 127),Z5986⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6819,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u91 Z1393 91),(R u53 Z2810 53),(R Z4916 u79 79)⟩,⟨⟨(R u68 Z577 68),(R Z7261 u110 110),(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R u96 Z1655 96) u128 128),Z3092,Z5112⟩,⟨⟨Z970,(R (R Z7786 u64 64) u128 128),Z970,Z970⟩,Z2041,Z3641,Z5572⟩,⟨Z1160,Z2610,(R (R Z4120 u79 79) u127 127),(R Z6154 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6206,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1167,Z2646,Z4166⟩,⟨⟨Z270,(R (R Z6847 u64 64) u128 128),Z270,Z270⟩,(R Z1420 u32 32),(R u117 (R u103 Z2835 103) 117),(R (R Z4930 u79 79) u112 112)⟩,⟨⟨(R u68 Z587 68),Z7399,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u65 Z1689 65),(R Z3103 u128 128),(R Z5174 u112 112)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z7814 u64 64) u110 110) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2056,Z3651,Z5578⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6358,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u96 Z1223 96),Z2699,(R Z4286 u112 112)⟩,⟨⟨(R u4 Z346 4),Z6940,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u77 Z1476 77),(R Z2909 u128 128),(R Z4975 u79 79)⟩,⟨⟨(R u14 Z671 14),(R (R Z7488 u64 64) u128 128),(R u14 Z671 14),(R u14 Z671 14)⟩,(R Z1815 u107 107),Z3351,Z5230⟩,⟨(R u53 Z1032 53),(R u106 (R Z2186 u105 105) 106),Z3793,(R Z5804 u107 107)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6630,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1288,(R u117 Z2737 117),(R Z4510 u127 127)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z7030 u64 64) u128 128),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,(R u62 (R u14 Z1520 14) 62),(R u62 (R u57 Z2947 57) 62),(R (R Z5038 u79 79) u112 112)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z7639 u110 110),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,(R u68 Z1859 68),Z3428,(R Z5309 u127 127)⟩,⟨Z1100,(R u62 (R u14 Z2364 14) 62),Z3876,Z5857⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6738,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1339,(R u53 Z2763 53),Z4683⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z7136 u64 64) u128 128),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,(R u96 Z1634 96),(R u57 Z3011 57),(R Z5066 u112 112)⟩,⟨⟨Z914,Z7735,Z914,Z914⟩,(R Z1973 u101 101),Z3566,(R Z5523 u107 107)⟩,⟨Z1123,Z2576,(R Z4066 u79 79),Z6010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6298,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1181,Z2660,Z4197⟩,⟨⟨(R Z280 u78 78),(R (R Z6873 u64 64) u128 128),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u96 (R u91 Z1426 91) 96),(R u117 (R u103 Z2848 103) 117),(R (R Z4936 u79 79) u127 127)⟩,⟨⟨Z595,(R (R Z7443 u64 64) u128 128),Z595,Z595⟩,(R u106 Z1743 106),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z5189 u127 127)⟩,⟨⟨(R u4 Z990 4),(R (R Z7826 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u103 Z2066 103),Z3725,(R Z5585 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6422,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1231,Z2709,Z4300⟩,⟨⟨(R u4 Z353 4),(R (R Z6970 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u77 Z1487 77),(R u57 Z2917 57),(R (R Z4995 u79 79) u112 112)⟩,⟨⟨Z710,(R Z7518 u110 110),Z710,Z710⟩,(R u4 Z1827 4),Z3357,(R Z5249 u107 107)⟩,⟨(R u117 Z1058 117),(R Z2214 u47 47),Z3827,(R (R Z5813 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z6666,(R u68 Z159 68),(R u68 Z159 68)⟩,Z1305,(R u117 Z2745 117),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z7043,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,(R u96 Z1537 96),(R u57 Z2955 57),(R Z5043 u79 79)⟩,⟨⟨Z859,(R (R Z7651 u64 64) u128 128),Z859,Z859⟩,(R u68 Z1864 68),Z3458,(R Z5339 u127 127)⟩,⟨Z1105,Z2469,Z3880,(R Z5867 u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6781,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u91 Z1381 91),(R u117 Z2785 117),(R Z4720 u127 127)⟩,⟨⟨(R u4 Z555 4),(R (R Z7201 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u96 Z1640 96),(R u121 (R u91 Z3040 91) 121),(R Z5081 u112 112)⟩,⟨⟨Z924,(R (R Z7753 u64 64) u128 128),Z924,Z924⟩,(R u111 (R u103 Z2011 103) 111),Z3589,(R Z5555 u107 107)⟩,⟨Z1127,Z2598,(R (R Z4096 u79 79) u112 112),Z6042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6318,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1208 u32 32),Z2667,(R Z4226 u112 112)⟩,⟨⟨(R Z304 u39 39),Z6886,(R Z304 u39 39),(R Z304 u39 39)⟩,(R u96 Z1433 96),(R Z2881 u64 64),(R (R Z4945 u79 79) u112 112)⟩,⟨⟨(R u14 Z663 14),(R Z7457 u110 110),(R u14 Z663 14),(R u14 Z663 14)⟩,(R u106 Z1752 106),(R (R Z3233 u61 61) u64 64),(R Z5201 u112 112)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z7839 u64 64) u110 110) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u57 Z2097 57),Z3758,(R Z5689 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6478 u110 110),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u121 Z1268 121),Z2715,Z4401⟩,⟨⟨(R u68 Z371 68),(R Z6997 u110 110),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u14 Z1506 14),(R u121 Z2930 121),(R (R (R Z5022 u79 79) u107 107) u112 112)⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R (R Z7538 u64 64) u128 128),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,(R u4 Z1836 4),Z3385,(R Z5281 u107 107)⟩,⟨(R u117 Z1067 117),(R Z2264 u42 42),Z3859,(R Z5840 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1322,(R u53 Z2754 53),(R Z4656 u112 112)⟩,⟨⟨(R u106 Z482 106),(R (R Z7081 u64 64) u128 128),(R u106 Z482 106),(R u106 Z482 106)⟩,Z1568,(R u121 (R u106 Z2980 106) 121),(R Z5048 u79 79)⟩,⟨⟨Z882,(R (R (R Z7684 u64 64) u110 110) u128 128),Z882,Z882⟩,Z1937,Z3498,(R Z5400 u112 112)⟩,⟨Z1114,(R (R Z2478 u47 47) u64 64),Z3884,Z5962⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z6796,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,(R u91 Z1390 91),Z2806,(R Z4907 u79 79)⟩,⟨⟨(R u4 Z564 4),Z7251,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u96 Z1649 96),(R Z3074 u64 64),(R Z5108 u112 112)⟩,⟨⟨(R u91 Z954 91),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u111 (R u103 Z2023 103) 111),Z3613,(R Z5568 u112 112)⟩,⟨Z1151,Z2605,(R Z4107 u79 79),Z6130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6334 u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1216 96),Z2690,Z4240⟩,⟨⟨(R u4 Z339 4),Z6907,(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1469 u61 61),Z2904,(R (R Z4970 u79 79) u107 107)⟩,⟨⟨(R u14 Z667 14),(R (R Z7473 u64 64) u128 128),(R u14 Z667 14),(R u14 Z667 14)⟩,Z1779,Z3317,Z5223⟩,⟨⟨(R u68 Z1015 68),(R (R Z7848 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u106 Z2182 106),Z3763,Z5702⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6538,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u121 (R u91 Z1276 91) 121),(R u53 Z2721 53),(R Z4418 u127 127)⟩,⟨⟨(R u68 Z378 68),(R (R Z7008 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u62 (R u14 Z1510 14) 62),(R u121 Z2938 121),(R (R Z5026 u79 79) u107 107)⟩,⟨⟨Z767,(R (R Z7596 u64 64) u128 128),Z767,Z767⟩,(R u68 Z1851 68),Z3417,(R (R Z5297 u112 112) u127 127)⟩,⟨Z1088,(R u106 Z2284 106),Z3868,(R Z5847 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6719,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1335,(R u62 (R u53 Z2758 53) 62),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨Z506,(R (R Z7117 u64 64) u128 128),Z506,Z506⟩,(R u96 Z1581 96),(R u57 Z3000 57),(R (R Z5055 u79 79) u127 127)⟩,⟨⟨Z901,(R (R Z7696 u64 64) u128 128),Z901,Z901⟩,Z1963,Z3540,Z5408⟩,⟨Z1118,(R u121 (R u117 Z2544 117) 121),(R Z4052 u79 79),Z5990⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z6828 u64 64) u128 128),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,Z1394,(R u53 Z2817 53),(R (R Z4920 u79 79) u127 127)⟩,⟨⟨(R u68 Z580 68),(R (R Z7264 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R u96 Z1656 96) u128 128),Z3098,(R Z5114 u127 127)⟩,⟨⟨(R u4 Z973 4),(R Z7787 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2044,Z3642,Z5573⟩,⟨Z1161,Z2611,Z4122,Z6162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6210,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1177,Z2647,(R Z4186 u127 127)⟩,⟨⟨(R Z275 u78 78),(R Z6852 u110 110),(R Z275 u78 78),(R Z275 u78 78)⟩,(R u96 (R u91 Z1421 91) 96),(R u117 Z2836 117),(R Z4931 u79 79)⟩,⟨⟨(R u68 Z589 68),Z7400,(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z1706 u101 101) u105 105),(R Z3104 u128 128),(R Z5175 u112 112)⟩,⟨⟨(R u4 Z986 4),(R (R Z7817 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u103 Z2057 103),Z3691,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6378,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1224,Z2703,(R Z4288 u112 112)⟩,⟨⟨(R u4 Z347 4),(R Z6942 u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u77 Z1479 77),(R Z2910 u128 128),(R Z4976 u79 79)⟩,⟨⟨(R u14 Z672 14),(R (R Z7500 u64 64) u128 128),(R u14 Z672 14),(R u14 Z672 14)⟩,Z1818,Z3352,Z5231⟩,⟨(R u53 Z1038 53),(R (R u106 (R Z2187 u105 105) 106) u110 110),Z3799,(R Z5807 u107 107)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z6638 u110 110),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1299,(R u117 Z2738 117),(R Z4512 u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u96 Z1527 96),(R u57 Z2948 57),(R (R Z5039 u79 79) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z7642 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u68 Z1860 68),Z3430,(R Z5333 u112 112)⟩,⟨Z1101,(R u62 (R u14 Z2368 14) 62),Z3877,(R Z5859 u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6744 u110 110),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1340,(R u117 Z2780 117),(R Z4690 u127 127)⟩,⟨⟨(R u4 Z548 4),(R (R Z7144 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u96 Z1635 96),(R u57 Z3013 57),Z5067⟩,⟨⟨Z915,Z7739,Z915,Z915⟩,(R (R Z1974 u101 101) u110 110),Z3582,Z5527⟩,⟨Z1124,Z2581,(R Z4067 u79 79),(R Z6014 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6302,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1182,Z2661,Z4198⟩,⟨⟨Z289,(R (R Z6877 u64 64) u128 128),Z289,Z289⟩,(R u96 (R u91 Z1427 91) 96),Z2859,(R Z4938 u79 79)⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z7444,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,Z1744,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z5194⟩,⟨⟨(R u68 Z999 68),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2068,Z3727,(R (R Z5673 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6434 u110 110),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1235,Z2710,Z4303⟩,⟨⟨(R u68 Z361 68),(R (R Z6981 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1495 u125 125),(R u57 Z2918 57),(R Z4997 u79 79)⟩,⟨⟨Z711,Z7522,Z711,Z711⟩,(R u4 Z1828 4),Z3359,(R Z5251 u112 112)⟩,⟨(R u117 Z1059 117),Z2242,Z3829,(R (R Z5815 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z6670 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1310,(R u117 Z2748 117),(R Z4650 u112 112)⟩,⟨⟨Z440,(R (R Z7052 u64 64) u128 128),Z440,Z440⟩,(R (R Z1551 u78 78) u126 126),(R u121 Z2974 121),(R Z5044 u79 79)⟩,⟨⟨Z864,(R (R Z7659 u64 64) u128 128),Z864,Z864⟩,Z1924,Z3465,(R Z5354 u107 107)⟩,⟨Z1107,Z2472,Z3881,(R Z5870 u127 127)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z6783,(R u1 Z181 1),(R u1 Z181 1)⟩,(R u91 Z1387 91),(R u117 Z2786 117),(R Z4728 u127 127)⟩,⟨⟨(R u4 Z557 4),(R (R Z7237 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u96 Z1643 96),Z3052,Z5084⟩,⟨⟨Z930,(R (R Z7758 u64 64) u128 128),Z930,Z930⟩,(R u111 (R u103 Z2012 103) 111),Z3591,(R Z5556 u107 107)⟩,⟨Z1128,Z2599,(R Z4100 u79 79),(R Z6086 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6322,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1210 96),Z2668,(R Z4228 u112 112)⟩,⟨⟨(R Z328 u79 79),Z6891,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u96 Z1438 96),(R Z2883 u64 64),(R Z4946 u79 79)⟩,⟨⟨(R u14 Z664 14),(R (R Z7460 u64 64) u128 128),(R u14 Z664 14),(R u14 Z664 14)⟩,(R u106 Z1755 106),(R (R (R Z3234 u47 47) u61 61) u64 64),Z5202⟩,⟨⟨(R u68 Z1008 68),(R (R Z7842 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u106 Z2176 106),Z3759,(R Z5690 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6510,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u121 Z1270 121),Z2716,Z4402⟩,⟨⟨(R u68 Z372 68),Z6999,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u62 Z1507 62),(R u121 Z2932 121),(R (R Z5023 u79 79) u107 107)⟩,⟨⟨Z758,(R (R (R Z7563 u64 64) u110 110) u128 128),Z758,Z758⟩,(R u4 Z1837 4),Z3386,(R Z5282 u107 107)⟩,⟨Z1070,(R Z2266 u42 42),Z3860,(R (R Z5842 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6710 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1326,(R u62 (R u53 Z2755 53) 62),(R Z4660 u112 112)⟩,⟨⟨(R Z487 u78 78),Z7085,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1569,(R u121 Z2981 121),(R (R Z5050 u79 79) u127 127)⟩,⟨⟨Z885,(R (R Z7687 u64 64) u128 128),Z885,Z885⟩,Z1939,Z3505,Z5403⟩,⟨Z1115,(R Z2480 u64 64),Z3885,Z5970⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6802 u110 110),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u91 Z1391 91),(R u53 Z2807 53),(R (R Z4912 u79 79) u107 107)⟩,⟨⟨(R u4 Z566 4),(R Z7253 u110 110),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u96 Z1653 96),(R Z3075 u64 64),Z5110⟩,⟨⟨(R u91 Z961 91),(R (R Z7768 u64 64) u128 128),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u103 (R Z2026 u101 101) 103),Z3620,(R Z5569 u112 112)⟩,⟨Z1152,Z2607,(R Z4108 u79 79),Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6342,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1217 96),Z2693,(R Z4250 u127 127)⟩,⟨⟨(R u4 Z340 4),(R Z6913 u110 110),(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R Z1470 u13 13) u61 61),(R Z2906 u128 128),(R (R Z4972 u79 79) u112 112)⟩,⟨⟨(R u14 Z668 14),(R (R Z7478 u64 64) u128 128),(R u14 Z668 14),(R u14 Z668 14)⟩,(R Z1787 u39 39),Z3331,(R Z5226 u107 107)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3775,(R Z5704 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6554 u110 110),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u121 (R u91 Z1277 91) 121),(R u53 Z2725 53),(R Z4480 u107 107)⟩,⟨⟨(R u68 Z379 68),(R (R Z7015 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u14 Z1517 14),(R u121 Z2943 121),(R (R (R Z5028 u79 79) u107 107) u127 127)⟩,⟨⟨(R u14 Z771 14),(R Z7619 u110 110),(R u14 Z771 14),(R u14 Z771 14)⟩,(R u68 Z1853 68),Z3422,Z5300⟩,⟨Z1090,(R (R Z2293 u107 107) u112 112),Z3873,(R (R Z5849 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6727 u110 110),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1336,(R u53 Z2760 53),Z4674⟩,⟨⟨(R Z514 u27 27),Z7118,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u96 (R u91 Z1584 91) 96),(R u57 Z3001 57),Z5057⟩,⟨⟨Z908,(R Z7723 u110 110),Z908,Z908⟩,Z1966,Z3546,Z5409⟩,⟨Z1119,(R u121 (R u117 Z2550 117) 121),(R Z4056 u79 79),Z5998⟩⟩,⟨⟨⟨(R u14 Z248 14),Z6829,(R u14 Z248 14),(R u14 Z248 14)⟩,(R (R Z1415 u27 27) u32 32),(R u53 Z2819 53),(R Z4921 u79 79)⟩,⟨⟨(R u68 Z581 68),(R Z7279 u110 110),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R u96 Z1657 96) u128 128),(R Z3100 u128 128),(R Z5129 u107 107)⟩,⟨⟨(R u4 Z976 4),(R (R Z7790 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2050,Z3644,Z5574⟩,⟨Z1162,Z2613,Z4126,(R (R Z6166 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15448 ok15448)
