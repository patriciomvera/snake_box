import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s40249 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 8117315068041846112270) (lf 90117)) (node (lf 103915728511141) (lf 138547391594550) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140427) (lf 1008918478260371500) (lf 51132727140427) (lf 51132727140427)) (node (lf 9150666052579047833768) (lf 9372063008604333998182) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454317793767374980) (lf 3424597) (lf 8117450179329202356244) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 139646433132551) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 1135006070465806388) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911023) (lf 124807187480602) (lf 16040911023) (lf 16040911023))) (node (node (lf 1252047976952643590) (lf 3539327) (lf 7231916400593078714404) (lf 1252047976952643590)) (node (lf 1531963) (lf 98967589650476) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1144050653250650166) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114357) (lf 107764756799556) (lf 16712114357) (lf 16712114357))) (node (node (lf 88859811084653856798556166) (lf 123156845395975) (lf 8117450199120411656248) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598382910851810972958756) (lf 8855473096552094679118) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1153060609204256988) (lf 6125012663782550487052) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1138823) (lf 3359023) (lf 8117243013746342936596) (lf 1138823)) (node (lf 1433647) (lf 112159112200268) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9298122878036193493036) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 1022431474018287628) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 7305658333195195957270) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 125359358771207) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 1008923976355463220) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 1022425978070679588) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627475) (lf 12483354682) (lf 7231979452087373643814) (lf 12550627475)) (node (lf 855787295844221082) (lf 113261375242286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960373571738) (lf 1144037463137697850) (lf 120960373571738) (lf 120960373571738)) (node (lf 17114800375) (lf 1022431477373730878) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825541157) (lf 927837189676056622) (lf 990900782289879110) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 15435874388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 1117018059967332436) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 17114718399) (lf 6494001588452941152268) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1155205) (lf 3277113) (lf 7010501419716539875348) (lf 1155205)) (node (lf 131403519221903) (lf 1144026464464650316) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139599) (lf 9371756733043346669614) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 1022399588717477908) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 3539307) (lf 8117315074638915878938) (lf 7600842263877932630150)) (node (lf 6936804533563976614036) (lf 1035953267681312868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 9372062981116543303732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 1022438072832983078) (lf 958515) (lf 958515))) (node (node (lf 3422871587) (lf 15301927012) (lf 882808892869345328) (lf 3422871587)) (node (lf 4228341807) (lf 131953475846196) (lf 4228341807) (lf 4228341807)) (node (lf 17114603727) (lf 1117004865827668044) (lf 17114603727) (lf 17114603727)) (node (lf 136905775456441) (lf 140752723689542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3154485291) (lf 918833288956182580) (lf 8560226106682844512324) (lf 3154485291)) (node (lf 5973286981) (lf 16913268860) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 8855464093750886432854) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564758855909600) (lf 8117396131735627300876) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1188989886728814596) (lf 3342661) (lf 846777894947979284) (lf 1188989886728814596)) (node (lf 7583703085) (lf 15033475156) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 9298122879135705120814) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 1022408384944848918) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 3473785) (lf 8117450182627737239578) (lf 14161191059)) (node (lf 1515577) (lf 1117019160351539302) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 123159664312374) (lf 14430134471) (lf 14430134471)) (node (lf 1859763) (lf 855785090914435128) (lf 1859763) (lf 1859763))) (node (node (lf 125906229436579) (lf 17046741118) (lf 1153035865627951152) (lf 125906229436579)) (node (lf 4228325425) (lf 112162668904506) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214430691536) (lf 9150621000632472748108) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9445854496202495295672) (lf 6124985642184786214924) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6862972516324592599178) (lf 1135006071070359604) (lf 1153042464845299792) (lf 6862972516324592599178)) (node (lf 1663051) (lf 139654889193596) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 1080990369439416422) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162383) (lf 8117504218126684389388) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 1153018271159943182) (lf 155655)) (node (lf 130304812916909) (lf 918836587491065914) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1008919577772015660) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007725) (lf 1022395190134030348) (lf 1007725) (lf 1007725))) (node (node (lf 2885787659) (lf 3408215) (lf 1153030366190682132) (lf 2885787659)) (node (lf 3959840803) (lf 1026938371710943318) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906966728) (lf 1008918478797242420) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 1022431474957811738) (lf 1974385) (lf 1974385))) (node (node (lf 117657945956486) (lf 15033475079) (lf 1153018272636338212) (lf 117657945956486)) (node (lf 11585104751532957843482) (lf 113261241024556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454570648) (lf 1008919578711539770) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1135043461982748852) (lf 114361826566224) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 127005338427555) (lf 1080958476085460997) (lf 8117504242315940200504) (lf 127005338427555)) (node (lf 125907840311491) (lf 139651667968076) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 9372062995410194464846) (lf 128108474179749) (lf 128108474179749)) (node (lf 1139544861982818492) (lf 7010456379322219577356) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1204363) (lf 3260721) (lf 6789095454835348815892) (lf 1204363)) (node (lf 26941189316623) (lf 1026932871938015237) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1135030262943416364) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 140752723214348) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3359079) (lf 1153022669743390742) (lf 112711552835723)) (node (lf 103916265447603) (lf 126458870415367) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133264076883) (lf 1026943872423198772) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303419314353) (lf 1044959919126413348) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 221197) (lf 13825531982) (lf 1153035864956862502) (lf 221197)) (node (lf 103916399665325) (lf 126455514972206) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369941) (lf 9372026955618059157562) (lf 8389369941) (lf 8389369941)) (node (lf 16577781975) (lf 140750239850558) (lf 16577781975) (lf 16577781975))) (node (node (lf 7046897705) (lf 123156980342830) (lf 1044956072446328924) (lf 7046897705)) (node (lf 127008023109831) (lf 17046683732) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 1117019159478976596) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002337) (lf 1153012773467504652) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1105927) (lf 3473723) (lf 1153011674492731412) (lf 1105927)) (node (lf 7010555477762724118670) (lf 113258623828046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920480632667160590) (lf 1008908582789791790) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177957) (lf 1022413882368851988) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940559) (lf 3457393) (lf 1153018271965249562) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 1080989263955099748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1080966172666970166) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 103365904982064) (lf 811091) (lf 811091))) (node (node (lf 11476983971) (lf 16107217008) (lf 1044938479454978096) (lf 11476983971)) (node (lf 8523341871) (lf 12482723894) (lf 8523341871) (lf 8523341871)) (node (lf 17114521807) (lf 9298122895628379537484) (lf 17114521807) (lf 17114521807)) (node (lf 136905641238745) (lf 140752723771472) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959775267) (lf 963869285229969460) (lf 8560280149878373056580) (lf 3959775267)) (node (lf 7047159881) (lf 136354743648356) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 8855473100950141190230) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227907) (lf 891816089708183564) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3342663) (lf 7969822183543728963604) (lf 1384583)) (node (lf 132503030849709) (lf 125353386082388) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513254010252525640) (lf 1117015864568119342) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523735143) (lf 1022421579084578838) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013756563) (lf 3375485) (lf 8117540254620284813338) (lf 12013756563)) (node (lf 8120639543) (lf 1144040758250029158) (lf 8120639543) (lf 8120639543)) (node (lf 16577650839) (lf 1144031961552699446) (lf 16577650839) (lf 16577650839)) (node (lf 8389599349) (lf 1022431476971077688) (lf 8389599349) (lf 8389599349))) (node (node (lf 6641602578041397330052) (lf 810742499852582956) (lf 1153049059767681072) (lf 6641602578041397330052)) (node (lf 175926021652528) (lf 15033909306) (lf 175926021652528) (lf 175926021652528)) (node (lf 811075) (lf 9372026965513663807564) (lf 811075) (lf 811075)) (node (lf 2072701) (lf 7010429357724455305228) (lf 2072701) (lf 2072701))) (node (node (lf 26941055082509) (lf 113258623778870) (lf 1153049062720471132) (lf 26941055082509)) (node (lf 5302214667) (lf 9371729710346070769708) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803303) (lf 1135043460572610680) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293455) (lf 8560280119092047478796) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 8117423154432903200782) (lf 286739)) (node (lf 130303739076749) (lf 1035930177802911802) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1035922479140995116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 1022408384273760268) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 3211609) (lf 8560262109091584475156) (lf 10403029131)) (node (lf 12148170899) (lf 1080981567373705302) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906933904) (lf 9298086853637220974644) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111225344864161882050265136) (lf 140752723329050) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563877015) (lf 11543830572) (lf 1153022670682914852) (lf 14563877015)) (node (lf 103916399648939) (lf 125355869110316) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810635) (lf 1008923976758116410) (lf 1810635) (lf 1810635)) (node (lf 8121147479) (lf 120958896332892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1035923583082487942) (lf 1135001673023848492) (lf 8560280143281303289912) (lf 1035923583082487942)) (node (lf 1026930679425286276) (lf 125358150811726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 1035945568885194836) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 1720444884832141374) (lf 8117261023746805940236) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597587) (lf 3424565) (lf 7674539170375017906196) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 1035940073541779532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 9298239971626505338924) (lf 130306960629901) (lf 130306960629901)) (node (lf 1071986468854513834) (lf 124807187382286) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 8117459187627968741398) (lf 7527046280383705464964)) (node (lf 103915996995733) (lf 138553498501125) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995624981) (lf 1135030263480287284) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445818464107210014896) (lf 103365233893414) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 172045) (lf 14362402902) (lf 7010591507102250238000) (lf 172045)) (node (lf 103916332548268) (lf 139649654702126) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980353229) (lf 7896134317226884448332) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 1022435875822960708) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15637749927) (lf 1080959577006932014) (lf 1153035866567475262) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 131955757547606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 1135043453861691476) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751857) (lf 7231916387398939181068) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 581639) (lf 3408193) (lf 6789194534027151147028) (lf 581639)) (node (lf 8781505959783715618958) (lf 1080977169192976462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 9371864819434403758126) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 1022421578950361108) (lf 16980484325) (lf 16980484325))) (node (node (lf 936845489248256140) (lf 3424627) (lf 855787293628678170) (lf 936845489248256140)) (node (lf 34638441930791) (lf 1135032458745249797) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 1144026463994478646) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023669) (lf 1022435874480783408) (lf 2023669) (lf 2023669))) (node (node (lf 55528894308389) (lf 16644087928) (lf 8117423173124600873008) (lf 55528894308389)) (node (lf 69823216672815) (lf 14362001462) (lf 69823216672815) (lf 69823216672815)) (node (lf 17248821469) (lf 1080987069562355788) (lf 17248821469) (lf 17248821469)) (node (lf 141303956185273) (lf 1044959922884509788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11611234467) (lf 123157383012404) (lf 8117540278809540624454) (lf 11611234467)) (node (lf 15638012103) (lf 136354877866086) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 9298239994716249522262) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 140750105968652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3490125) (lf 855787293226024980) (lf 1384581)) (node (lf 132503030833297) (lf 131950321729620) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 9371981913024715604014) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735087) (lf 1022438071759241238) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704687637) (lf 3473789) (lf 1153049058291286042) (lf 5704687637)) (node (lf 136901614280873) (lf 1144050653250650117) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882133) (lf 136354475212854) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566565) (lf 990893079735795768) (lf 8389566565) (lf 8389566565))) (node (node (lf 8412526040113757855876) (lf 918828890909671468) (lf 972880885953790008) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1080977167783460942) (lf 1859779) (lf 1859779)) (node (lf 1711436586065690716) (lf 7969660049559096819724) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 11068532857727317475340) (lf 15033475126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 9150395803058917769260) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 9371981942711529554020) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227927) (lf 6493920524759159963662) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1153035863346249742) (lf 1138821)) (node (lf 8707655931444491223180) (lf 1144016568389681157) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 1144008871808499756) (lf 114912724082885) (lf 114912724082885)) (node (lf 614443) (lf 103363489062924) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3342681) (lf 6125012669280108625942) (lf 11476787339)) (node (lf 1482805) (lf 1144031961552699399) (lf 1482805) (lf 1482805)) (node (lf 5704933443) (lf 1035926877187506228) (lf 5704933443) (lf 5704933443)) (node (lf 141303419363537) (lf 103365099675684) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269787) (lf 12080701492) (lf 846773498109362214) (lf 1269787)) (node (lf 105015911276699) (lf 139649520484396) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728715) (lf 1026943872825851962) (lf 1728715) (lf 1728715)) (node (lf 8523800631) (lf 17181409379) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288670247) (lf 810743599364210734) (lf 972881985733853246) (lf 3288670247)) (node (lf 47834058006599) (lf 139651802185806) (lf 47834058006599) (lf 47834058006599)) (node (lf 65427989127239) (lf 131956428636244) (lf 65427989127239) (lf 65427989127239)) (node (lf 141304358953151) (lf 6789140486433576091660) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 106501) (lf 3408183) (lf 1153006176934510612) (lf 106501)) (node (lf 105015240155303) (lf 1117004866834595916) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 810743594062610478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 1022435872199081998) (lf 7584194637) (lf 7584194637))) (node (node (lf 1215997189164187654) (lf 3359083) (lf 8117306067439661121562) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 139653010202750) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 9371972909123995729972) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818463007429755056) (lf 1022425978204897318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1279072873453092876) (lf 1835143) (lf 8117396151526836600880) (lf 1279072873453092876)) (node (lf 1135011022429913260) (lf 113261777895476) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843407) (lf 9371873843126332932172) (lf 1843407) (lf 1843407)) (node (lf 141303956300009) (lf 1022431477910601798) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416589993) (lf 1144009971790233646) (lf 1153049060707205182) (lf 12416589993)) (node (lf 5436416071) (lf 15302656100) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 1080987070233444438) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 9482770506747171700960) (lf 8560081960708442816524) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1630343) (lf 3547567) (lf 7969786154746709934100) (lf 1630343)) (node (lf 62125695688749) (lf 1144027564110495822) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893197967) (lf 9298086850338686091310) (lf 13893197967) (lf 13893197967)) (node (lf 16980484269) (lf 1022435872601735188) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570256915) (lf 3375481) (lf 7231979445490303877146) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 1144039658134208519) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667287) (lf 1144027563506122806) (lf 16577667287) (lf 16577667287)) (node (lf 2023651) (lf 140749300326448) (lf 2023651) (lf 2023651))) (node (node (lf 88255274414891845003001860) (lf 16912523388) (lf 8117450194722365145136) (lf 88255274414891845003001860)) (node (lf 17047216314) (lf 16107044918) (lf 17047216314) (lf 17047216314)) (node (lf 123709890961617) (lf 8855464088253328293964) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445854497302812360888) (lf 7305550241306580729868) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550791339) (lf 1080962875541815348) (lf 8117540284307098763344) (lf 12550791339)) (node (lf 14564335817) (lf 138554572243056) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 1035953273654001764) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227913) (lf 8117450174931155845132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646737) (lf 3342673) (lf 8117423157731438084116) (lf 1646737)) (node (lf 1080961229026328720) (lf 136348502523988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595473) (lf 9372080992216517935150) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 1022408385213284378) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 3383707) (lf 1153012775078117412) (lf 810731505810817156)) (node (lf 136351858458776) (lf 1144052852743716988) (lf 136351858458776) (lf 136351858458776)) (node (lf 1549304248486494280) (lf 1080990361923141686) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 7852564533) (lf 140752723574840) (lf 7852564533) (lf 7852564533))) (node (node (lf 56628540153895) (lf 94563637493767) (lf 8560145035292481929272) (lf 56628540153895)) (node (lf 1613893) (lf 13690896460) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 9371909873022863589454) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224719069) (lf 6124994649384040972300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 97318390292621) (lf 126452763508790) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663171) (lf 1144008871808253996) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 9372081021903331885156) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162395) (lf 1153003977508569102) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 1153012773601722382) (lf 155653)) (node (lf 97318390243469) (lf 138546787041287) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9150503889449974857772) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 9372081023002843512934) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1138699) (lf 3473749) (lf 8560172037099036901396) (lf 1138699)) (node (lf 3959857203) (lf 139647037456468) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 1144013269854765108) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 1022421579353014298) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044238822162438) (lf 98964972404743) (lf 7969786163542802956324) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 11543167020) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930329) (lf 1144052852273938486) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980549861) (lf 124807724630084) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120682653817520134) (lf 1026915279751708677) (lf 8560172056890246201400) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 9371981930616901648462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 1153060609204256956) (lf 6493947545257412608012) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1204359) (lf 3408175) (lf 1153003977911222292) (lf 1204359)) (node (lf 26941189349415) (lf 963882476215304197) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 9371909854331165917228) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 1022435872064864268) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3424613) (lf 1153012774138593302) (lf 1155085)) (node (lf 11363716797751741530148) (lf 125359359058020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134419) (lf 8412679166894570913844) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 1022431475628900388) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627467) (lf 13691314252) (lf 8117423167627042734118) (lf 12550627467)) (node (lf 855787295844155546) (lf 11677630510) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 9371972912422530613306) (lf 1810525) (lf 1810525)) (node (lf 16712130791) (lf 990896378270679102) (lf 16712130791) (lf 16712130791))) (node (node (lf 7046766629) (lf 95663149137925) (lf 990906279848018000) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 16107044948) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 1135032458745249876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 1153061708850118846) (lf 6789149493632830849036) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1220741) (lf 3359035) (lf 7231862348601457147924) (lf 1220741)) (node (lf 105015105904783) (lf 1144026463994478599) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 837765192095285294) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 1022401787740766228) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190414786694) (lf 3285391) (lf 1153012774407028762) (lf 927837190414786694)) (node (lf 9002857885867424759972) (lf 1080989262411497477) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 9372080995515052818484) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 1044959919260631078) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 15435874309) (lf 936852088397889584) (lf 11208532131)) (node (lf 8523341883) (lf 136351522422836) (lf 8523341883) (lf 8523341883)) (node (lf 1761487) (lf 1135019264605585484) (lf 1761487) (lf 1761487)) (node (lf 136905775325369) (lf 1022435876628267088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3020251171) (lf 927840488210939956) (lf 1153035866970128452) (lf 3020251171)) (node (lf 7047028805) (lf 17047486590) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 9150611998930776129622) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157563659344281824) (lf 8560117989505461846028) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1106053) (lf 3162439) (lf 7010591491709087449108) (lf 1106053)) (node (lf 7583703081) (lf 125351037140997) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 1022418280549646358) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403111059) (lf 3539321) (lf 8117459189826991996954) (lf 10403111059)) (node (lf 3825655861) (lf 1117019160485757030) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 1035945568885194806) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1022421581366280248) (lf 1728691) (lf 1728691))) (node (node (lf 99517413531813) (lf 17046757502) (lf 8117540266714912718896) (lf 99517413531813)) (node (lf 516153) (lf 113262180548666) (lf 516153) (lf 516153)) (node (lf 1859683) (lf 9298194953222417596492) (lf 1859683) (lf 1859683)) (node (lf 1024123) (lf 6493920523659648335884) (lf 1024123) (lf 1024123))) (node (node (lf 1417261) (lf 1144013270325116980) (lf 1153049061915164752) (lf 1417261)) (node (lf 5302231115) (lf 783720898799976492) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 1135033564967960678) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211535) (lf 1153035863212032012) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1153022669206519822) (lf 155659)) (node (lf 130304007577741) (lf 102263507550266) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 963864884029325356) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 1022398488668962828) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3424599) (lf 8117504222524730900500) (lf 1812062219)) (node (lf 3959840787) (lf 1026938369496236039) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 8855355988668131672116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 1022435873004388378) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117657878806662) (lf 138547391594503) (lf 846777896021721124) (lf 117657878806662)) (node (lf 105016045559987) (lf 11543412780) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 9298086856935755857978) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2023543) (lf 124808529936464) (lf 2023543) (lf 2023543))) (node (node (lf 783718705347707014) (lf 1080958477495304236) (lf 1153035866164822072) (lf 783718705347707014)) (node (lf 125907840344261) (lf 13825114190) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 9372081009808703979598) (lf 134705543946405) (lf 134705543946405)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3309873) (lf 846761402273316884) (lf 1335435)) (node (lf 34637904994319) (lf 1026932874152804428) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1144037462198173740) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 1022398488803180558) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 3408231) (lf 855787293360242710) (lf 112711552868493)) (node (lf 101716973740197) (lf 131956428636165) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1035951071677956148) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 140752723410980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 761883) (lf 688133) (lf 1153042462026727462) (lf 761883)) (node (lf 139100906021045) (lf 131953073193006) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369933) (lf 9372062984415078187066) (lf 8389369933) (lf 8389369933)) (node (lf 1144050661371723990) (lf 140752723623998) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11342766245) (lf 123156980359214) (lf 140752253845596) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 15034138710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 1144040757645852756) (lf 135805324288199) (lf 135805324288199)) (node (lf 141304358969585) (lf 6789194529629104635916) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 122887) (lf 3522875) (lf 6494001592850987663380) (lf 122887)) (node (lf 8781505959783715651750) (lf 123159127826510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 9371783754641110941742) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 1022418280415428628) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 3482023) (lf 7010591495007622332442) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1117018060839911524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 1135009369000722486) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 124807187660848) (lf 811059) (lf 811059))) (node (node (lf 12013854883) (lf 16107044871) (lf 140750106263600) (lf 12013854883)) (node (lf 34638576148527) (lf 13690830902) (lf 34638576148527) (lf 34638576148527)) (node (lf 139653010866382) (lf 9371909871923351961676) (lf 139653010866382) (lf 139653010866382)) (node (lf 136905641238713) (lf 1022438076188426328) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959775243) (lf 123157382332421) (lf 1153042464039993412) (lf 3959775243)) (node (lf 13490512069) (lf 138553766936676) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 9150621006130030886998) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260675) (lf 936852085981970444) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3375437) (lf 8117396136133673811988) (lf 1646727)) (node (lf 132503030849705) (lf 126452763508820) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226540220488) (lf 1135030263077634094) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7449927759) (lf 1022424877619511318) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161240211) (lf 3391869) (lf 1153040262198132762) (lf 14161240211)) (node (lf 8120639541) (lf 1135039056419192944) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 125359358771254) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 972878681226281016) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412490009117514285188) (lf 94566925910060) (lf 855787295641944120) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 9298276018015710412876) (lf 811043) (lf 811043)) (node (lf 14020088513050675347548) (lf 7231790286609372577804) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11068262641749675245580) (lf 5637586949) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893214411) (lf 810742494550982700) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 1144050659827368056) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326223) (lf 1153042460281896972) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 1153025967741452302) (lf 548883)) (node (lf 130304812884109) (lf 1080966174076698682) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1080958476085788716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 1022413881831981068) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3227993) (lf 8560280123490093989908) (lf 11476770955)) (node (lf 12550824099) (lf 1117010363385823237) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609772716176) (lf 963869282075836468) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510795824) (lf 1022408385884373028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 11678031918) (lf 140750106165284) (lf 12416393365)) (node (lf 103916399648923) (lf 131952938975276) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 8855401027962940342330) (lf 1810587) (lf 1810587)) (node (lf 8121147447) (lf 124809335242844) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035923583015338118) (lf 1144008871808172037) (lf 1153042463234687032) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 131955220676686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 1080981565829988436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1720444884832075838) (lf 8559982881516640485388) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1597603) (lf 3473717) (lf 7969687075554907602964) (lf 1597603)) (node (lf 97318524510375) (lf 1080976068271767557) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 9372026947921477763116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1022421578547707918) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3228009) (lf 1153030366324899862) (lf 918828891447050372)) (node (lf 103916265447589) (lf 138553498501127) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1144037462735044660) (lf 46734814781461) (lf 46734814781461)) (node (lf 8892402629997261095088) (lf 124807187578918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 761877) (lf 1835013) (lf 7231952435987167510576) (lf 761877)) (node (lf 1135011022429913260) (lf 12080037940) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103322218701) (lf 1008919579919499340) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466164280) (lf 1022438074846249028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879653541) (lf 1080959577141149742) (lf 8117540274411494113342) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 136353804124246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1144050653250650196) (lf 135805189808295) (lf 135805189808295)) (node (lf 141304224751841) (lf 7305703363693911605260) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1171591) (lf 3440961) (lf 846773496901402644) (lf 1171591)) (node (lf 8781505959233624260750) (lf 1080977169327194190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730831) (lf 1008919577906233390) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 1022424877485293588) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 3473779) (lf 891816090647707674) (lf 1204243)) (node (lf 34638441930775) (lf 1135032459349426276) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384979) (lf 123159127375926) (lf 14564384979) (lf 14564384979)) (node (lf 2007267) (lf 990888681689284656) (lf 2007267) (lf 2007267))) (node (node (lf 55528894341157) (lf 16643981319) (lf 8560145030894435418160) (lf 55528894341157)) (node (lf 140200551866543) (lf 1835062) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272273) (lf 1135030265090900044) (lf 15101272273) (lf 15101272273)) (node (lf 141303956054201) (lf 140752253116508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550774955) (lf 1026919680013271092) (lf 8560262136579375169606) (lf 12550774955)) (node (lf 14027399365) (lf 138553901154406) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 9372026971011221946454) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 7231979437793722482700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3457359) (lf 990895282047385620) (lf 1646725)) (node (lf 797232803100295312) (lf 131948912214023) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 9298239972726016966702) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449731119) (lf 1044959918186889238) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516071190675) (lf 3506557) (lf 7010510435711887654948) (lf 99516071190675)) (node (lf 136901614280857) (lf 1144050653720461432) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 138553498501174) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566549) (lf 1022438074040942648) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368103) (lf 927836090164428844) (lf 990895284463304760) (lf 1368103)) (node (lf 13624729795) (lf 138550948364346) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 8855401038958056620110) (lf 1859747) (lf 1859747)) (node (lf 14020088513050675347548) (lf 8117234002149041668108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11068532859376786243596) (lf 15033491510) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198019) (lf 9371756731943835041836) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899561) (lf 9372026978707803340900) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277079) (lf 1153002877996924942) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1153040261392826382) (lf 1204357)) (node (lf 8707709976289488486540) (lf 1144016568860000314) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301387) (lf 1008923975818592300) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 124807187365900) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3318163) (lf 7010456384819777716246) (lf 13624270987)) (node (lf 31339638579237) (lf 1144031962157006934) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933395) (lf 1080962874132299828) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363505) (lf 124807187562532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959644179) (lf 1089590) (lf 8117360117232259432486) (lf 3959644179)) (node (lf 105015911211163) (lf 11677384750) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 1035951072080609338) (lf 1728667) (lf 1728667)) (node (lf 7986798679) (lf 17181728956) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825541159) (lf 95666437537838) (lf 990896384243367998) (lf 3825541159)) (node (lf 56630687948871) (lf 14362001492) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 139653010145364) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249067247) (lf 846766899294666764) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 172037) (lf 3424567) (lf 6493992585651732906004) (lf 172037)) (node (lf 97318524477583) (lf 1135019265209892940) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 810743596075876398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 1022438071222370318) (lf 7584194605) (lf 7584194605))) (node (node (lf 1216014781350232070) (lf 3391851) (lf 1153011674895384602) (lf 1216014781350232070)) (node (lf 134702591025301) (lf 139653010145287) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 8855473082258443518004) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 936839988602601510) (lf 974965) (lf 974965))) (node (node (lf 2617548835) (lf 15301640197) (lf 8560118009296671146032) (lf 2617548835)) (node (lf 138551150149804) (lf 12080283700) (lf 138551150149804) (lf 138551150149804)) (node (lf 2089185) (lf 123158993207372) (lf 2089185) (lf 2089185)) (node (lf 141303956299993) (lf 1022435875957178438) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 15637815465) (lf 1144009971924451374) (lf 7674737355146901635140) (lf 15637815465)) (node (lf 5973286983) (lf 15436873830) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 1135030265761988694) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124410608) (lf 1153018271025725452) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 335877) (lf 3178821) (lf 8117360107336654782484) (lf 335877)) (node (lf 3288719401) (lf 117653516222469) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 9371873826633658515502) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 1022438071625023508) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 3408249) (lf 7674701303260138422298) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1144039658738401380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 131948912214070) (lf 14564384919) (lf 14564384919)) (node (lf 2023635) (lf 140752723509296) (lf 2023635) (lf 2023635))) (node (node (lf 88255274414894044227608580) (lf 16912449543) (lf 1153029268558086192) (lf 88255274414894044227608580)) (node (lf 139650796044462) (lf 16643981366) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345474265) (lf 9150611993433217990732) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445854497302812229816) (lf 1152999579327774732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11745452171) (lf 1116991672560844852) (lf 8560262142076933308496) (lf 11745452171)) (node (lf 15638077641) (lf 139654083887216) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 1080989269927788644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260681) (lf 1153029266142167052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384601) (lf 3162451) (lf 8560145015501272629268) (lf 1384601)) (node (lf 1080961229026295952) (lf 138547391594580) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 837768490630168628) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194287) (lf 1022413882771505178) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966046916740) (lf 3408255) (lf 6789194542823244169252) (lf 98966046916740)) (node (lf 1116994424494424216) (lf 1144052852273938439) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 1135033558256894006) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852433461) (lf 140749837393976) (lf 7852433461) (lf 7852433461))) (node (node (lf 56628003266595) (lf 963864887183458348) (lf 1153025970560024632) (lf 56628003266595)) (node (lf 55530505150531) (lf 117661435084876) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 1026943874168029262) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224719037) (lf 7010438364923710062604) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103915460059301) (lf 131950321729590) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663115) (lf 837764094328520748) (lf 1663115) (lf 1663115)) (node (lf 9150666052579048063144) (lf 9298240003512342544486) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490077) (lf 1153006176531857422) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 8117360104038119899150) (lf 286725)) (node (lf 130304007577765) (lf 139646903238710) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 9298077842039919706156) (lf 51132458688525) (lf 51132458688525)) (node (lf 909421) (lf 9372063014101892137072) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3490133) (lf 1153029266679037972) (lf 1006739467)) (node (lf 3959873587) (lf 123159664312325) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 1008908583192444980) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040714415) (lf 1022424877887946778) (lf 16040714415) (lf 16040714415))) (node (node (lf 83573018345606) (lf 9060139013) (lf 8117360116132747804708) (lf 83573018345606)) (node (lf 11585104751532957909034) (lf 102266124582956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117015867454570696) (lf 1008918479199895610) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549813) (lf 108864268427334) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952419553286) (lf 1026915281966759980) (lf 1153029269094957112) (lf 88859811120685952419553286)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307766132933) (lf 9372026966613175435342) (lf 130307766132933) (lf 130307766132933)) (node (lf 1153060609204125884) (lf 6789095450437302304780) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1335431) (lf 3440943) (lf 6125012668180596998164) (lf 1335431)) (node (lf 26941189349391) (lf 963882479503720524) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 1080987067414872108) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 1022438071088152588) (lf 1958115) (lf 1958115))) (node (node (lf 5167751181) (lf 3457381) (lf 846773497035620374) (lf 5167751181)) (node (lf 11363716797751741530132) (lf 126458870415365) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728707) (lf 8855401024664405458996) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 1022435873675477028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 102264984453258) (lf 13825064965) (lf 1153025969352065062) (lf 102264984453258)) (node (lf 846779546229620890) (lf 117659421818926) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718556749) (lf 9298194943326812946490) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712130775) (lf 1022438074443595838) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825606697) (lf 95666437783598) (lf 990910677894529112) (lf 3825606697)) (node (lf 118211393167559) (lf 16643981396) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726957799) (lf 1144039658134208596) (lf 135805726957799) (lf 135805726957799)) (node (lf 141304359002361) (lf 7010510422517748121612) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1351813) (lf 3391803) (lf 8117306064141126238228) (lf 1351813)) (node (lf 105015105872015) (lf 1144026464598868044) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551622) (lf 123156979695662) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389500973) (lf 1022407285298987028) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 3375473) (lf 6789194537325686030362) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 1080989263820882020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 102260219002934) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 140752723427366) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 15436128358) (lf 972880885416919088) (lf 11476967587)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 2089175) (lf 1144026463994544204) (lf 2089175) (lf 2089175)) (node (lf 141303956283609) (lf 1022438075651555408) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959791659) (lf 98961684070405) (lf 8117540277710028996676) (lf 3959791659)) (node (lf 5973352521) (lf 126459138850916) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 9298185951520720978006) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162371) (lf 1153022669072302092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3227975) (lf 7231952420594004721684) (lf 1187975)) (node (lf 11216124826914795126824) (lf 125353251864660) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62127843434573) (lf 1026943872020545582) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 103364160151574) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3187075) (lf 8117504225823265783834) (lf 12013723795)) (node (lf 66524279136309) (lf 1135033558861054054) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650887) (lf 1117010363385823286) (lf 16577650887) (lf 16577650887)) (node (lf 1108019663920054450) (lf 1022424879901212728) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 125905692598437) (lf 783720902088310828) (lf 1153040263674527792) (lf 125905692598437)) (node (lf 516145) (lf 12482936890) (lf 516145) (lf 516145)) (node (lf 827491) (lf 9371981929517390020684) (lf 827491) (lf 827491)) (node (lf 1040507) (lf 6789068428839538032652) (lf 1040507) (lf 1040507))) (node (node (lf 26941055131685) (lf 102263507337270) (lf 8560280160873489334360) (lf 26941055131685)) (node (lf 5167996995) (lf 1008901985585709100) (lf 5167996995) (lf 5167996995)) (node (lf 132506789404901) (lf 1144040764222718054) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244303) (lf 8117540246923703418892) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 990895281644732430) (lf 286731)) (node (lf 103915460010125) (lf 1026922976333217797) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 123156845723692) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 1022401787203895308) (lf 892971) (lf 892971))) (node (node (lf 5033287691) (lf 3473751) (lf 1153035863748902932) (lf 5033287691)) (node (lf 12550840499) (lf 1026938371845161046) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 9371864822732938641460) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 1022438072027676698) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 139646903238663) (lf 7231952429390097743908) (lf 10268893333)) (node (lf 105016045559979) (lf 117659287601196) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454455960) (lf 1080966172667183162) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 118759873077336) (lf 8523817079) (lf 8523817079))) (node (node (lf 8486285992611741450374) (lf 1116987274514333740) (lf 8117540271112959230008) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 117661569302606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 123159664312404) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 1720444884832141422) (lf 7674539165976971395084) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7010456383720266088468) (lf 1597579)) (node (lf 34637770711055) (lf 1026932874287022156) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 9371972904725949218860) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 1022401787338113038) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3424615) (lf 990895282181603350) (lf 774698310208405636)) (node (lf 101716973740181) (lf 131956428636167) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 1080987067951743028) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419117745) (lf 1022413883576811558) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812111373) (lf 1106004) (lf 1153049059096592422) (lf 1812111373)) (node (lf 139100906021037) (lf 136351119769646) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305037) (lf 9372080998813587701818) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 1022425980218163268) (lf 2039929) (lf 2039929))) (node (node (lf 11879653543) (lf 1026916381478387758) (lf 1153029269497610302) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 125358687682646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288167) (lf 1117024657037197396) (lf 135805324288167) (lf 135805324288167)) (node (lf 141304358969569) (lf 846773496364531724) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 188423) (lf 3350935) (lf 6789149498030877360148) (lf 188423)) (node (lf 8781442908838841073806) (lf 1026933971449659397) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 7600977388355065577518) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 103364025933844) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 3359091) (lf 8117396139432208695322) (lf 14026940557)) (node (lf 31339772796967) (lf 1117018059967332359) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1144016568389681206) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 1022421580829409328) (lf 679987) (lf 679987))) (node (node (lf 8338730055520019054755) (lf 16107233392) (lf 7231979457584931782704) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 13825065014) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305049) (lf 1026943874033811532) (lf 15101305049) (lf 15101305049)) (node (lf 136905641107641) (lf 1044959922616074328) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 90067113590792198824411146) (lf 123157382996020) (lf 1153049061109858372) (lf 90067113590792198824411146)) (node (lf 14027399367) (lf 139653278580836) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 9298194958719975735382) (lf 66527500755017) (lf 66527500755017)) (node (lf 3416479) (lf 972880883000999948) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3440973) (lf 8560117993903508357140) (lf 1187973)) (node (lf 132503030849681) (lf 126452897726548) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513271052884099144) (lf 1144037462332391470) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7449927727) (lf 1022425977131155478) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 8560280126788628873242) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 1144046255673950320) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 126458870415414) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131093) (lf 1022435875017654328) (lf 8121131093) (lf 8121131093))) (node (node (lf 8412526037914533249156) (lf 837764097616855084) (lf 882808893406216248) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 9372062994310682837068) (lf 1876195) (lf 1876195)) (node (lf 1711436586065756268) (lf 7305577262904345001996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11068532859376786292772) (lf 8926167094) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980291) (lf 810742496564248620) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 1144052858850623612) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162391) (lf 1153049057351761932) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 1153029266276384782) (lf 548899)) (node (lf 6936768500368374268044) (lf 1116994971095728186) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 1116987273641623596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811051) (lf 828739303894351884) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 3277145) (lf 1153042460818767892) (lf 13624254603)) (node (lf 12550824083) (lf 1135024762163740677) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 123157382594612) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1022413883442593828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 11678048302) (lf 1153025969217847332) (lf 14563877013)) (node (lf 103916399583387) (lf 136350985551916) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832787611) (lf 9298122885732774887482) (lf 14832787611) (lf 14832787611)) (node (lf 8523800679) (lf 127555966140515) (lf 8523800679) (lf 8523800679))) (node (node (lf 1384489) (lf 1144008872278605868) (lf 882809993186279486) (lf 1384489)) (node (lf 1026932878649892996) (lf 136353267253326) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 1117010363385823316) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 14093884496544902529086) (lf 1153006176397639692) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 8117261028144852451348) (lf 7158066364012550996100)) (node (lf 105015240155307) (lf 1080976069681348684) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 9372062976718496792620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 1022424877082640398) (lf 7584194661) (lf 7584194661))) (node (node (lf 918828891648401540) (lf 3309929) (lf 1153035863883120662) (lf 918828891648401540)) (node (lf 103916265447573) (lf 138553498591356) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 8855464075059188760628) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818464107209818288) (lf 1022421580158320678) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 761869) (lf 1835141) (lf 7674674293757002055728) (lf 761869)) (node (lf 138551150198964) (lf 102266661453876) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553499295948) (lf 8855365009061525962828) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543863466033208) (lf 1044959921273897028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416524453) (lf 1116988374025961518) (lf 1153040264614051902) (lf 12416524453)) (node (lf 1646665) (lf 138552827412566) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1144052852273938516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224686305) (lf 7969786150348663422988) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1237127) (lf 3473729) (lf 7010555462912068419604) (lf 1237127)) (node (lf 1450033) (lf 1135020364721520718) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 8855364992568851546158) (lf 14027448463) (lf 14027448463)) (node (lf 15906676909) (lf 1022425976996937748) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 3539315) (lf 990895282450038810) (lf 1543675923)) (node (lf 31339772698647) (lf 1135032459483644004) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1026933971449659446) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 1022438073504071728) (lf 2007251) (lf 2007251))) (node (node (lf 88253503491431971867082756) (lf 16644104312) (lf 1153025970023153712) (lf 88253503491431971867082756)) (node (lf 12819316910) (lf 15301640246) (lf 12819316910) (lf 12819316910)) (node (lf 17248821465) (lf 1144037464345657420) (lf 17248821465) (lf 17248821465)) (node (lf 136904835801273) (lf 140752723869788) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11611234443) (lf 1026919677798285319) (lf 1153042464174211142) (lf 11611234443)) (node (lf 14564270277) (lf 139653412798566) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227497) (lf 9372062999808240975958) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178761) (lf 8117423153333391573004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253521) (lf 3244369) (lf 1044938477575929876) (lf 1253521)) (node (lf 1080961229026328744) (lf 136348368306260) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595529) (lf 9372026949020989390894) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 140752723296278) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 3539325) (lf 7674593222366639472676) (lf 810731505810817156)) (node (lf 101716906541208) (lf 1144050653250650119) (lf 101716906541208) (lf 101716906541208)) (node (lf 1549287205854937160) (lf 139653010145334) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 8389566517) (lf 1044959920468590648) (lf 8389566517) (lf 8389566517))) (node (node (lf 30239724216359) (lf 94563637493765) (lf 140750106329144) (lf 30239724216359)) (node (lf 14161600707) (lf 139650460008506) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 9150548944137946316878) (lf 1876069) (lf 1876069)) (node (lf 1711436585663037532) (lf 8559955859918876213260) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 97318390292645) (lf 125351036895237) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 94563637575724) (lf 1695947) (lf 1695947)) (node (lf 136905372803273) (lf 9298276031209849946212) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293463) (lf 7305586271203111387150) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 1153042460416114702) (lf 1335429)) (node (lf 8707709974640019669132) (lf 927853682484691020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 8412679162496524402732) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1022424876948422668) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3514795) (lf 8117261029244364079126) (lf 11476885643)) (node (lf 31339638579221) (lf 125359358771205) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470386349580669698066) (lf 1116991671688134708) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 132507191877809) (lf 1022421580024102948) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644171) (lf 1105974) (lf 8560081975002093977638) (lf 3959644171)) (node (lf 102816351084699) (lf 102266258800686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 1080987068354396218) (lf 1663131) (lf 1663131)) (node (lf 7986798647) (lf 1022424880303865918) (lf 7986798647) (lf 7986798647))) (node (node (lf 7046766631) (lf 837765197128482862) (lf 140750240579646) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1835092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 1035953265466703956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249067199) (lf 8117306059743079727116) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 303109) (lf 3473719) (lf 6789140490831622602772) (lf 303109)) (node (lf 105015240155279) (lf 1135019265344110668) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1008905284254859310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 1044959917650018318) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 3457387) (lf 6789149501329412243482) (lf 783705509597364358)) (node (lf 103915996881045) (lf 139653010219134) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 9371981916323250487348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 1022431475763118118) (lf 958563) (lf 958563))) (node (node (lf 2885984291) (lf 15301910628) (lf 1153022671488221232) (lf 2885984291)) (node (lf 1564735) (lf 15033860148) (lf 1564735) (lf 1564735)) (node (lf 15101255887) (lf 1026932871938080844) (lf 15101255887) (lf 15101255887)) (node (lf 141303956299961) (lf 1022438074980466758) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15637881001) (lf 98964972421172) (lf 8117459212916736180292) (lf 15637881001)) (node (lf 7047028807) (lf 16107962480) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 1144037465016746070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410592) (lf 846777894411108364) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 598021) (lf 3195205) (lf 8560081965106489327636) (lf 598021)) (node (lf 7583703087) (lf 117656670355540) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 1144009971320127534) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007367613317292) (lf 1044959918052671508) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403094675) (lf 3424633) (lf 8117423161029972967450) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 1080990363332509798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 136347495596086) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 103366441852984) (lf 2023603) (lf 2023603))) (node (node (lf 125905424130211) (lf 16912539772) (lf 8117459201921619902512) (lf 125905424130211)) (node (lf 17047216302) (lf 16912449590) (lf 17047216302) (lf 17047216302)) (node (lf 141302345474257) (lf 9371972922318135263308) (lf 141302345474257) (lf 141302345474257)) (node (lf 9187586568371679461560) (lf 5682263784414951669772) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550758563) (lf 1116991671687872519) (lf 1153040265822011472) (lf 12550758563)) (node (lf 15638143177) (lf 138555109113976) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 1135032465456332900) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 8117459182130410602508) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646745) (lf 3375445) (lf 1153025968144105492) (lf 1646745)) (node (lf 1080961228892078224) (lf 139646433132549) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579145) (lf 123157382348852) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 1022418280818081818) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966248267908) (lf 3441023) (lf 846773497975144484) (lf 98966248267908)) (node (lf 136351858360472) (lf 1144052852877934716) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 1144040757645852726) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980582645) (lf 104466221916222) (lf 16980582645) (lf 16980582645))) (node (node (lf 56628540203047) (lf 123156845395973) (lf 7674728341350577111096) (lf 56628540203047)) (node (lf 55531042021443) (lf 15034056780) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 1035951073422786638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224653501) (lf 8117243009348296425484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119232770189) (lf 136348368306230) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1008908582655574060) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 9372026979807314968678) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522845) (lf 1153011674090078222) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 8560081961807954444302) (lf 548869)) (node (lf 103915728511117) (lf 139647037456438) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 9371864818334892130348) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 9372081028500401651824) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3359063) (lf 8117459186528457113620) (lf 1812045835)) (node (lf 3691405347) (lf 123159664312327) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353681) (lf 9371783757939645825076) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762097385646) (lf 1022425977399590938) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 963853893275631750) (lf 102263507337223) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 11585104751532957909018) (lf 112161729380396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008925627905540248) (lf 9150503897146556252218) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 124807858847814) (lf 16443547829) (lf 16443547829))) (node (node (lf 127005338443943) (lf 1035922481221517356) (lf 1153030368606601272) (lf 127005338443943)) (node (lf 125907571876035) (lf 138552156323916) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644037) (lf 9298276019115222040654) (lf 134705812644037) (lf 134705812644037)) (node (lf 1153060608667254972) (lf 846761401736445964) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 1597575) (lf 3457327) (lf 6493947549655459119124) (lf 1597575)) (node (lf 34637904994343) (lf 123158993608780) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1117015864433901612) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 1044959917515800588) (lf 1958091) (lf 1958091))) (node (node (lf 112709673787531) (lf 3506533) (lf 1153018271696814102) (lf 112709673787531)) (node (lf 11363716796102272647188) (lf 126458870669414) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728659) (lf 9371909858729212428340) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 1022438072698765348) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 221205) (lf 13825064967) (lf 7674728331454972461094) (lf 221205)) (node (lf 855786745484361882) (lf 15033810990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 9298239979323086733370) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 1044959920871243838) (lf 17114783975) (lf 17114783975))) (node (node (lf 7046832169) (lf 963865986695086126) (lf 140751985410136) (lf 7046832169)) (node (lf 127007486173379) (lf 16912449620) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 1080990361923141716) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002353) (lf 8117315066942334484492) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1613957) (lf 3440955) (lf 8560027921910960783380) (lf 1613957)) (node (lf 131404458746023) (lf 113255335444485) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364581849158054887438) (lf 1144009971319881774) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 1022408384810631188) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456911) (lf 3408241) (lf 8117360110635189665818) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 1080989262411497479) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 123157785034806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 1022418282294476848) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 15436144742) (lf 990895283926433840) (lf 12013838499)) (node (lf 8523341879) (lf 139650057355316) (lf 8523341879) (lf 8523341879)) (node (lf 2089167) (lf 1008923977966075980) (lf 2089167) (lf 2089167)) (node (lf 141303956283577) (lf 1044959922079203408) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959808043) (lf 98964972666932) (lf 8560262135479863541828) (lf 3959808043)) (node (lf 7047094345) (lf 131956697071716) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 9371972927815693402198) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195139) (lf 855787292689154060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3260743) (lf 7674674278363839266836) (lf 1253511)) (node (lf 97318524526737) (lf 125351037140999) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434569) (lf 1080987067549089838) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210991) (lf 124807187447830) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3219847) (lf 1153035864151556122) (lf 14161207443)) (node (lf 3825655849) (lf 1144040758115811430) (lf 3825655849) (lf 3825655849)) (node (lf 14430036119) (lf 1135024762163740726) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 1022425979412856888) (lf 2007157) (lf 2007157))) (node (node (lf 125906229502117) (lf 783720902222528556) (lf 1153042462697816112) (lf 125906229502117)) (node (lf 466993) (lf 117660227125306) (lf 466993) (lf 466993)) (node (lf 843875) (lf 9150666036628746534988) (lf 843875) (lf 843875)) (node (lf 1007675) (lf 846758103201513484) (lf 1007675) (lf 1007675))) (node (node (lf 24741897609229) (lf 112159112134710) (lf 1153042465382170712) (lf 24741897609229)) (node (lf 5167996939) (lf 9297942734051098345516) (lf 5167996939) (lf 5167996939)) (node (lf 136904835916005) (lf 1144046261780856944) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260687) (lf 1153040261258608652) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 140750105985038) (lf 548875)) (node (lf 130304812884133) (lf 1026922978548154426) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1026915279752036396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 1022407284762116108) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3178841) (lf 8117540251321749930004) (lf 9597722763)) (node (lf 12148170915) (lf 1035945571099918422) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966672) (lf 1008919578308886580) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 1044959918455324698) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 11543814188) (lf 8117396144929766834212) (lf 12416393367)) (node (lf 105016045559963) (lf 15033794604) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810643) (lf 1116994970223018042) (lf 1810643) (lf 1810643)) (node (lf 8121147495) (lf 124809066807384) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035920284480454790) (lf 1135001672419213317) (lf 1153040264211398712) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 15034073166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 1026938369496236116) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 14093884496544902529086) (lf 7969687071156861091852) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3391797) (lf 7305604288900155785236) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 1035940073407561804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 9371981911925203976236) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 103363623280654) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3457383) (lf 1153025968278323222) (lf 918813498284261508)) (node (lf 103915996995749) (lf 136354475319416) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995625029) (lf 1117015864970772532) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445818464107210014928) (lf 1022418281623388198) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6241345557) (lf 14362386518) (lf 846777896827027504) (lf 6241345557)) (node (lf 139100905971885) (lf 138550143057966) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386013) (lf 927853679062138956) (lf 16980386013) (lf 16980386013)) (node (lf 66527500640313) (lf 1022431477776384068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416524455) (lf 1035923580733145134) (lf 8117504245614475083838) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 126458199326806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1144046255204073556) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358904033) (lf 7010555458514021908492) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 319495) (lf 3375425) (lf 1153012774004375572) (lf 319495)) (node (lf 8781505959783715651726) (lf 1026933973664432206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448519) (lf 1008918478394589230) (lf 14027448519) (lf 14027448519)) (node (lf 16175177901) (lf 124807187431444) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 3391859) (lf 1153022670011826202) (lf 14027202705)) (node (lf 31339772796951) (lf 1117018060974129252) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 123158993141814) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 111830139851395718072385586) (lf 1022424879364341808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 16643981317) (lf 7674701315354766327856) (lf 1351717)) (node (lf 69823216705583) (lf 688182) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305041) (lf 1035951073288568908) (lf 15101305041) (lf 15101305041)) (node (lf 141303956185305) (lf 140752723837016) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11745468587) (lf 123157382332423) (lf 8560226107782356140102) (lf 11745468587)) (node (lf 14564270279) (lf 131956831289446) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 9371981935014948159574) (lf 66527500754985) (lf 66527500754985)) (node (lf 3449251) (lf 990895281510514700) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253509) (lf 3457357) (lf 1153022669609173012) (lf 1253509)) (node (lf 132503030833321) (lf 131948912214021) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271052884082760) (lf 9371972905825460846638) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8523735119) (lf 1022431474689376278) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 3441021) (lf 1153042461221421082) (lf 1220629)) (node (lf 11511308765289750364200) (lf 1135043454465704056) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1777753) (lf 131956428636214) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 972878682836893752) (lf 8121131061) (lf 8121131061))) (node (node (lf 8412526040113556504708) (lf 918828887084204037) (lf 936852088934760504) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 9372081008709192351820) (lf 1892579) (lf 1892579)) (node (lf 1711436586065756252) (lf 7674512144379207122956) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 11068532859376786292748) (lf 117656670355510) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679563) (lf 1008905284120641580) (lf 1679563) (lf 1679563)) (node (lf 136905372803301) (lf 9298194966416557129828) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211543) (lf 5682263785514463297550) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 1153030365788028942) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 1135009369605242938) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 1135001672419541036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007659) (lf 1022418279878557708) (lf 1007659) (lf 1007659))) (node (node (lf 10403045515) (lf 3293529) (lf 1153049057888632852) (lf 10403045515)) (node (lf 837768498751226002) (lf 1135024762768031830) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839167571) (lf 1026919677798547508) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1022418281489170468) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139161) (lf 12080685108) (lf 7674728330355460833316) (lf 14564139161)) (node (lf 105015911276715) (lf 138550008840236) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832722075) (lf 9371909862027747311674) (lf 14832722075) (lf 14832722075)) (node (lf 8523800663) (lf 127558584074344) (lf 8523800663) (lf 8523800663))) (node (node (lf 2751782949) (lf 1144008872412823596) (lf 936853188714823742) (lf 2751782949)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 125359358771284) (lf 1892455) (lf 1892455)) (node (lf 17249067255) (lf 6493992581253686394892) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1089541) (lf 3359031) (lf 8559982885914686996500) (lf 1089541)) (node (lf 97318524510351) (lf 1117004866700378188) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 9372080991117006307372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 936826794463068174) (lf 8389533805) (lf 8389533805))) (node (node (lf 1171471) (lf 3342697) (lf 6789140494130157486106) (lf 1171471)) (node (lf 101716973625493) (lf 139653010145285) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 9150611980239078457396) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818464106941382832) (lf 1022424878693253158) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 6241296397) (lf 1835015) (lf 7969822198936891752496) (lf 6241296397)) (node (lf 138551150198956) (lf 112162266251316) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843415) (lf 9150512914241415659596) (lf 1843415) (lf 1843415)) (node (lf 13872496542763149099064) (lf 140752723673156) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15637749925) (lf 1135002772535476270) (lf 1153042463637340222) (lf 15637749925)) (node (lf 4899528773) (lf 139652339056726) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1026943874704900182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250849) (lf 8117360102938608271372) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1368199) (lf 3522881) (lf 7231916391796985692180) (lf 1368199)) (node (lf 3288719405) (lf 1144027563506122759) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 9150512897748741242926) (lf 13893198023) (lf 13893198023)) (node (lf 16980484301) (lf 1022431474555158548) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 3252619) (lf 140750106083354) (lf 1812127763)) (node (lf 34638307581975) (lf 1144039658604183652) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 1135020364117164086) (lf 14564384967) (lf 14564384967)) (node (lf 2007219) (lf 1044959919931719728) (lf 2007219) (lf 2007219))) (node (node (lf 88255274378863047984037892) (lf 16912449541) (lf 7674728336952530599984) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 15435874358) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248821457) (lf 8486529206778466173004) (lf 17248821457) (lf 17248821457)) (node (lf 9445854497302812360920) (lf 140753059471464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11745452195) (lf 1035926879268028468) (lf 1153049061244076102) (lf 11745452195)) (node (lf 15638012101) (lf 136355548954736) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 9372081014206750490710) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211529) (lf 1153025967607234572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384593) (lf 3293521) (lf 140750106034196) (lf 1384593)) (node (lf 8855234388183685070992) (lf 136347495596039) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353743) (lf 9372062977818008420398) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 1022407285701640218) (lf 17114734831) (lf 17114734831))) (node (node (lf 83572884127876) (lf 3359103) (lf 8560036937906308562980) (lf 83572884127876)) (node (lf 136351858458792) (lf 1144052852273938437) (lf 136351858458792) (lf 136351858458792)) (node (lf 1549304248486510664) (lf 1144039658134208566) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7852564565) (lf 140749837197368) (lf 7852564565) (lf 7852564565))) (node (node (lf 56628003282983) (lf 94566926155820) (lf 8117423177522647384120) (lf 56628003282983)) (node (lf 8338874188302428700867) (lf 113263388508236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328477483045) (lf 9298122896727891165262) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304224719085) (lf 1153002877862707212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103915728511147) (lf 125353251864630) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 123156845477932) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 9372063007504822370404) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326231) (lf 8117243010447808053262) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 1153049057485979662) (lf 1597573)) (node (lf 8707709976289488437388) (lf 112155823800325) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 8855401020266358947884) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1022425976460066828) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 3375461) (lf 1153006177068728342) (lf 13624369291)) (node (lf 29140480991253) (lf 125359359041636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761491) (lf 1144013269855010868) (lf 1761491) (lf 1761491)) (node (lf 132507057856721) (lf 1022424878559035428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1270046982567772170) (lf 12483338298) (lf 7010591501604692099110) (lf 1270046982567772170)) (node (lf 855787295844221098) (lf 112161863598126) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14161633435) (lf 1135030263882940474) (lf 14161633435) (lf 14161633435)) (node (lf 7986667575) (lf 1022425979815510078) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288670245) (lf 918829990421299246) (lf 140750643232836) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 15301640276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1080989262411497556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17114783935) (lf 1153011673955860492) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 565253) (lf 3178809) (lf 846766899831537684) (lf 565253)) (node (lf 131404458762415) (lf 1144026463994478597) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 8855247898978539700270) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 140752723230734) (lf 7315693645) (lf 7315693645))) (node (node (lf 927820697673220230) (lf 3506539) (lf 7010510430214329516058) (lf 927820697673220230)) (node (lf 134702859460757) (lf 1035953267547095140) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 9372026952319524274228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958547) (lf 1022435873809694758) (lf 958547) (lf 958547))) (node (node (lf 3422855203) (lf 15301640199) (lf 855787295105073200) (lf 3422855203)) (node (lf 4228341815) (lf 125356405981236) (lf 4228341815) (lf 4228341815)) (node (lf 17114603735) (lf 1035940071327039564) (lf 17114603735) (lf 17114603735)) (node (lf 136905775456473) (lf 1044959921408114758) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400875) (lf 837768495663366196) (lf 7969930296323065118788) (lf 1400875)) (node (lf 5436416069) (lf 16644833400) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 8486529212276024311894) (lf 1908841) (lf 1908841)) (node (lf 1157564759124345056) (lf 7231952416195958210572) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598057) (lf 3293509) (lf 1153018271562596372) (lf 598057)) (node (lf 3288703017) (lf 117656804573268) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 1008923975952810030) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 140752723279892) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3449251) (lf 1153025968546758682) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1080990363466727526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 139646433132598) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 124807187726392) (lf 1859795) (lf 1859795))) (node (node (lf 99517413499043) (lf 17046683653) (lf 1153030368069730352) (lf 99517413499043)) (node (lf 139650796044462) (lf 17046683702) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441489) (lf 8855473095452583051340) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445854497302006923448) (lf 6051198665889813790732) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12550758539) (lf 1135006070465789957) (lf 8560280156475442823248) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 139654620758136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1144039664711090276) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326217) (lf 1153030365653811212) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646761) (lf 3391829) (lf 7674728321559367811092) (lf 1646761)) (node (lf 1466419) (lf 139646903238740) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1080962874132054068) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911055) (lf 103364428587034) (lf 16040911055) (lf 16040911055))) (node (node (lf 1252030384766599174) (lf 3473791) (lf 7010555471708161441828) (lf 1252030384766599174)) (node (lf 1116994424494424216) (lf 95669054717996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 1144046255204073526) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114405) (lf 124807321976894) (lf 16712114405) (lf 16712114405))) (node (node (lf 88858040197222780681601030) (lf 123156846125100) (lf 7969876246530466807864) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 125358016593996) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1144037464479875150) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224522429) (lf 1153003977374351372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103915460059277) (lf 138546787041285) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 9371783753541599313964) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 9298276032309361573990) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178789) (lf 7674593210272011567118) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p40249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e44218304a6eb010402286b126e718a410c4f6b808601040238f750af23daa81fc043008a03c419d903ea6e319d42db536f891e213a9b6c1c1045d4dae2b686ff0bde16329b4c8cb11491f6646b87d900c14d9e236933fa67e01829a3c061268e05529b2c8a311be23ba9b1c23903194d8644787ed91ca1fb29afc5030101233e47688cf0d9d4d761e084f8a6b703540805359822204129abc48701014d5616d88fd1077237c41d535391be2344367482f91da20ba3f0c8e50fc1332e1a1834719951e5638a866909da0e5c3ca92b50b394d464578848a5231c6c26792910b394d3e1ec8756a69b0de425e534b953e2a8c040534980c2055c9a3c8010fad4d1627c87db80c21f6c44a5343856a0cd29a0c06108de4cfe99f87d891270f1427c846f11264cfe46b88749007235c401533d95ae2b6c040533b819202028fad1f506d14ce608b8080a66f09a433d824ea66b127c1ba83aa83a34c342908631094e12940ea81d100694b3e34192cea6671c9c33e87a2a6631d9c1a692dc9117237c445532f822e06e4996c0cf01014cae42c884aa65320f4457c8cb115d4a363b3834d25194c9e1d485b4a64b23dc42193238eca1e3c3638304a64323a498fc8f911ee1e3298ec48f11d14c6e3b3833f25194c6603f827ca62f0e6c7a053158f061b5c18f5313a56618c294ec63b25394af61a986830c6214741fd83f9257a0c9a949c56725254c4638a86690f194c3e06380bea57b0a4c95e530d8c561b7c290530b87361672984c5c10d1d4c1e3bf8520a60b04ac099902ca60706e417f5301814a0e0420a52ff8ce21e4a97ec3d701014b0e8f6832523de0a4c96152fb8c961f023fcc8e50ff14be63ed8060a3db18bc0ee81df23d91f4e3e98814a5ef193435752f5825207ba979c6630f1922f645e861a87ef0fd41fb52f18ec61c5c3c852ef894a00d23e6c7cd11d54bb62328692a5d71bc4974c7d311d21db2973c1d90c611e4e3b28792a5cb077c0918324a5c719bc3c952e191d623b442852df8cf2498296ec7190f214b6e071810a8a13198c282c7190f1909e6282807d0a1109d613c807704e94b66321876aa5af19c43b2871906a21e3a1fbc6790c610fce1fb83f300691dae3b2876b25ab4a5c969c7650e2a19a43c745a38ace168a968c56f0cfe0ea439485bc8eeb190c3798774a59f0d4c3d152cd836206ac2c752cb8ade15cc0c648b98fa622e430d48bb8c3608bc45d88ed10454b263b992c78c3623a447c88b8a5870a541fd92c2a58b027c09092c387f200d2960c3f107da00d295fc32d0cb2085a95ec29500694aee11c827aa573098434752b78b82167a95ac8ad11f94ace2b8857300694ac638b878ca55f23c4437c8cb10dd4ab629986570f0d104e31d846507c6029420952ab8d1e4aa647588ed118d4a9e8f988c4a54b18ec94a868f104223e446252a38cb64982950c663253f1d943c7529d84c21a4a94dc56d0e0619442c752998ada19549305297a50e23da942c76503824a12412c825115b237c45652958382096411742f985f2186a949c39b0b454a4645788cb11194a3e065827aa50b0d2412b8795250a08ba946c28506094a2e24b84cea513189430e92888f1b1d943c652898e06163a943c8f911d1209e4658826a50b209c46588fea507062c340818ea503015c0c5868124651f6e46187daa4ff0db41d642cb808a06ac0a1816c85830b0436b82caa4fb015c0d68239031549ee39e82fc815b010410380aca4f3038406f86e4a4ef0a3418f52758cf602d4056864d012a076c318527380861c0407e527189a61364372526f8086044c040524b8b5e0f44925526d8ade16c4318526b828605aa934c05906e60fac1d552678ada15c41c75265835a06ac10b445788ae0dcc1d551eba3d6498c1d883af089e0db4219526387960f3421951eb88ae47aa930c1d30c61497e08b83dd24b549761f58630a497015c925525b80ae06bc04040f581ba03d292cc3550d060d6292bc1250636495628e8630a4a7037408980f4a4a348d4057924f839e196c926c3ef0c61492e0c78033075d139627284e10dc949263538492a48f01641e88080a48b081c13e5243841a48d2920c2fd05ea1c04164523f85660bd291ec0dd056e03d291dd235015e48e632d8216a46f0c3c0925235808202b2400c8e7100148ce0d580570286063a431c8e510c548c60a987cea45f19443818782a45b0f6c040522b8de61d9438b84972453181c3b9922791d21f4c42188cd060a185436746078c0e18343678305244b234446f884690db036c07d47cf8a4e0e0437b80a50aca160c45187cf103221b490392238c321052910c0750a0d123e47c88428913122403c848ea40f191c90352038aca1be43209202a43f0a34164521d8ada163290dc6230f1148663f888d70fc9485e1f78520a42b195c1f7878924271b54290485781e240fa3e8c7d110ad48461ea8756a41f1dc43068304a41b0e2401a520b8dea19143b6520991f621164768844a40f02940f8520585060c12901c1530b0548061eb860085f323b445d42f785f201ec17b51ff8dd2190c3b651fd8526063a8fdc6ef05d61cd28fcc36d07961bfc1c851f784ae19c41a483690f1e47d642791f391f223da8f8c6450ee147be29086e3064947b629084a5094e00d28f5c373076517ee03a807b04f917e62fc807f0bf5) (q (ReplayFast.packedGroup 6 0x16562b68594889b014c226536b8c924daa9c2c64f27094b2e02b92caa4cf011c93351f9808e47e23e2c7c5002d4f7605e8099013618c2618c50b22d24594397913c97cf30c412e826117cd30c663982571861128e1d7857106ea1b92050c6e501da0282250c4a1094600d2050c62d0c56028495953dba2ea0d9c8a553d98cd2167a226c0c9089a4f4a9ebc1cf01920334126923304314f5636986d90ead4f4e04d80bea7a3014c02b824ca79f1bfc2f78756a79b19040a981eca64f1c9433c856f0bd24c9a9e5c5730c5a05b410c53c98aca159c6f753c78e2a1c5c6e653c5a02608a4892458d8dfe48442c653c38ec24f061b393bfa19204a47dd4761a0de049c867475f8ebe1b443b053bd9faa04c483c53bb879e0f541bb535f8a024d7a9dcc12702623e429dbc111021e1d6a9dac4ff09d94ece3ab8759022e0bd29d8c67908e61ad223ac6790bea11d4357538d869a4a344258859271946b62b3866d0e3a46b29d6c52913d94e5e31e93898de24c960e39121869e4482975c5bf0d6146b60be859ea24319c4889c7632649210e504852514151f4e3e98842a09b1bc431e876d8ec61db27d1c56f209923de0e9821891d71c849bc478f9f464e1433d89590ec6011c9b588eb11ee444c5078985038a0d0c4fb8719251a212c42c890125a61e3c55f866f0ade17a439185b7273e293c35785b50466112c936511392b223dc7d1938511d6011c9b5863d0de244848899115868e0d0c4f251138ec618f4378876d11d223e44218045008e4b5488a91130bd246b2890d3850ec61db447488f91086011c9b5833d25aa444c2b7872325d5444e8908987270e284247bc9591f464e1447588f7128b14ec49a48f78ec6011c9b58a1b15ae2654502863d0de24e5c9c348eb9f464e144ac804726d6010c02293ab12c223dc380828d058e0b844a288eb0ec6010c020804513ee26141a3911520fa3f5c0f4813706d24b848f848eba70a23ac879c347123523ae3b186f10c7a1db447588ed10a201040228047222a3f5c96a8369235a07a48794945808a0a343808043058e0b84023936b067a24f43b1863d0de21db496a88eb11da21441b48255273e251247bc9591f46444c9d58961008e4dac4e9863d0de223dc39189d7275a26f247bc9591f46444c9d5896103b21d8c023936b13a61bc431e876d11d223e447b938527624e2403780710dae26f417a83470eb24b4c2f489d6a7630cf496989d70ade4baa9d5c721259d206e465881aa2273e8c037829900e20bd49c2833b22254e9e1a3896aa5d719ec2f485b704724e7a889c043008a444c83b82a122e93ea602080471f5143ce2f489869f5311fc21e4fa39f46244c0318071259615bc48d8ec502fa25127d1c959008e4dac7d190f31f521e2c031801d00e24e6c0c58357209a44949d386710ec6448438c817d0f1e2afc47b863d25d53ea6879804726d6018c00e8071031641347d483470692266a7d4c06300e200740c58fa9274f26b44d793518c7a1bc496a4fa98ec6010c0228fa913ae27e4380828d25d21c64163832905c247dc4c352e980860114380921e9f53010c020912102fa413c0988fa8a24327dc378911ea1e74ba40318071003a062c826804726d64e9c0318071003a062c0228047140a26e456b8ae706ae286c1a285650cda1c740be912121e6071c2bc931b26a2167a974c06300e200740c5904d2756244c031867700e200740c5904d008e4dac0368043008a246c48b8701051a0b2419482730d6216fc4a2893d0de218f42b287630cda1c740be859f25d222a29d5c06300e200740c5806d008601040228a051372278c5738701051a05f4164832904e6265412b8fa10262412a7d1c959008e4dac031801d00e2062c8268fa300de0a6403882f50dea4eac4d6899b135e4ebe31e93ad868e4b529d5c6f5008601041a4911f05c641bc9d4c1311f89447e4fb89f90c7a4b527d1c06300e200740c5904d00de0a6417a8fa3274e28141ab89b915ce0d1488f53a78e420d549bc539d838e4c6a3b7c7630edd48160e392049f47018c038801d03164134037829905ea011c9b5806d003600647d18273273a1c8433b93790d6216fc92b93a7135a266c9c58964a73b4e7456b4fa380c601c400e818b008201140e9821d1f461c849bc830f12264e9e48d894500860b8c0be90bc9f47018c038801d031628144dc8ae705c605f47d1504d8bd21c8c9b84fa38086010482681311f4542f685e812720994e960fb8630a74705cc12a822ea74319e423b86b4a73f17a433a86b0a73b01b40388273008a26e44ca825702a64422992c76d250f4a1c99251ada37215e48d64873919621ca9cdc349068626729ccc12702623e1a9cbd2e910854e5647a87d106d14b563b192d50ed94e4e26a86e4a72305cc12548d18dee19042b28767270e0a14421884711f2237c44f88d10afa1b3c25984ab1cb14e2e0a9938aa707054c9c1538f85060a8a88fc17d05c6447a9c6c90125a54ca69949380a71719042b286f905020b8c2bf88a5854620ce45288cb10654e2619d831ea70f071498d53858082011413481cf04314e0e37c85650c82095c0e0857f03da228c46f8818a6db095c9b6538185020b8c16c537f904e2122912d2250d9d208647c8820a6fb065c7614237846e08f4193537b8cf211dc35753798cee1e8a9bbc767038e) (ReplayFast.packedGroup 6 0x50ae37f942aa7db1bd49f6548d811e00d2a45c7230b79134627884d0a91313c425e548782ce163aa42c17d045d49463399250a907077c19154818b7e16daa3fc6f50edd51f64518734a8f71f7c47454798fb21f92a3bc285060d51d60888108a8e720d43675471835e0642a37c5bf0b1d4c4e091812106364c4aa36c079071d51ae12b8368a8d30a34162420f841e18c2a0ec4972839519e0b394658caa1652a31c0750a1951863298390a8bf0cac3c4545d8a761eeaa2dc6f328b314a43b75457838a0c22a2ac6850c61514e4518846a8a3125c25e544f83a60c7aa26c28d0dc9512e0ec835c853b2204451935309820a7439a5449a67e11aaa23c8fb0f9a1dcaa22c63d0de21dcaa21c1d324ed51060499234a8571c8ca15543f8dca50f61b8838ca87719143b6543990b221d2a1bc6050f19221e9b4857c91070e0431f86f7092e12f4441887d26d2221c2be84cf286b16fc1cb85b4a857179ca155187a30e1334854542b8b6a16ec30e8681259a50ac0c55433a52e1db2a18c6810b6950be0a38168a85b03c42628773110b2214479542b8286163aa14c36d0755509e3b6931d060d509629993d8a84719f439383cf07ba16d2a10c30b06b1507e0d8818aa83b13c4267541b8ca21c0c3c05419879e0f443ab54178dd615f2a0ac89d11b116362f8858c8717194c1c5921ca8274a7ca08c8cf11f5503e17082c2a7c319449f0540d812e02f2a05c6fd257a0f743ad54098f9a236a964c3e32591501e0719405821e0412a01c1bd0bf9500637585c30e654ffe0de8600a7fb17ec9fdc1b905e94fe6127825103ae063a9fbc11301f14fd60ec831ea7e70a5c0158124a7e3170c948c63f25214fbe0b382c2a7db19143b953eb8352066c46f53e98702472a9f3c7c70fc54f9608193e38fda1f2a9f0c70324394f7e381865127bb14bc3c053d98cae1e029ebc097261d4f2e04b80bea77316fc277875ea76b12f444288a6a6c7190c3b9535b8cae14c43c0530b838e1dcc98e8308a5bb032406152c98ec6071c96452bd8dfa1d62952c1bb0bf94a5631e876aa5230e042be52858376180293ac0c7018549460e088b6a48b0db41d7523f89e21cc23cac7650f2940fe14c903ea47b076495e52298ec648a2907c763241d48ee02993dc84cf099c9eb52378ada4f2a902c567252147de12c92a4a3e3010493a51eb80824942304c0412475181e304860691f31d948fb458d8ada1632476c71b2615239e338928491cb01648f547cf8c8e1f3a46fc56727b1237609993b891af1d9c90248d5809a4d6a469c05726c5233639293b491971d8c8f848c9821e0bd2461c667252923063b292dc917f044c91e48bd836a48fa459c091246d22a606592448b43159c2d043098ece0c222bec5650af916762b3859c82af00f40ab4159807a05620aac03d02a90e0e01f8382870b00fc1c24103809a040a080c04d020103fe02680fe8173012c05c40bb809602ea0c0c04f0301060e027818282ff013c0bf415b807a056a0c2c04f03090e7e028839e874301441d0439d80a20e721d1c05107451e463b287908b3f159c2cf481791da205a43fc8ed10fd228647688a08fbf23e43ef489d91f222a2443c8f9110d20de47c8836802f230c00b480f9186203a414c8c310511f9e46187e690cf230c43347c991ae1f22432c8d71165203646b880c8fe3235c3f8485991ae219241ac8591069207e42c881e8ffb21643fe4885913a2212438c89d10e11fee44e87fa916f232c45e48b591962322451c8df11b920c646f88309103237c440486191be228a426c84d10c1226e42688b69133213444c4879909a21e2434c84d10d121ee44d88b49057226c415481191362042402c89b10091f1e47387c690bb239c42e449d91ca12723e2c8e50f89202647288088d9f2354367481391a61b3a3efc8cd0d9d186e460861a8fbb22fc30d449d90f612720e6c813039901863ef80608faf1f7403047d58fae01823e5c7d500c1005e3e580168f931f2400b47c78f8e005a425c84b10b2240494f52b78cc2159c95b52e38eca4b8a182c76706090c1e3b383068ee71d8c3b947718ec61dc28ffc76323fd15fe2b2857e8b0315942c045838aca160a918c64724614f4e02993d2a77715c49dd535980aa4d62987c053261d4dc62b79370a76319349d84fa98c9a3ea299ac05926694cde0e79336a50306ac940528380ae4a0a056c0cb01594b362b692cca4ff016493f52bf83a64afa96dc05525b54ac633792b088af016422b526b835649aa929c04324a5492e0d8924a81eb010c07a418b80ae062a0c6c0570319063e02b818e8327015c0c943af80b20eba1d9c05907650eb602c83ac875701641d543b180b20ec20c8c057032105ae022816aa3fb015c8fe52158a624852059c041016502be02080ae829b15cc0a643778ae20dda07dc04301f503de02180f68183014c06045bd8ade16f2436c04310d9041e02a810682170154085410980aa0422061c053018502f602980bc817f014c05f40b1808202c205ac041016903e602180f8820b015408240fd808603f22c7c56d0b1d164e2b685928b7715bc2dd45b98ade16e22dbc56f0b6d16d62b785b482d301140b44171808a05c20b6c04502d905be022816e871f011c1c7438d808e0e321c9c04707250e460238390872b011c1ca520b8ec6482a2c8c56d0b21))) (q (ReplayFast.packedGroup 6 0x23c0629235015e546c05e956187d61a149a4555f90d21faaaaec6810495522e30e8627086d10f62fe948b0c0510d621e86210869556e21884210c61556614782f4aaaf0a4c0ee8324aaab043c0d782faa4bb0e441c6865324b9554e01c87ca884b1614212838eaaa3188c3178438aa9f1d4417f554d856e03e2aa5c7070b29552643487f690571f5c4158264aa8f0d241a083451999172e027803d0276172c0c088090ffe1f2c2e98156aa8b0f6c1ec807f00fa0bf417a95438e021d5aaa0c429092554fe0668490a99301eca64401181fe00440bf553d87a20ec2a9dc61d0c4e10e29a4c65b2949172e01e85cb0b824d229acc0e326b154e6a7180f70a1a1c0493c52ab8c6e4aaaa9bc6372a6b1bd43b655338c4218bc10b442b8cb21c143c4441d883a10ac318553187de10e2a97c50708e20eaaa96c0e90dc9051e0a3816caa57156428355298e7e137428555278356062aa92c0dd01ed548e04880aeaa4320243ff551f85aa04ec0c1551d89ae0eaaa8dc08f018a02fa991d1f3091e4c8aa8cc851109e21148f99322aa2f1d9ca899515916e212447f9322aa271b0c3659511a53e543e9048304aa1b06cc0b652aba5561dcaa85c1b502d55426140950785c60a8a97ec04725f9004e97c80610fe621a40818013073954061e29366a9f716241ca54e9897a21fc46d544991461cca64ec6f70df21bac64e542d8c0a4a7a449d22511ad21de3ef88d8874b0a14914431788e619e432683170d661e741d283eb0c6208d41ae431787d6193423986790ea206f443b846107a20c5c23983eb0cf221dc230879d074e17944494ea582260ad417f48e5811602ea449c3eb0cf219341d287510c6211cc23083d1037a0e4421b809311262392751c03b007e00f482148e585fa0d5c03a81cf23e1224e93082fd00ea48d243bc3a50c9a0fac33c8892874b0fac32684730ade15b4a1683a488d719c40e39112874b1a2433c84730c9a0e94359856d0ae20faca7d846b2a0121961e28f4688d710fc1f5856f29d253ec75281b90ada15cc1fe926311ca1cb443b804f08d63d1c75483c5007a5122235c04f079206742f0886510f621d42358ea3007a1f5a43bce931d7a3b0c0d183c50bc211ac43d8876a893065ca2448e583721e742b9856d24c615bc47287bd0dc21b4c17b835905fa0caca82c11305913a960dc856d0ae60ff47a18ebf1e9a013c0ce83c708d621d4a8292631d4a00f43ec55058ada15c4a80c43707960e42a7dc3eb08c208f494ac79d06b90e96239864d07d619e42cb83a508c21e7494a856d285a1acc11e835c9e773cec75f859b1e9950b63ce8751037a17fc1eb84330aa253ea94ac47307d619e41d284610c9a224e3ce863104860d721d2c59708e619341f586790d120e942649245285a540439687b10f6e1eac3a8936b0d66224c3184e39900a1f5a449c3eb0b2e1324922843729d206e4219852307fa10fc19e85710ae60ebc93183b508ba38e4a828bc111261bcc5dc9295178554167978ea31e8e15e45dc55038fae21ec2f14e399c723d0c7988ebf1e9a012c01f819d289154061f583a50cf250b43268597099218c42b894f1075d53ee29887bca9e301f403f82fca9df37ac2e18ddea85b193423983eb0b2e0e942649245086e19e431680930f3a50b4a7794f1246a53ce03b94faa9e31e7431692a3039e0d5aa77c75105e21acc06594f0a85b193423983eb0b2e0e942649245086e19e4a7782f7285a1d4411a86b2a9df01dc03a80cb05fe1d44359542d8c9a11cc1f58597074a132492284370cf20bdc3a886b3037253ba1d2c5970c9a11cc33c83a529e650b435954ff821e0bf2a7ec6450de61db2a16c3d1037a0c5e18b85fe983b307466086fb1b65307637686ef193d139637a942c862f15b41f5879d11ca1ef4381863105ee0c5c922872b0b2a0aac60e431789ca0c5c1ac54f3874a06e4a7994fb80ea0bf2a79c79d29e553e603e82fca48b0f2c92254f38b2e193447294f2a9ef1c54969940129eb228c47e48e58aa214f447254f383720e941f5864d0cf21ef417b82fd0e0a044ca7885730ada1b841ae835904d20cac0b582c8a9e318c411a835724c209caa77c1f904e553b609d8154a4c7080c0b547798ef21c0c1c88432983b016425192450ef210ca1d2c7b10f6e1eac3a8874708e619e432686b304aa165c1f5833d05c20d7413494ed07160e9493185231b764e543b8904d0c8a3072a76c35d046a0fac31885710a860ebaa75c047008210daa74c23928e1539e146944b864a512c19054e583a6537ca6054e3822a03f2a70c1d30645537e36b8324a9bb0a5419254dba52e1dbaa6cc67f0c61535e06280b4a9ab19c494f54d38df653461718281299f03c415254cd8dd21dbaa65c63f293d0c1e1418306a99301d413d54c783b20c9aa62c70d0f21530e37e8756a98319641968782a97f190c3b854bd8cb21e0aa5dc70d292952e603a80f6a9671beca598c9aa96f053c2bf43a98cfe1ca41d485b4a96b054c37c857ea9671bdc65a54b18de61dbaa57c7050f0552b637e875aa95718343b954a9839e086aa53c1cf049d52960e78630a947054c15154a187361122a4fc3810b0552760b382c8a9370ba439a549986261b921f9c3f30c61525e379864329294fbe38393eea92b1dcc94b8790a92721fc47d54918e521b92a47c7072439) (q (ReplayFast.packedGroup 6 0xd148d6817d2651587e13781bd2bf1587621183d3071d586e31586df0a4250e60219438ac33044c07e561786862d92908c3d3019a109c2494e3f8ada15bc6d28daf0b8236aa2eac56d0ade01ac03485fc8ac70cb41978bbf1c7e48443bf87b10ac6175436c86d30b8a1d748fc80fd2c2b584c71281311cb5584e09981351c1517562b185d5040e2aac55291f92c252b3607a812b159a39f2b09c0fd2c1b04ccb064aa59dea0d9c76b45d58db21b4c2df85d50eba0d0c55285c5041a081c55581332c1e504c5668367022a3922b07c56d0ae257c2b06cacd1c9557c61ea8390959b04ac09983671599504e74b85791dc92b3672480f51cf52aae77983671da917162e28e25026204a472d95f11d19171609a812b02663834af88e0a8ac71d443a985c5155617541a1856295573d4409a8e268bab15b42b78d1b1a32170468e45c58082081cb06960f0ac72a9455682e10ac615bc2ea8aab1a3a32b46f082830df219a496985c50b8e4be447e88fb112a20c44229413054a0c1c0978f4a954b18ac36f856d0ade34646548dd9159a4b4a2eac6630ac615bc2e085d30baa346c5528cab05061be497c889528263d2c09581331d16494c72c54138eca13dc27c8717092e504ab07c939290f3d440959486ac1b15b42b783431a36346468e85c106ca3b5a556c56d0ade2a8455485c115594846908960d2c1d55060669540ac17045c04081b92c1558460be8eb4ac1f0d0c795560d8f160cb41ac560b836a0862b04c0cd0915581e2fa86aea69f1b6436983db269d506636c86d32831581640487caabff06d40b655f99df20d9c76d5555868e331a983c2690d6148461968b6886f718fc1bd83e5082938fe5df862b0dbe38fc08c93072aaa2f0c36c856d0ade15c43698bb92b9e15142a38b7d24220ecc5ce83811e5955565e1856f177615142a38bab07362e3aa7fc1bd05e9521e7478f51026604d472e8e2728730374925c091256547e62b6856f202701f403d85fc9c7f2f0c5df86d30cb21e943c085131d212b3647d8845060e04642904a8b819e124253bc7030f11299e331870d253d2776383948689bf013426f8ff893ab1f6c27a45b1a87211a22c5c61d0c46093a275c2a101f23fca273c6552439138e1b6839089bf014480b84e709be013c8018051202e492c80f84e32036162c03e807f0796041c80a802f01b6063c7f984eb097229dc39782fd2015162e271901b00a2405c02790032496407c08584df00a2405c018802f01b60ebc7f984eb0b161c1c1c89015097229dc533872f0af2402c15c8ffc8b17137c02790032aaa402c3978a7713ba12e415090151ffa162c1c844eb80a2405c02790030b621b4438091f90dfe57e480a8ffd097215e453344e380a2405c02790032496407c26f8111079e041c28580db0e0247e43a686ff1fe6405480582cb1ffa0a842bc89d489bf013c8018051202e38fc271811109be0f3c083803101ca16cc1d744e380a2405c71f8acd09c62a2c02890171c7e2b3402790030b66039408584e389c613ac3724acd809e400c5668051202e052c0c795ff202653fc805501386ce0d8c804927d20252b360d681af20120d9c8054a8ba036013c8018051202e491480a96052466492c7fe8593203e15e45338a8b09e22b32b02d24b2c0a043c3af5605820e492c017875f2c0706bc0c7560181b6043408355ff8b5e16cc3ab55fd828605a2afdc0cb246957e60b682cb036e16daafbc29303ba0c7aa0fc5bd283e16d2afac595036e4872af9c65b0439520e0919482abe3045407a55798dd655e2af7c0cb019e10daaf6c73d0e8e1b92af5c6a50d3a18c2a3ec34711820ba4a3e88fcabd31c6494f531fa63e23620b8c1b502e1579e017816cab733e8c9cf95e3035a56e2af2c6fd2981578e33a85e90d5d5786325832b295d577e46c8734abbb50cc3c646b982a651ca35bc6b90c3a1adaaedc64d08fe1aba476c56711d95766371850f0a3647b419355d7916a4ae2aead43b25524ae2ae9d4090e6157461308eda8b97068c2e555cf8dfa1e949ad55cd821e0422ae5c8f1116a1a32ae4c15f2b05571e28d92c2ab8b174439855c38cae57062988788ab7f0de42be55bda3e64c42addc5c10cc24ae2adcc0cf04e556de94f8613060956d641888a326a60a94ad9c4ad0e6956c613081ecab5f0bac9c752b98c764ae2181c6150606233aad6c5e50cea1abaad5c52f0f09101620281eeab531cbc25e55a791722052409c8b710255696a7a929ea8e754241409472914f105443888a6a4230e541eb9210ab4706dc0b855a187ae0e52acfc2810fbd56763da9424ab371ed49ee55998cc60d0ca8b55978bce1d72acac7b70c9217bc2c782b70ebd564e2a38488ab230ba419f938726df4dbc1b4558f84c20da2ac6c3430f21562e0e28304ab1316fc12a868eab0f198cac2c70d0f19503e47f88fd26d2228c2bf8733029e503aab8d57111fd560e146921f0586044c07b55818c6e1dc2abfc1670caa085a450c8a1118d5126a2488fcaafb17442bf957baaee1ccaabcc5d10af955de45088da910f221c47054b7a6d252daabad1f3253d55ce2e0857caae322d4347556f8db61d72ab6d2a70f1955ae2cd91e8aad3127c37254878caa521aab3c5f70f1e0202a97d52f071955963a4873f0dc953661d783ab24d25362073c10701cb039c07286e4aac7) (ReplayFast.packedGroup 6 0x548ca1c92b307fa14cc214965501c614340bd81b30d663c2c7599647009e1f6443a8469087e0eb46f0417b8c5a15bc2b8821704de1f040bd83af0a920eb2086c6590da603d43c4846d021a019465585312a4532ae03380230cb21b4c07a862d0dc215b42b9821d2cc205b2086c56d0cb21b4c07a846d0c5a1b842b9965f021a01d4065821d02da5494162410d8cb203d4236965f0da61e2476596670c5a59a4040810d2a4614cc10186e10da60b0ca1c8edf2cae32ac78b410d8cb203d423685710ada1b4c76583912cce18b4b3486e10ade15cc10e816d05320b1406e810d022a4acc04180971dbe3c5c7818f0f1c62399c1e481a9007e1cbc02587cb25f21f8442080b905de088416a818d1d6559a6022804104393b2eb33846d0cb21b4c07a878900d601cc03c807d00fe0ed4765965f03c63c5c76f81a92cd2080c048952328723a6c959842d2caa595c0718f031cce15e4026815aacd35494b29565f8c5a1b842b685730da6086c10b94392cbd3b2e23680f51dbe3b2c07a965100fa11b436986e11d0204a470d8203058603f2b33c46d0cb21b4c07a87830ada15bc2fc86a92ccb3b7c765c3671d9554362b685732a19598e08a850cacc303dc162565f858a05b2b2ec56d0ae2390206dc10d01b603dab2bce4f05423a6aa82c55d2a8111b623694f98ade15b40de94f90bfd370e21480ae88db370c32c86d301ea1e0c3c4846d0c4a1b84b2b86b30372080c17b950505f938e60d1819d1d25056e71c815aacb70f1c1e18f2eacb304ec9a34caf8b363c1a655c56d0ade32bc65485c31955595e31686ad0852033410b95230b8a0adcb28ce4f024e3a02722d4f525a5370e32c80f50c5a08742e282b72ca511b632c86d301ea1e24316846d2ca2085c10e81b91b86044c17e4e41885a0e4a6e1c6e10ada15c436982c91b520bfc08b810f02f610b41c7417b8db21b7c276856d2cae395472e8e411ca6396472284cd0af205ec6e185c91b81595e36f86d909da3c5c7838e671e063c3c26684b92c763652b28c6590da603d43c187890b8a0adcb28855d2ca610a424485470f81595601d803f1ca559462e282b701ea594410196539c3604c47275651836a11b407a856f0ae659440c78de19e163acc2b78f171d963c1c345859b1bc1594632c80f50da659363c185510f11582e0108065015d11b632c86d301ea1e0c3c4862d2c1611b4b2682172c9f0adc2e2564d8cb203d436987890f06582c23681132c9706e417e563dac8a03dab05c0590c5a15bc2b8855d079a0ebcaa0821d043601140da80cf2c1658f4040446d8ade15c423694f1075911b632c80f50c5a15bc2b9846d155b49940c7446d887e196436980f50f1211b42978aad1e163c5c72783c7007604c40938e1b1d663a04065819d2a461f641fe887508d111b621f86590da603d43c187890aa2588c23696479e160f1c1e28f4c88db2ab4b20846d1e155906b208ed703323b0ab20c1a7033a3ab2236ce4f00761f6443a846d1e2e1a2c7654aad809e2ab47615623879e588ab1ac117079e1432b0fc7f302014d860938e849ae3049c7444d359a6a0e046b84ef38d56500a6e5ce55099a39026dfc07700ea0bfa6d4c07d00fe0bfa69fc68b1da905ee2b6856f1b7e372c2e88dc881eb03d40bd832f1a7e1ecc17b4d3f8cb21b4c9ee817a9a7b15b42b78dad18cb36842e08da8959b350469f85c31a792a86080936109e903d6550832f1df21dfc7798135026604ac70b8e4b01ea39f2550caa106ce2b343bf9615040e39240998aaa959b397cafc82072c812a861978aa10efe2b341b38c65026a57fc7464c6598ca3834affc0dd01f53a9644a84f898cb081c73d80f581ea019ca1c4acd825604a4712820715552a86197817b0da6509407e80fb00ea00a406e80af153b3a440948e288b9f0ba463e456387a658a20bdc5630e5a0cbc17b817a8b8b15b42b995fe82f7158c7528acd065e15bc2e2877f2c6a57e4a71820102f632ac1758e170262392a0bdc56d0ade15cc0f185c30b9a173cb0f8ca915422a743ea826f04d20bac400818d18ca3a5c0ab817b1d5d17162e2960d026a388c3978e16ac1b3bcc3978f4a9d4b2b34b068563065e196471396471d4a3bd41758f5713a22734b24c77f290d3a9639681b91d4a04c472e56478c5a15b42b982192bfe2a92566d60d0ac61cb41978659041a081c17b8accac67587c6ec85d11bc1587e2e185c91bb5499e247882c959b18942b795f9154a1dfc555961f0b8617446558de105d62b34359941300fa499ab0fc56d19522a8c17581330256392ca1c8e7cac1b158c396832f0c4a18ac2b6856f0cb217e4b0685ff00fa0f6c1eb82ff2c3e1dfc35a8207086e591cb198c88ac8f3d2479b84091c51587e396856f0ada17e436987810d522b32b06d60d0ac61cb42b7856d2c3d58360dd81bd00f60cbc566caab159a5832b22c029015d5836b068aaaac3f17e43bf961eac8711441d65641826238a2736c051009a39b2b1fc3671d9d499e2139266ac7b043cb1c563b8ada15bc6c885c31b1d58e636c86df0ade15c4276844f075958de7ab96359e9e1cbc77c563385d63be2b18c56f0ae6063ab17c56d0ae606dc0b6562d9e6e12e47a7562b84e21ad2b14c56d0ae20e42b13c56d0ade500c95295f8ac4b21ec3eb56238ade15c426b83aeac430b841b453298e3a)))) (q (q (ReplayFast.packedGroup 6 0x195c3bc44a380b2128a425c71910955bc603a9524a8a31bcca2856ed8c6e5bc2b6dc6372dd9595e38696daab2b187cb2b46178e025652181c6170605571e28795c6aa27183ca8952378c3e48da8fbc66723ed5d0e1429742abd3198caf4568d87865a32b60c1b12d8111c61ec8470adbf0fe4b6f4ecb80823b2aa94c3dd2a5150063879400ae8b0f54285572581965c92b89c3d12e255c360db970c884b0f6c21256e786565b9ab5ec1b12d7953b60cb94ecaaf318d4abc4e1b8c3e386aaa6c1132a9923b633588ecab5b1924ad654e5865a5392931c1b324c54fae38a93ea91bf1c5446f48d3835a234a45fc043117d22a60dc88a8acdb0314b3656eb8f665baab45c08f2d15137e02584de89c70f2c27154678e0e519aa14c3cb28514a060a19280a4ff0f2c93f526b808a49aa425c34d10964a32ba1c1c5069a0c12ba0c5e70bca1f02b9fc25d2e655cf612e93952a6d511ea2395e8adff0a44b7f573ba86657a2b9cc2e90e6556be37795aeae6f4d2420f8218ae6b1e9c917573386824dbcb4354a984d252a2b98c48f060952be19794aeae5f5acc2da572d8f625792b95c6050c1a5442b94c3dd0a195c9e1f786db0a414ce60dc9338ae4b06cc101827cae4706cc0b4410d82260432b68c38d2da20e42b90c3c50f955c7e06680b4ae3b195c3c4571b879a113c1d8410d821a0ae2b8cc4cd01ae040ab36c08f2a361a1405e401380a21334009966d00061fcc081571782d2523c0b557158dfe163ab89c5af07595c46064845527955c3e3428460a9f70f5ca7d570d8b1205b2b85c64f0d655c2607b80fd00525a6c0b19234ae0f032cb6e5705819a10a4a915703804e0e42916c61d0c52085a04fc1bb2459027604f809d0c615b1606696c4ae034b340c756ff851e00d2a8ec36d2a39549e0a19526ac8f0db4b2356fd8192122ab7dc67907d65be63268630adef0a0cb43926705495bd6175904d28125002a28c52528a15bce1f1840eade30984a1d96efa5521a4ab76c25d0d1d5bae37e9424add31b5436d875aa4330f341d6425191ca035c90c424984a218a412442318cce08c253bc65114ed5b9e93b870524355b96290849f0a955b66b6c8432adc7518421c56e191e24da42c155738c6a55cab6fc02d006212940928520adbb024491a56db8dd2577269dc52b0a5234eab6cc65b246a10d2b6bc6750b695b560a990fca40b0e6c2e19204ada74be444a84f6aa5b58942ef40eb81d654b2b68c6530b1d07f60fe8630802b00540ab56cf827605fa20ec41d015d5b3601f83bf25f15b2e1e78080ad1f022cb4747438e861d3493c56c9879a11441d556c788ba546ab62c427015d370e0668dc2843f115406480be842b0854311821ead8755241d05219a43203fab60c5a9031a19ec30056bf805248d2b5ec5af031d5aee1eb8390ad730f441d744e782d2139c0b656b7885a02bab5ac1170eaa0f7428556b386da0f2c1c656b1884e122ab57c3d50a0d5ab60de8080ad57021405d56a98bde192435848eb8f5623aab53c3cf07555a9604780c5015d5a8e4b1896101015a860488608ad3f0374b3a569d8e020a34938569b8036008c0405699803200840405273a4e603da15cd27901ed0aae15c82ab0dc954761ec844f2a395a5e07c9273a4e649e2924c7250e460eba922c3db0aba492215dc1bd0bfd0ab607c82ad05761b92238c36d071a137492283ab0e4611c413c5695856a4fdab49c2b524a55a4604980950c6157f60d595fcad1f110c05d40b180ee01fc058802d07195a361b5859b073d58ae327962aad17031491a568987b2157c24956878682235ab42c6e90ed95a0e1a181c526455a0638c834705c647d494f442b865e10aab3fc371072559f6324937a83e7133408041eb83d618340f9567b8276013c3ea87d7100220440aa825702fd59e603c8077072259de019816ca7a711649e95675822a03dab39c45d0755488603c9220ace3065c09d8158acdf06f40da858eacdb219c97c8007073959ae248848b0c9a10ea916c0cf2459591e1e9842307194df604580b8821b0aecb0c40f581ea0434b2380dd26fa05eab33c3631dfd4df6b23865901ea0434014937d2cae18b4b2d82b72495596e10b821d019602bab2bc62d0ada15cc70d80af00ee032c0b68216ac8f043407a964701c65942b23c10d0cb21b4c07a87890dbe1b8428980eca6fb196436980f52b8149962668e72a497080cb32410d8cb21b4c07a87890a62196436980f50f0604343d887890da61b64932924b0c5a59a437086d3043a3b2cb2880fb01ee0bcc16152658c5a59a437086d30ea247e407b82c526f9492e932924aa6fb386c7659650a4cb03ec07b82b7022a1d72925c5132ca13c2e04b92b29d97582c9254e1b8c5a386a71cc05300ca094c13d4e3199ea0cfc6904e1b843a543410d4d9d8b9236726b3c0d501fd34f62b78e1b1a7a0e046b38d618b82358270dc5d10b86357c1c08da69bc3596c79a83bf1e8d11b671c937d1d51043607a846d021a5992655c0c50a93023c05e410d8a921b8407a810d0ae215b43698ecb0722599c23682030586594476f94e31e2e3a6c7818f0f0af21cbc5e44549821a03d40bdce810252386a086c0f50c5a1964086817b043a06cc10d417b8cb218b407a810d24ca065403d807700d215c42b686d30f123b2c1c896672cd21e0c312856f0122) (q (ReplayFast.packedGroup 6 0x2ba981d65b0122087290dc4bb20d944de31a85d12af22284347412f825e2f826d4c36f0c61147e06580b482e30d74193415d8c3a189c219412f8a5e147c0ae8da90f6605c409785fb226e0a3438281212b0603dc0d982fd058944de3d485fb260603f48b9907b826641826d4c15d0a3e05c4097827503b20c9436b87890c4247ba0b8c52f02e204bc6d44e0585d25dc41b487d111c536a63d98da90e0a5984b8e8789006600bc31983932b06053c702907b1be61f3c6b4507b84c241ec8a0914701ee12d408a91449c0b30b46198c35180e1bdc2e883810afa4da44708e049b531eccaff8da920f6098465f82f70f5203c4830507ba28e414c25b8555228936a66168c3317e630d42e880f105d641d46d49060a0830f5c30141718a5e04bc0b8828d0e0a307690d832482e31ecc60e412f8f661df43bf832b02e204bc18785fb01fa4c0c3d48c75a2ee04cc831412f84ea1ea42fd80fd03b24c0c9868c7522ee432c09790629c0b30b46198c352ee22fe20b8cc1d061e57fc83d9137197e37cc70280f102a60bac820817120c544deaff826122a204cc82a507b985a30cc5f98c350ba203c4175907b1b52418a5f4cbe9026644dabd7c6670d1d5eb646d882f05495eae39185b682bb05743958be0a41b194c90e920d0b1d5ea60b08034af4f2f6c1308b18af0f0dbc1c6415d82ba0cac5f0552d87c218c2a2ec06110f211a20aec51f02ba0ceaa15c6ff0bce50ac2c7859307960db4329838c991b35b41758c8ca77b4ef409981351ed144de0959026a2631c442788734a18b16fc0a7858e97d3416c09390c682bb1ecc3bf86510ada0bdc3d48be903b205741878c75183b30745ed4c758f520bdc11f863107de0fecafd8b89163202942938fc0983b1ea417b8b1904c244e409590c482bb1ecc17b87a917d207643bf86510e0605725f4c35d04ea44c443fcc7517d230ca42bc3c72a591ea69448cc105c6340228fc51f0f52517228fd137067a147c0e9831f0dae2f8432c964c8a3f0cf489b95f70a3e21fc6fc8c37183a0764bbf8323198605bc0a995ff10ad307663c83451a0521fe19e87b32f0e307417b8bdf0a5e155443f57a5822a03e2bd1c1af031944de29d9136af430334b6e579da4d6092c12981b32f1d44de89b8be0af33118c21a578b8496092434293caae4706ec13e4c7584c2095c63a51378aaa1ea419587b30efe2f7c17b8c1d065a21fe9448537176e125c38884f10e6a463489b88db0bf621fc07e9723097641a2b91c13309855b062e48df0ab471a040c4814d2b4616daafad18d20d612e48c0513786ca44da28fc51f28b94b3610d96a504914a2617582e919054a1610d96a5294d4806067827c97d309745f4451f8a3e1cae2978a768a3f1ecc3d486510e060cf43bf832b065a5e5c0ec815d82ba1b7419385390246147cbce930f00f201fcb91827d017e4fe228fc6810a6e1caa0aec1d9065a0cac32887030ada057403c807f2f1609f40158293064e1b9428f86310d0a1a0405f824925024804944415d83b20cb419586510e0615b4bce86270d0a1a04bcf83270dca1294afa9285259a05340ae96c104925c9413e80cf2a755b06b4593cb019254ea966c6510e064a049669798a50b1a040ec86510e0615b4bc696c1250a011c124805325dd5e7e37183130a414bbe19386e501d6048c977579d8ada18c41fa83ef07f60fe4987838d2bfa1652987c24b261e094ab91d5fd0b5a163a942c7030ca25e2c942972325115e6e01680beaf331804944579796620d145af55f5871a57d4300921cad8357f4b609288af175e3403f83d702d2163aa2ed78b28b95e5631d81ee99035ce439982eb190148069008594af270bf4163579184a65e3e063827ca41b0584906578d8b2a57d40b4578b8f5a2f82bc4c09101655c76299971ca96f174437586352ae2299c12a88ff296e085ab30c28d2cc15e1e38295f7051a510c1909661acc2037490f950b05895986146958302d601ec0da9660af0b193c35a5783838e0a140be883d85b208bc413883ca74719d435993a326e15626340824b2b1216dabc0c5bf0d1d5dfe0ec9276aefb0974ab8577b8e3247cc247929f0c264c6abbcc3ef0c9a4c4abbbc70d0e323372bbac2550d6d5dce31e86f10afd5dc62e89738aedf190497a53478e1a1ba4428884f0f9a47cca16876ca5eb095c97a42ed8afe15f4399873105da0f049a356db8cce5b6ab9cc7132e715db61f792a2a4830114038804300de49041604a6d8ade29b4959576b8c9e5da60e98216aecf1744bb2d44914cd36a66d481bd0c0555c6331863514ce1744ab8526782a6562c93395aeaeaf18d4bab87d32b155d8e33182612d015d86325865918255d7e12b81c127995d7631f856502a6070445c8815240d5d6e171834522d55d660e3904d263a4c6ababc153038a56c2baac76d11d2123c1a187192636184cba4573191d2184cb985753839e193c318530984ba4c2296fc64f07ea4b7aba8c61d0da21e8a7cdc0a51f354c5632c81d326295d3e1a8974729ea299aba6c1c104b2482c9e6974b903e23d2ba4d433253d4d5e242935691af54d498e88d6ab170a0cac54d9d8ba23672ba3c2e50e261ccaab3c5f52acd1e562b38794a88f18dca23573b8c6e5cea009c3bb00250ab608982ac9c7301a471c565f8c3e597aa3ec70d28f954be1e6952e8ef3) (ReplayFast.packedGroup 6 0x60561749130b0230bac898580d9626095c595580b8e260a04ad958058e0e5132bfac36322a15fce33085c90e1e167aac7d43b25c2563ab02c6550b210b764ee8b6a850f0b6c16e8287009e58140c056458ca64872afac03b007e1312ad7c5c90e1e1ccaa80c6530b2104be29d812f0f662f82a3cc3c728f147de0b991f6a0d7159cbfa412f8a7604bc5ef4e058f520bdc702906b023203f407d97b500ea5912a29d27901f5489629c8d88a3e3076c0eb803499031194b794c758b82452212fc767050a4e1c38f9224825f14ec0978c75301632043da91f104be60328f8c6ed05d60a0c07882a5106a238c8f8425f98ea14ec64087b504be14cc097981130153b4e1a081c70611320629d8be0910f19042be482fa70e514cb9c425f910e14bc12f433385d66012181c33f28ed097e097853b18ea602c12f980d06063c8c68143038a7604bc63a980b0e5a1eec12f980d1ade221c2ae852304aa0a0c17586ed1a060ccc389833f1da6193c63c867b0d6616fc64088e111b621bc422882f263651dc152860d0c320c0c25988518252105212fc53b15ee2bec0978c753016097c68180178dda0ba43898285067e0da442988511076228c42282db22624c6ca3b81c90396046c18181010932005c3f9425f910e04bc29d8c75301635bc39687bb0aba148c68182550dda0cfc7698c790cf6097c2df973911c2236c4378845270e4c6ca3b8c370c1a18640949737082a0e046fc425f8dda3b4c63c867b0e260ba412a8af715f65c2c3598c370c66192412f80a5270e37e44248847070221bc4518417082a1cd41f195009da70cfc142871305d209540e38257263630dc423883b11460b64b9c817d0b7e380c33a970a910f04bc29d8c753016221c76987b52b5e60347918cfeab5f1ed42158c332b2233fa769c12f0a7631d46b78ed3301a0bacad74f2385d60cfcafa83689da714ec6b788870e5a14ec3dd812f18ea602c3b386ed1a060ba43898285067e564461b852706d23c8c42982691146451c76991390e6a4d4c15a84ad20b5221e29d8c75110e1ed45ed4ef18dda20c445195b3054a1cd425b8ef0910f04bc29d8c75110e60341758d6f2b5f0cd429380f12b5d0cce68187130e5a0bdc14182eb0ece30dc19993871dba5fcac09c4f31055221e097853b18ea602c44387b5302310ac6198cff05d24e1c42388a323e344c48bfc5371ba5221e29d8d6f0a4e04bc63a980b0e5a1eec68182e91e46221c61b8337014a3c4c8b98fcf29e647c2443c72d0a761eec0978c75301635bc2938f230cf6340c12a97370a7635bc57b8afb18ea1bb46fc83810c7e45fc4439738a2ff078c11085d90baf175c4154f239a060cfc142871305d21d9c376835718f23c8c8cd9177038e0ad498d9079108e228c8bf580f8cd622e2c06ccc30f6a32fac05cd2d0f6a34a2bc6c03307125e3291fc6ed247d5eb607897ad22631bb48985489892e5222adac6652b696026342980787ea18c2c02c283299d600e1c09578b0030e4421a57ff805203dabfec3ef0aae10ca91fc711247d5fee03e97f980f6180abfbc81b03dd229631d81530ba255f42bf86c711495f5e8a3851f1f9d56d6232868c914319942e8863507021194abc88a10d1956be8b9961920e531d629d8b5f0e260ba463a853b0dda5fdc3b382852fd614dc611849709e21cd446d88452b6a233a944c35922ed432e897851f1f7931d629d8c7516bd381686695ff20d531d639697f905ee14ec94497f70d121eec097833f1c0a1dfc1ac917718ea57fc09590ca9c0b5fdc39697f905ee14ec94486890f7604bcbfd81cf0a5e0cfc32c86ed14ee56bc0a7821704aa38141b495f5197156be38987670dda55f465c95af2fae45cc41a84a911c61cd2bfdc33f0e5a0bdc944835722d55fe6396853b0d125ec43dd565b82ce5f8c016965aa59b073c96692852502085abfbc12f290314ec5ba48c38cce209c45a88c329024ae2bfac71b26a55fcead98846904b08bc412859eafe3209c45a822f0d1e52060b99480a6df071c12e936f06095fbe33e87270b6d5fb627884c0abeb1c4c14182eb0ece214c42895b3108a56d630a931aab671bb4ada517fab664d4a834d17f20d257d210ec6210c5e0872b9bc1cf1b52196c0e7856d28ce059cb9b4da98ada1954a338da92fc55fae1309590afd301140208214aaef1bb41c097712aee55e22c7d54b2fc2163abf3c02d00620492268c71109a15f9623d8390afc7519c4ee97e187ae0e32befc3eb08715f765b98341165d5276383949ca26f0e0489b57dbae72340a926c64d24995f663949370afaf3b74a3957d58a6e375abe9c0a50c8e07babe8d30302be4b1498957cf9bae380c24b84f124095f361f18414825f04bc3d787b517c15f2e83981311f9d5f2632388b6825f14ec097517fabea12dc25d917eaf8f2f6412e8b2ea0d3419425a9068af8b45c425b9172af875db4a9157c182265492bdfc1d3051a0ca419254438652510a976c66525d95ef62e4868eaf770d4cbdcc1d906455ede383920c9bff17446ff564d85d2339a217cbd316ba05f4597441f883e10bc31854c786a6531a097c12f2c9a2f82bdad0cd02523f02bd9c29501f60bdc830564dac9a5ec6297842aaafb18d4abe564dac9a14bcaff87b3065a1ea417b917320c212dc2aa9170ac9b0cb40e98659064a1b5cb265661ad22))) (q (ReplayFast.packedGroup 6 0x44c40e793d10a6e07441f083330252329c20a97370702371a51fc269039e193c321867b06021bcc3b4833d266e4a14b52833504325cdc0a797a692c7193c0f188f50fa223a424788ef1146220447888730d121bcc1b48309284e184c30c86cd0d8e57d439a87332fca13cc0d3846308ee20ac028804b088e295a176c12f0e721ebc5fc945b11d2123c478881b1846314476982ed309a301a176cbf9025e1ce43d78c2318a20d04a2d88e9091e071c18282890d8e1b3476987b718c632345218a3f05d623bc451888111e24da429483010de6078c4b18d5d0c7a0bb4397981e9847154439c87af17f204bc294945b11d2123c64183010ed20cdc37985390a6e308c27885552349320e2a88c82999b1ea44b18cf699071ce40978c630f5e2fe4a2d88e9091e23bc44088f126d214a418087b70de614e429b8c23092e13c4ad48ccd0682320a666d84b12c631ba641c30106b615548d94c63825e1ce43d78bf928b623a42478c6318a2071c98d8cd098c704bc39c87af17f2516c47788a3226223a424785290de614e429b8c2398c635e41a0920d2591134624b84d097f304bc37987390f5e2fe4294876f11de228c6668c2297f31ce45fc867b03b2320c8ff847f0c9a14b41f797fd249a10e42b8856d261a5aecb8386b2a3ff04bc37987390f5e320c8ff88ef1146220447893690a521edcc1882e90a6e375466887a9092e13c491f95a928a216fc67b8379291d60c609786f30e721ebc64191ff11de228c89892998a6e2eda641c73917f219ec3278269190611fc29683ef249e5c2c21992991c0b15c4b5d4c838e722fe4134864f0cf61edc3d7812f0de614a4c2c945b11de20c445187a91c0a1574b8585bf2e721ccc64186c7299d40363268d178a5a54c25fcc7390f5e2fe468b8ccd85d2333268bc12f0e721ebc5fc86f30a521dbc47788a3184744c429b8d1697f31ce43d7812f0de640345fc847f0c9a14b41f785372ffa10e41bc80a30a521dbc47788812912308cc2b8c6297f31ce43d7900d025e1bcc8ff88f1103660c41748bf9188e61246685831825e1bcc39c87af201a47fc47788a311e2206c89885371846352cc248c62a01b04bc39c87af201a1bcc294876f11de20c4c18500db0b60fbc39c847f0a5a193c21c80a9015602f4194852d0e72193c23f83ef086614dc29c94290f5e04bc29491a3201a3c4c8d08443309d616e2a887390f5e1edc097864f30b21ea4294985928b623bc4518e05a26214dc65380f11c0961660e986f32f7e0ca4981965b029e14a43b788f126d21bcc5c48bcd0c86527ac2bc6452876095c0e097f7afee23c28ffd43b23fe301ac2ac731096a15f2414c33f105156a694883812b5160ce278923f306612f2bf2c8f50fa223bc45183692fca1cca1d2c33f0749614e41a88f4a8d70d14a3558518cf60d72c18c6f33061613e0e996fb1731613632292f49bab37541748ce8b09731041758c76b093070412b97d2b08f5a44059548f8c92523a97ac1c125e96116174973906d25f962df82550d65489e21c97e50875181e3b1833f050a1c7c30392270ed942b614286f32159610e1e496d28e731ce4c12c53b17b541ae0e9833a92c76094bf14851adfe1b9239cc7390a7604bc294896112c61bcc31b876d11d2123c477883111e221bc180983116be0a1498d9387060618640e38b1902322cc4c128851171214b41f785370cb607445db868120d62f52428c3fd10a25f8c5e658258aa25b7abd3d49f19ed41ae3798763092e41aa906c6150d960c12856c49730491ce6a4090ad025e14ec2a88539067a18dc3b487bb0de65e5c294877311e223bc45a88310e7225849064739867a048c090851b3062510cbd38b1917321ce49768b88ab130624ac45841868a2812c1fc327064660f6146833aa2735fd489c583b8af20e0a906c1d9064e0c8c14982952f3e189c1fd83f9261e015c01a50ad8a762dd42aa8551025e18dc3b4853b0f761bccc1d90ad0a721db447888f5116a1f4490697a706d20b8458c8b8917320fbc332983d0a41483609181210a361bcc31b876d11de20c447888b50ed21eec58c8b8930621ce64b1896125661c04a2687390e4648345ea95bb179960f695c85bf2adf1b54ab750adb076155c2aa8551025e18dc29d86f30a6e14e4294877311de20c4c1e90ad2f7e60c2856c51d25b60c3c85691a517122edc32d8433099a50a48d0583da88660c2c1dc12f0a7660ec37986370a4a1dcc47888b50a725e9c9768b98b07704bc37986370a4a1dcc47788310aae154429d853930620ca48d1983988ca2e62c1bc4652de70e04b795835a9a22812c19c5bf06f24872c18cb5f29a22d1ac17c3c708d160b661685c1185d60ae39185b4b053194cb8a5827a63a50eaa3cc3e3116d20a647a87d111d2123c47788a310761bcc1748713050a5ce49c3830305b60b648988369023604040ce826584ca20a43f952c98c8619cc96448e5a8f22392428c38110a1609638f9228b0471cc42559578b0430714130945702525e52985c5290de618dc3b688f50fa223a424788ef110223c445a930b038e0974b6d830506d21cbc366981f824e13022edc2e90e260a14181931b2e7244c4ad782db26de0b640e485db023604044078180b03b015c02c85bcb03718bc10c5819ac0a26b2c0bc17f101f203c3f957bd8cc25ef21d2c7130749) (q (ReplayFast.packedGroup 6 0x353c2df83a91a6532c639682f70b9e464a656ccf3188a0294c2b428b8cea0a2a45dc5670cda05f445d4ca98f0a4bec3c44c5fa87623d43e897ae8fff48bc3258c3d0f06467c382838119510a2e2f2972f24390a2614582890f8a1ffc0aa48a78c7e0e04325867b04d237540e783e12a66086c0a780a3114e527a61ed5a1072a0f4c3574bef86f20e04a338d1895675294612825718cd27ce84a91e70972472a4e8d87d0e1a1d946588ab30a620fbc32b8ced0b9e1cb417b8c5f2ff20cb4bbc94c511fa24043e8836913a23bc41408bf713e6098467749d197de27441308cac93a327344e8985b187927ce4f889f317ee23e4622985b8cf64b9c8f893131dc55fe629883ef0cae1e1c76f87c125ce5de41ae916aab8345ec3bf9176996361f438695c10e5a33b417b85cf18be1ef477b8ef91df61bb48ba8b53068e0cecbb6865f253e23f447d980b0f9a516465855c18e5a33b417b85cf18be1ef419a917499db2accae0987d19da5de61a38b5299db1cb462f87bd07de61f45598ced161e196cbbc987717815de619494431e364d1e973835c99db61f43768ced0e1a3a443318bbc9d23619c5e04cedaef21cb462f87bd07de61f43868ab30dda193467682e911f23a446359459268e619c477865f30d6228c23997f89d23076433d92e730b63be418782b51d22049c72f4ced99e614a432298670ed619c46768c450ade4b9abbcc72d18be1ef4c3e870d15660a343769241233a512c5e0893930ce61dc32f9778ab83195c382832b2b812ace5598b68b10b19bc94f4ab387de61f438686ed06862d4c1428ab10a621b3c24a852102324cc4181d20906052ac614282e906861c34376977b0d9e5caca89884f11b2126cbaa883b06d21ce45588ab305b20b6c0cc84f30f961fb424b8100b10747cca62588189e251f2367c7650d9d61feb959754b0fb317c5e1530b892e4c2c906c767108a48328f8d30d23e21482c3dc8e923e6299aa77d4ef1bc961ae338986ab0f3198c31b9748b0ef1bb4a2c88e923e6299c5de58758ba255e425a8730aaeb55d447458738cf6493aaaad8692aa930f65f788f9187961c63bf905ab0df0d0c386876505d60a0c30a95b32a27211ca8946cf8c2a1b3c9a9932b2a2723f4adb46158c2a544aa0ac5c32802505446f586d86922c9ac35c66f18a561a61a18bc2a9b719c41a494db253d4b9e33d92e6b0cf1914ba457538cf65d4ac32c343068231b2c31c66f2e91616e795863098bf317c2a2872d04f2173c17b8bab092e13c4777985ab0bb1a0c973584d990a4a6466357ed8ece173c39682f70dda125c278871122623bac46d8877119e0a0c63e57dd82460484959530b91b644c262fc54518be3236376984d1781317e62f85310cae1c143c4832b16d1317ec318c8d30ba4c2c18086ed06aa151462f97ed2fb9317e3968279236a13c462f530b8a8a6194985984ab0cb1cb413c8301066e306c27891a6a6171cb413c8f4f1b7713c45d54c5f9b764c2c62f584b8d06493a60dcce12fd6306a646d86330961cb43e1853108563232c31d84b1779618684a81311fd5617e376833f0bb56166ad988eeb09719dcc2c83ef30be613c298935b0da21b549bc984b0a41617e1f798590c9a19dc180984f0a624d6c3c3941b30ba1b4c36a8331249a14840fb81ff2fce1ac4b5d843ab09f613c5e0585d8e0a4d6ac2dc72d04f2173c17b86ed17562cf45a984f129a23bac8ff882c9b6f32846db92671835567e3768d1109e2567ac2cd84f0f4e2f02835d06b064d613e3768545309b14a43b788ef114660c2c25c93512725de45b458318dda2eac278873916a5483690688ceb03f179435957f9b08a0da412b8c44afdb2eac5a9966b892e181a8f8c4a5094e47c431854eb80e6011c020806d2cd653aabf2c37929d15ebe66782e9180251ac62754e98dda53a439c57a988e60fac21b57a78d5a10daad4c3d30729567e68f8cc70ede502439c549b865a074cbd982f729355296130825d17c9526e83095ff0649523e0788b3ca84f0cb4a275299a5321ce2452c2eb11494ed6b9483dd2ff14a668ff88d8a50b0d4c9fa51ff8e26567a43bc767050a1c4c43b8738a36719f42da4dd58cb203d4a524d5d84ba5eba68dd195233233461ea8394999b3114bf58be4991b2d4cbf58b0e984709746114c8385d65cfa631d7392b5e44c468485bf1a360ea46884c238cce1a4a603c047008a16522c7d7a90b1d2fe63768381276a600a4b1c1cf1b51173e17585ce8e731c4ca4d42ed9a3a331cabb8d18825f04bc39c87b70f5e2f7a097c7390f5e04bc176847f0a5a19341f7843306f21bcca2d88ef110214a4a44929885db04bc5fc87390f5e1a24a2d82ed044220a44b18cd09487125cbf649638aa2290c5fc8301025e1da44b183370e721a243d7945b05da088441488ef110214a451f84f128a246942af91a308120d9cbeb4a4397f204bc39c86890f5e516c1768221105223bc4519131147f14dc6744963825e2fe439c86890f5e516c1768221105219ec478936906021edc379864f04d2258c51f855d0d6616fc9488ccc947f258c176873904d219ec09787af28b623bc45185290f6e14dc6ea84f1247e16fcb85855f06ce458a4b1c2ed0e7219ec13493850c9e04bc3218bf90d121ebca2d8221105223bc451883111e221bc9b485290de628fc4b185510232) (ReplayFast.packedGroup 6 0x53a2145c2ed18121cb461482791562097c19786ed114e1c4c174828512fa2a145438dbd002e5dec3679513105e236424d883b0515229e3968ab10e0a097c19786590f060bb43e08c2904f210ac29189d10dda333c67084f123320d5c0e788a72cb633aa176cc2915621c1412f832f0cb21e0c215852313a21e9c5fc8d05198e3444176849709e25f94a334bf995621c1412f832f0cb21e0c3d38c290856148c4e88c6b067e0d046678ce119de311424b84f10d06073c5fc8da919d525f6376897c98d73bac614cb6913a2097c55885450e5a1c1419786590f061f045a982850e2630241ac8b7d1852150c5e18b27171e5cac0e38c6a985309a49664ab184be27443968ab1065214d46508c2904f22eac27891a4985314d4194872d0a8a1ef48d54ab193a21cb429a8ca118521ef464682791a3a479c2788ce1156236f2646cc2913a21bb42a18c8d1a0a347c6638d211a12190c389834730c532364e885350e5a30a43de8ca118120d648db4c299852151468e4c298a8a2744650853504be2eacb6f849709e25f8c68d4c09868638c24bec49709e23c3443b425f961e25f4604825f12fb25f42e7872d05ee27445be80a51f8a2cf405a80f100ea03f4837425f893e25f42e7872d05ee097c19d89d10efe2df40528527012a3f02604c97d0e5a0bdc2e7825f06761dfc13c8cd30a4e36ec8c6409581665e2404a852098035c7c28f86b492fb097c6a9832b191a354c4be97790e1a274412f832b0dda150c6568c01185230243219862995b354c12f832b0dda25f438685432ef23a443378b8e92fb097c6a9832b051a37745878cad05d21cb413c89d10a6a2eac66984f1014a149c4be4cad8e5a09e44e885350dda33d46678cf3195a338405294c709e25e247f2497d9fca25f48c64d539aa62da45a9833f1dd71bb45a9983117561c4c14288db092e48326a9cddd0f1655544e8854316fa2da45878d53171d37762a28bc29b6f5a0c40a4d7d85d61c3447c4d53838a191c6354d4fb0d255546904d47808e010c8344d339dde3bacc264cf399e6333a2c7cc070b1d34764e88d051a3e1494acf4cf38a4a33ca68dc9d10dda346c68e8565070221dc25e8cf3110223bc9b14d1d9bba0e946754d1b9aa60e946674ca9855e1b9262fc07907192ff60e082572909097e68d872d04be317c5fe870519520a34289944a9a37173c396825f1a36523cbd94d1b8b9e1cb417b825f17fa2744972944b016657fc7de813120c133b617488f897fb2c3c3968c5f0a8a09e44e88bfd05ee173c63191710f4e13c46a38db9014a09848654bfd84be15144e8828d25ca02cc5fe8cd393a22df262fc9d10e5a14d462f87bd2356328669d85271aa5317e4e8825f161e14d4396854504f2317c396828d05ee173cbe297b298bf15144e8825f0dda4b9494280b317fa317a631c72d05ee173c8ba4c5f98be354a5fec72d04f202946dd8fcc97ef47cc40a49819aaa377c9188cb28fff34ec5e0425f8ffe097c5fe872d0f16331c1a382e913a23414052835922d63f1c4bed4f30169097e3ff870d0dda0d0c12f898112fa2fdc17482852ef61b3ca89884f11b2125c24d883b06d21cd4145c73305b6069c27992f92c3d097e39687ff0f16318cc37828b04f2097c65487052fda328212fc7ff06861cb43c5828b04f2148c12f8359233120be1a1870d0dda1b3ca89849711461ce4670425f8dda27441a1861504be191c0e2870d09e23384142977b10960294367886b0c2212ac20a425f999e351c24b825e851707143ff986f06862744376882f0c8e31ac1458543191d0a2e3ff83430e5a1e2c14587c118490a2e63187ff0f161c1437689d1105e1c343258359093e0d0c77f8cd30e520a2c3728ced04fe0a4427796750d9e346c259907099a70d0c0e2864718d6150c669938d1af933b68cc8eff0dca09fc36784ab095a465483896b301b613b2417c1c5199e212c41786690cde33b2666c04500860b22635c66f07c6545a631c7ff0e5a1e2c3de8c6313a2341468f85251a9d318e3ff872d0f161ef41a18c2586b2467260dc6452ea91ffe4e886ed0e5a31ac3ff8abb1aaa2adc6908c2b19ea38c432381c5199a1c4c17482852fd64e1c41795911966379c42488470b7e069c12a82570e0a192c437881b1076228c6368ca905b21ce433d852309e61acc3eb8463014a481c4028417070259c23ffc7ff16d22f9619f8b528fff2744376872d17ca34145fe8cc705d21ffc1768d1d14ee0984291836910aa214c43788a30826318a3ffc7a70ffe45d414c82f697cb306c6998db717ca2fdc61282e9050a4dba6dbcd33183609d43968db72fd609842a28ce104f213c48a24db799de4bd46334d338cee34ca60dc6831a661cb42a28279183613c48d3879d2331306e60d8db89a671bb44e88d330e5a5cd43ff8545053209e4bf68db69a67300466797eb105e56446a885bf04aa192c3d386b0999b1bb4ac5884710620cca3ffc6770f4e1ffa635cd331de231ac3768bfd1a3e3124663852526c60ba4970946a98d731ac6668c2919e64bd612b9590999b071c37685250c864d8c47888e91036123c98d8ed325ea2fda635c6ed18d63114666852510524d8a778cd330dda0884c278d21185637b467a852526c65fac4144d4f8a6a46aa699c9d10dda34146a98c01287623a42479387199d34661a494d499db))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec42288fd107625e41a6878b0e261cb4142830105ee0ba416c8173251a51dc8ba916b1dbe0da40df87bb06ae095433d8129049a3ef409596a52ab645ca5f1d74705b60b640ce8be2a63b0db41c7530784d21aca97ac64f0cf64c1a642c66f1909493e2b78681249d4bae33a981ea5131acc21985bf2b7d272e46d88d90f9a47cc4e543f38cf20fca16fc04f009a0b7a5f1c8fd11461cd44188bf905461b3c1528be309961fd446a52858c8651e2458c80111611e163828784a3d71bbcba34d818dd65712679c659295d2f8e09d8be299330ba416d4c95839e19ec134824a931319ec126497992f2262461d8ba6992718bc1264c3b8e261ba49034c118b9223b24bccd73131225e41978b0a92f325e437789891675127627a89d5111e001c24e426584ca04024bcccf312f1302e1ac917a97c7204440281812802055a4bcc713069a0a143679513114620ec5fc898912f230ec1978d7318262f8c17487392e720b6c16c95af0b7e132c0b98c11040a302a61dc7131876326c17487392e720b6c16c95af0b7e132c0b98c99040a324a4bccd730d120d3414287132a26228c41d8bf913123254197897512f20ba4bbd87392e720b6442783c9033a20ac1b44c958c96262439682f717da4bac3da8c949ae75d0c9958901266133ce389834d050a1b3ca8988a3107620c44c482e52e8e0a9439a82db01aa0f2462ac4cb15412b4644787ed0201277e2978c9493130d34389828506021bb44c482e92ef61b3c679889f109e23641b487392e7213cc25585bf066e07261428713069a544c41d82db009a0b640cc972b17f24a140f189df0f9620ac40486632b5e212c0e4818093bf00f44ef858313ba2b4260fd69123d5262697d92f50dda0d34389828505d25dec3678bf92a26213c46c849710760da439c973905b60b640cc84f3095216fc02681cb0a5e4a241978c55183e4cac4808a67131220aa60fc1cb0a6e617c60f4c5585d20d3414287132a2620ec16c817317f25fac0e2884b0cd219bc6c08d73040a3152966c6ed0e7212a425692cd056a4252944c34d0f161cb418082f725114bee29c81caa5eb4bd438281cb0c96566a97ac1cb0e5a0bdc32586ed0f6a4b84975c34d0f160c04174977b22f623641ab97390cf609a497552e186020cc2966c6ed05d21ce42549192a50b1c4c9034c598ce23162903c285069a61fa258c4b1095e42128ffc1cf0499081639486810b6d07d60fa82050c6131663378c58a34f16fc35b51a58d1a5c84398519588fe1ada8c6c6750b7145160df82552afd4486331866f172531163768c44a197195c29887869f9b074c139458f8c921c1c2c74fc7ae565d227e0c1c71dd53c8e3428dd49a2315bc6884ef18dda61d26a9c0231aa53bbe32786b09dd70c1498e8772950f19d45434e918a4a3222718c6632e75376641882a29b7719346dd4dbd8cea0b2a6ddc04700825ea4a754a438dda290a6d4c6370ee5354e03380f89a6706e49374d1f851a0b2406e95829a3b1594a3d94449a37011c020843a9a23127ca484cf385ca0d34142870d0ece544c30a980a99df2ac45334ceb838a212a4c0c98118553386072810a99a74d8c94b92b0999f075cac44cc78a523222658d6a5043132b642287cd29560c12650c5292159323e12481b127f132368ff95de950f19245434c898cc6511a642c3e32f9131f637693f098d706c40c84c638c821f72624c56f0bf23d5a622c497306530a6078828302a652d441982a6882f02941c0864126d221bc40d9291082e5f4c2df84632ee92fe61a78671038e54425f7c09d02492ac62e885650e1a1d9437688ff11fa4da4451982326a52a1e2f286b0950b19cc1f188b893a3192490e49cf8c8a595a260c8ef110213024e5d42d0ee525f627891b4914f47cc24795b6906f19bc3c6482f8b86237a3ccc64f0435176e2b3980e8b9f170ca5a449b8cd2168a24cc1c50c8a4482199c5d11bb10b2e38884f1092e222c45184cf286a48fa145c635116d097e369856d24d60b0a0e5c28b0b9e1cb419984990396097c19682cb0f82318a165c65901ea0cb416582f7065a0d748b5986d2f2d0b2e96f81d325ce19ec13483fb2ed6086ca8d91eb049a033491982cb0d6a5d04b8544998e5a0ccc3de828b13a214d46508cb08667097c0e5828b0e5a613c2e78b3d01e2526a0e5c33303963444278849705163214175872d04f21bb417b8d3286671cb40e5827905165fb45d541cb8396331c396828b05ee32144e88d050a8a34841a3849918920d5c199975a8933097c3cc80f50cb2072c66385451a420d1c38981cf30123424337929f11fa20c40e5828b190a331c37694d085db14949b141cb8516173c39682f70a8a302417681cb06ae45ac199c72d0516173c17b917b0f7a149cae041cb84be08843cc80f5039e1964c0485451812078c37681cb30de2aec55b8cf50e263c8c199882d106a20dc24788e32702176c39c81993025072e176828b0b9e1d9c37689cb139e32cc63e8c8f0e1a5dec30a82850cde0f8ca899353109e2364b9595170932126c1b497390e7207240e587c5034e13cc3e547998a8a0a2c39687bd066a318a176c28b13a23554c378c888517097c3968ab10e0a196407a842b065e1e0c14594432f7e145428b944d0f324d1c3e0428b9562097c215852313a230a41458d05198e344424b84f117de) (q (ReplayFast.packedGroup 6 0x335431a86e72b7e361caee87192cb1320631a8525070232041764d879b0e335495888fb0f9a587a6c3c6632cb623ec3e6853919aa1c04382961f1b0d596e3c687190e2e5966380853719c958963808bd6ac3f14a4a2255df8cc61e4aae2c2590461567eacf95c18e0214ec5df55bf8e0a1c045ee55b78a761f0a640d2af1901567e3808bdeab3714946e393650ee53356380870719aa2f22903c719240d55fe09787c2a9d319ec9264cd58e0e2e7c0e58cd528b653a266ac7072afe23a48f9870d0f1a1e44337853919a956461e881b70c05562e18d97d0ab131a8431852878ce2071c1a7928728b555fe1d2870717995556b5d86b6aa67502417654eb8c9a4b9a2e6c70f29d620ac2e684f30e6154462969216a9e723ec3e6945a99ab0d1c66a54ebafe617240bf8809234953a638387051795534647f88fd26d2228c77854498e1a5124ac34c5b8cca199c62d4d9d9b3e36b42e18da698cb367463254cb91e222d4b6d54b58f1604ba6fac5c90b8237d2a57c6ff295d079e0f38414a95f19dc390858ca95758942f054a58dfa4f72778c70d1de14f3e1e783aea65f1c943ae458d8c9217bcb5493cf0b1a1abc9978758a93f0bac1b4549b8c8614ac3b854918de250eaa47c3db2d59521617586ef0e654fa629393e8a8f7098413254798e2e4bcaa35c6fd0f624d6aa31c2810df6233aa2ad1f31a3150d62df8dc6901b06b40a4823303151fc60cb965880231fc44068010a85b021405c540f840e5c1a9ffc2012bf94fe608481050e4a03929f8c6fd0f01431637788311146542486291eaa7c30d948bd5377816602d4bc4851f005201d407c8be89df7032c13e4ca7906a327a471c64d0d661ac423f87bc906b2d1c65386ed0e5a0bdc1748281299e0a0437682e90e2620b441a88e30e72072c0978efb1dee1f7c254852f2325329e37682e9194e4ddc14097aca6ef1bb46618529226250243b74ca7a6ee329c9c6c53703954dde0e5872d26c60bdcbea86ed05d21d8c77b980b11de51629b1c12f0f7936ee1f78dbaa6630fac239843283bf02ccbc481df064937666ec88eea62b11cc33c92f6a6170764a2a52fbaffe57ea976d77326ca5112944c4392e0e4a22658c67b039e09a4658824ca5d7005c06c8ba89817193460552cdb04e4e1a2e7c6410b9d31262b68c4884bf1b8412f52c9878660ea948c6532f194a361a4977ca36719249754fa98e2e62126ddcfa91b7545162b698049f7b1bdca65449b8e2a126a176c6f305d93ca632697a89b8f1bdc9484da38c8252d26cbc32d262932b6375940e853b1bbc14e4ca3807a59ea62ac5bf0b8616d47014c3b80ee180a612c64d0d61305e2e18df2981f1c9c8d94c0d88fe10e421a953b07da5aecaed4c0b88fe1ad25f6c46308712f8e38293d88e5701f43954afb8a8e122a57bc881114631124efc34b1655263e3288c0692f301c4022804300de0bf416048778bca164241cc075091520a603c94628e5701d4246461586f216fc9f04017802e072a1d2c53b0395005e29d81cb002e1a2419f86ed050a0e94294876f11d24ddc41443a5874a03645f043a581b204bc00b833f05d21cb4180864b0a5e1e0438282f71815005e00b81ca870f211416fc1c70609005e29d80170395099631c92ec802f185429183a504ca005c41c4265867e1bb414282de802f0c041328615066e0cd419f80d9050a0ba41d2936f0a5a1cb43dd92fb15f62bdc6c58d6f18f2005c4508465039e09546fc97370caa5f8ca3389dd02ce1a04016838704324ffcb62918a874b1854296852304ca4bec37680d91c0e35a46c2872b074a1b24964483984ca1cb43dd833f06023092395c0d904ca185429186ed1c0e20a43b746158e5a09943dd8615067e1bb406c83010a6e0d646eb8f29092e13c443b42df8ede32b4474883911b6123cc2f4265839614ec06c812f25f60cfc17486ed0e260a14132852f28360b7c422920d28ee125408c8537242e371c6e98d791142352a16fc6ed11b614dc16f8bcc8c2b0cfc17486ed0e5a0a1429483a5195a464c8d588db259a0bda16fd7711ba50996376930a83930f244ea40d981b24cc208dc2692e15036647e883b069a0a1438982e905b2228c06c86ed2e72067489882db11f621149c389010fa22fe4a3b836930be046c13240d983920b7c29788fb108a4e1c06c8c0c85bf23ec422938701b207244bc8a7705be1bac58842df839225e416f878914ee23f447d8845270e0364451861485bf23ec422938701b20724373870505be2fb230acc0f2ee25d8206cc1c912f2196406c86e70dd61bb4377878905d2277c29791451b2d03660e480d903965ec447e82e901b2228c0e5913130de072432c89790e5614bc29b878719461ed4bb88ca4893b0fd479140d991fa228c39c973907920a14389834d10760ba416d88fb108a51dc36780d918a90b7e47e88a310760d34389828505ca2f8a0e4cc3b050a1c4c1a688fd10760b7c48087d111f6211445182e9270e0b640e4898f182e2fe41b486ed03325ce439c985f079220aa0e4d28d03921bac3768da2839323f4451883b069a0a1438982e905b224043e8836903320b6c47d884528ee035c30a8fbd05320b7c47f93690ece5ce439c93530b7e0f24265849d095607229a3c5bf2fb14a361748fbd12f2451648087d111f621141a6928d228a0da27dec9010fa2) (ReplayFast.packedGroup 6 0x472a401ccd50236170c2e885bf07020ff40f38705057e381c70186b70cea1abc3278c370a3e37a22ecc5c30ba2381c701867518a90afe29283e319aa0e0431e81e702361c1ca2288a118b223c49b4886f1b8e31f420a85bf03960afc27185d8857f33540f387050e024d8c1c0919f057e04c484245d98da214dc6e996d71b9d0b2e08d87050596350c0f381cb0a7635ba165c2cb03ce176429d8d3a8bb314a46a242cb8596079c5c442cb96f2046c66a86d10cfa511447782cb0a8a2dea0e6c0a51f7d04f61c0870d0cc61744abc9137113e4da48f988e1253e0d84399408990de4da431e856507020f8c9428dc71f7a105409e8c570bb202240aa8803039931a61fe838118d131861a78b2e98b313c4442c38105da2214a284c21868e3914b9c4c058c7a17448268be78cc61c3447888ef11d222d445191f30d1e1ccc1b08a6695634d941764a3d86a23222501d1f325ad27fe1a38b4e906f17640d09772905f23a4308d1f31a0117361a394948467190492841e78c2237ac08d8d750396335438286e70da2079c2e68233106e23f45f386810596301447e88a32ee214dc673423383ce18446f5811b1aea072c66a8705046617366938d4109e23162119c1e70c22046c66a87050dce20dc47e8be71146173411997711bf51736110883711fa228c47f88b5115e18446ba811b19aa1c143738b59140627fc67d86350cc617445589449257220bc9f5868f028217320f3c1e7106f184408d870d0f221c141a38b5c83cf28f4308811b1aea072c66a87050dce23fc47e93691102228c0f38837184231842e19401247e5932630cd631b9a193423f852d07de13c424b934d086530861c08c7d2912373241bc11b271a35d2119c5c32e71079e41b81e7023635d40e585370da2046c6ba88fd1b7a18443828ce683cf1b4408d8d7511fa36f433a88a30396184438387050dce079cb9c85bf0b6a138c6a4864d0a5a5ff4aed41e78da2046c6ba88fd1b7a23fc9b48a3d0c22072c3b28cd50aca1c141fe863f07023ef40a782330a7214dc61081e71aed316629b8d1497cf184408d8d7503961e2c66a87010e0a316463083290f760d745f3827522aa0d445ae4c6191fe184408d8cd50e0a1b9c33888b526d22f6431a85d128921a3c12c857f05c2095458b814f05820854bdf81d31b01316647e88a318e6174491f853718c120de3088deb0e0a046c6ba81cb0e1a335436885390a6e342c68a866f106e13c424b920511fa36f46924a3d9aea149c66a811b1aea31643088deb0e0a2f6451e8b7298b35344ac34a3d8c221c1451e8c59170d352629b8d4898b3148c08d8d75039611fc3268cd50c82078c308870d0e0a1b9c36a86d30a720fbca8892e7086631641bc878d11fe4da494488870cea170c5e94c058a6e374251ec6110e0a28f41948b16947b1e2c38286d70da64904a2592ff06ba0c6c33d924d147a489460252ffa8862c5a308cd750a521b9c66a811b1aea4bc4386863d1bd61b4ca22949511e223a419e8349068e21bc8f98b5716362d24ac3878d0d020764a218b590c224934581930116954bc631e870d0b864c4447f88fd11f64da445187cd25c76154a2252258c9e562a689c5371a2537ae08d870d19aa37ac82688e923e656326f5c11b01b235d40e58cd50e0a1b446f588a30a6e339c278923f1a82170c5ac8dbd19f5488e0e38dac9bd70d0c47e94c49b0f575c47f4d81ade25a826bac705174e046c66a863d0e1a1b9c5ce95dd0a7219bc5c54d418e1a561ca7a8d809a030d1c4604cf1a52e1e4a634c5352395079e43783e303ce321262bc61903cd309e065952286f7070417c411d8a5214ac6a0411b82361c045b88701174a56fc66a904d11e221bc9b4811d0a560ff4ae0863d1b0e1c0438286e707023ef40a7823318ae1ef41bd8c2698af361c08e83fd2b7e3354acf904d11e24da47de814f046618f41c088e923e621bc2958701162a029420a86112cb504763808b852b7e335408e88fb15eb1f34826411d9b0e193436983ef25ce56fcacf8701023a31a4578c34925fd047608e834916590dee20b80a5244508ce0e99514823756fcae08cd50c7a1c043738c57023637acbaa8cf0823756fc66a870102360d0c82688e923e6047629c853725e24b8c6ba411b9b0e19ecae087070e021b4c3688db3025e046c6b6864d08fe0fbc29695db1816493421981bb0466138c1eb85bd0bfd046e38095c11b66361c33d95bf19aa18f437385250702566c3b985bf11e221bc08e8619038a103c61a8463023504763738cd50e0257046d995bf0c7a566c292877311e24da47de81a311d2123c4778881070234040978af515e2361c14c8eeb06121b3426293691f7a21bc20b811d025a0dec1444d018e02570419f8d0098af570466a95bf0c7a1c04373967b18ae0d041a18c7698af56fcae08cd50e02413447491f3244a31dc29c92e318ad4896adf8cd5209a23a424795c10c7a1d8c2b287010dce1b540e3846b1da60464a888d6d150a4892b3dcdeb30ca11ac63455158c9e5efc19493029b5b1d9433783e32a29361eacf87011b0e36b4331967b2eee1c0466a87051b6218f43739748acf7567c3808d87068e3372b2cc5c117a158962848b5a9bd302947ed4d878e0a58943808d871bd1589666a961f2b3e589433188e923e61e3438c870116b5361eacf96250cc6))) (q (ReplayFast.packedGroup 6 0x4bc6da54f58db21b4c3ae86a70eb5537e022862d0c3e086c0b180cd01013a5674a85791d9d5376213838ea9a33a4c2bc8eb6a987187c31286b10ada4d8c6d254a98b7e187c31286b10ade1ef40979394a93b30d42e18c2ea72b36ac2e18db2a48f4e548264eeda8765d2cbaf4df99d5207a47134c379bf2054c61b4ee99c4e5a2c1264ee79c9212e47674d3f9a7e3d42486ce971dda3ba401e83c509f2225497c8051009e24347738eaf0362491aa4ac56d0ade51be03c80770bf951560bf859e83cf15bc2b881e6a89315bca2454518ada15bcc165449a83a17442e08e00a83b15b42b796c11bed4fbe3458edaa7d71b6436987590eba15543df53e78eb21d7427d87bea7b315b42b9820126ff06cc0b54c3382a630ca9a6cea70af23cca99fc43907254cee70e81291d094bfe3ad83dd25493c2e0718f0aa5ef1d6c971c3dd0bf94b660978e3ea58f20a4949c3d9092148e691c8bbea5130f6c68e525189f6530a920c6230c521ac291cc1cb1b3548a609581351f29489609981351eed48161ec933aa34b4c4495a849aa33f072c5df517f8c8a5a12411c817104541ae1a4825d22a94126078815320910c868358320a26f37ac7f54f9f80860104022904902623e7a530c1cb14c1444e32a85e72e2942b6379959a9f8f095c13089b09c8b515446c4e07856a0bd26fdc5f50bee02026f5c13102524254a9290ee9bd30e6c8ea4dd79fc6439c096908c9ba719bcac24dd18dfa4f625f3c6370dd22f9cb424dcf8bd260aa6ded47f30a60a9a1bdc64506f5362e38c83472701361653886f31b09294e5298a510069361651a92d915b9360e37994da9b031bd4a67985328b135e69f380ba9aef4acc00486e5094a572401a4d758efe1f0a6b7c0af016a193cb484d6986ca46726b2cbbf1ac7072c5ce418385aa060a6a5c0592d95346e31786231a35352632c87888fa75a1c3e9975e869719b41a54d438ce233626a0c659065a074ca6f87889a770d348564c6390e2318a69cc8312a25349e12a824895331c6c54c4851801218ac1fd88508d97125c38b86ce8517159414546c98aca18f4963904c8d871b2435e86c30d9648a2692c0cd248934762b7856d0bfd345617693651f7933fe378975499d30d0c66cd11319b21b04a874cd9a53e1aec8894cd5869a57a2639c6370ed9318e2b28767038a318a1a5c34b273a05f49bf822e98d306dc0b54c55852607741934affad2202b2558c64b0f052a66335929294af1df4a37868e947f1c5caee48e381f657fca6e489d868a5cf241bc3292f7e0a34a4e97c127dd1c1604880348a7b1b3436286bf06865cac7e397310ed91206004804500860b1a1f4c00900e20114021806f2f250e9693585bd2b2216da1bfc26115fd08ce00b8b5c8237074c19492388013046c00483a504650df602787f0859719dc97b42bf8b8623b2119c0090a762e72004c00911c5079e1e883ac83cb159411941558c9e52a209fc52d07de1c0421d84812db9002638281e717c23354b0f811b057e072c004871311de228c91f81e7147d002666a863d057e1b9c47893690afa0df41bf9773007a046c47788a3247e22d447485d90ec6079c2b2829930aa1cc439981cb095620dc68e813f05962274955868d0012055423483e910ea2a643ec4155839648fc3b181e50a6e2a62004d773027e20dc01e80090fae201495c815487d314f452b41e5807a46943eb87c5100a0fa40aa81e51171295e2348a57267d227647788a3057e046c373973911390b2e08d88ef11460afc0e5923f0596079c8bf489d85960afc08d88ef1146072c91f81e7113a199466c853d19d122760f38cfe85970afc66a8c550bb2335462a863d15620afc0f3811b0dce0b2c6b2870f0396227444f88d911d24b8a44ec89d03ce2ac41658d65057e31a429b8d4a98d323b429c8d3898ab1c140f3811b0dce335415f8ab11ade371c9b488e12fb52ac608d8ab106f2200c0e54ab18236072c558862f0c52193415f81e70236335438286e708fe14dc296843918aa04bc6eb8c0b247e07e44708c3726d2221a62ac2bf19aa1b9c62a4ab18da65bec08d924d0cbe19d40e582bf03ce046c66a87050dce14dc40183791562315631e857d10c223bcb0f4ab1af9e362a401c64d08fe1c061f7852d086517665588dc6839b0ba40e642bf823633542e881e70e0217644018d690b8637f46d785bf18b2374c1d482bf1b091c0666a811b0b86079c3808de519aa046c2e181e70e02315429c8d8298ab176466a811b0b86079c40187011aca0afc6d547018e02238c2ec8803059614e466a81e702360afc62c85371af1238e0f38ba88e031c040f38d9a8e0f1abc35880cf09151c0638386d10cea16fc2da84e310060b2c66a85d90e0a149463487010e0a1ef2450d15b0af24422401c11b19aa170c0f38bd503ce046c66a85d10da216fc40185b50cea2f6a401c803072e046c66a85d103ce36bc2ec85290c7a1b9c3b988ef1116379c29b8dd311071c44a0e48038e0a1c042df86750da24dc41f7864d24da203447145d98236079c3828db50396079c382811b19aa174470385c31c0619d42df8db5025e576c6b786d11142149c4418d8b0e0e1764271880291070ea46eb84f10e22220a450ccd503ce1c1408d85d11c0e11fc6b787070da217642718db50a4e33540f387051b6a11fc6b783810a9e) (q (ReplayFast.packedGroup 6 0x15cc14c82f1031e11b4458cf031d363acc1e185792ce222c42f147db8f722a043ed8d9a953705e4a778a8182f2099c54087b50f6e4d8c45e4a818f7205e413381e70db2189430f86d3140f1ac43ab964b0226563445ec56d0ade4e546d247b984ce079c312861f0f721fc42a986ae8fe3045c312861f0ea6157cb2586b28f73045c3dc875305fa01fc28647b9822e05e413381e70db2189430f856f0ae615c436986af0d621e0caa281b9019e592c0c7969b2d321e3c01a8d4b15d23b142cd8f4082f3099c0f386250c3e3d5c0bc8753022e0bf4b25807f0d660e3e2af850c82f3079c7ab8f3504ce3d341c7817900fa0bf43db8a071c0e397425c8d9a871f079c78b81e7035e3b0c0dc8ed7036a3aa479a8f4d0c4a18b42b787b914b2397425c8c19071e07a47748c5c8f73079c1338f4d1e6a079c3dc8a591cb91ee60f181e7035e3b0c02781b91dae06541e0803f0d1215bc25c838f105505e60f38f351e9a0f0401f82670d1215bc2b9818f1d86013c3dc88bd03c6281c0bc82f505320acc3f88ea882f3013c1e0803f03ce0b842b6856f0226043c72e8e73097236946d58cdf1b6a0e3c0bc82d71056491a4ddc61f0c5a59a4312808104e25c2ca6f8216917b079c45e81131c0e3c5a45ec1e70ae615b40b58ea90f7215bc0c78ec31e9a3d5c79a826705c2397425c8da5150629fc6da8c19071e054c62e8db3193e0bcc040826d1bf11ee60f38f5704ce1ec43da923889f332bc75942678ae615b413381b502d603d42e282b309f21efc78d44f989f2099c2e282b71c7e4b6479b958d1cbe12ec2a68f5489f3099c2e282b3140d099e13389bb09f251243a9856d1c7e04bc3df80f528a209843dc8e9b1e0615e46ef47b994b21dfc45e88a92c2913e64dd826703ce15b42b78f350f7236945408dab19be18d4330871d15361eec6da872d0ea641347a688f1078222bc45a84f9256e1a3444a81792d992a6e0f38f1714fe2a0cb2447b983ce281c52c8e5d097212ec7a68f510ea6156c3bf87b894b30ad4b0c4a0783ce3c5a4ddcde704ce04bc6d7426783ce15b41338df311a33d5c79b85791d55099e133856f0ae606e40c781e70ada3d5c79b8eab1d8a51242bc93d51be2166cb118f4084cf079c36c86250c5a15b430f856f0ae23d5c79b8eab1db615e456b8df31be25074345826104ba4f547a48c2d18de045caa2826724b63b14126859b2c863d020f3d4f90ea2079c78d47db9e1e3c0c25c8e4e83cf06f40f391f905ea15b42b7940307b61754a4a92fd29f21d443aa82b50fb622a46a247db83ce1754a4a81bd23f24bf4a7c82f5056a0acc14c87510ada15bca0183b50ae6063c75587db1db65954762826106f922f67738ed08fb7079c2ea9495037a47e497e94f90eaa1d44ac68dae84b737cc6198cbe83cf53e43a8875503ce3bcc12d86d90c4a18ac36f856f00aa014c02c8ae908c213b452c93171535096ea7c87510ade15cc0de818f1d8a096c3ed856d0ae6079c45e82690ade06f40c794f90ea22aec3aa85712d7656342df8a7f1832369466f8dfb27160bcc64f48bd8fb653e43a887550ada15c4b5d95c88fb7079ca7c85f5037a18b4370811324de381c136835d188e0c7c625833f1dfd096ea7c8751037a18b4370822104b601d43ed8e0706ba0c7caa347dba9f21d543a8856f0ada15c4b5d958d071d096e2b794f90bea06f4937825b071f36ac0be8cde84b71d443aa856d0ae25aecac641e7a9f217d445e87510eaa1cb42b78573037a063c312856d0c3e15c435a8c0b2742121c1c781e711a226ec937825b0fb6281c0be95c0940f15b42b894f90bea1d4445e862518160e3c0de861f0d6a121c2b78573031e1d549d081e711a226ec937958d1b551f6e2b6857129f217d43a888bd0c4a302c1c781bd0c3e1ad4243856f0ae6063c3aa93a103ce23444dd926f2b91096eb2a8ebf1d5a3adc75c8e470782014425c8c5d09f2096c3ed49bb8ade01545038ae9137658e40be8a9b1d7e39842668eb891a315b4a7c85f50ea222f431281bd0c3e1ad4243862d27a249bc3aa85bf0ade32c49ab82f52ace4cf45028ae7270a265453f95e10e3a234450d4cb1a9f21d4445e8625181606f430f86b5090e18b42b78573031e092c12693a105e658bc6588cb306b218b437093cb064932ce30f86d327ba0cea658c61f196122f6a7c87510ade15cc0de818f0b7e1894316856d0c3e575c55c8abd1bbe33d445e8abb1bf60bccb178cb3271630ac1348219049a5a949d8951a95771894316861f04da093406486b4917b52540de8de729f21d4445e8c2b04fa574245ec1bd23f20bd414c856f0ada500c1da8abb156e53e43a88573031e078c76287f11e3622f47554ef38ada15bc1ed8ef2ac23043cb4d9404abaf0d742b78573037a063c6f28c6d19ea0d14b085547aa8e3caaae4d58d18b95706ac68cdeab7f5a6491a4997932a265c6fd559f826204a4721559183763472a4ec56d0ade527461654ef8ada15bca77537f8ada15cc9bf540985d65cca6fcc6250c3e1acc76b856d0ae601dc066816b1bf136ce2b6856f26c636946d58db3281241326a2c62b0c3e10dc7a48e291e6e3514ac6d62d1cbd42b632090aca8135024a004d4588123512ac5c70f2de956160d8818caaf31aa477c4cc380e201b41394c378ada330c61b8e9aaa2b01e403b8d1caa1f) (ReplayFast.packedGroup 6 0x583c74a8ecf0786329c56c86892a05056e1b381a70db216fc0bc86d3186a1d74b07815a986b16fc6178c350f75056e0bc8ee5078615b419b8adb03c63a5ca098ad902b52b6e31686250ade48cc56d4ca7a5b21efa61bcc2f02f21ea43dd8ef5186b52a4a614c2f82f21b64312861f0da61d643588a9a985b04bc5d44c2b808615cc2b8809701ba00d25f9c30f0669281e312862d0496305c793487f8f6e31b2348c2671661096e0f380f504b60cac616869106ae21fc13a8ecc8d231a446168bf303ce096c19581790db215bc3698a07185e48cc60b92bd0eba1eccb078aa50ada0d9c74a8dde940f0cac07a8c4701ea05e436c92bd0f663484615856d0ade4e1c4248de5116a377cadd8de68d2330b45f981e704b60cac07a82670c4a18ac2b6856f0bf2281c1748f2718ee37dc6958c351c022f5c32093870e3a198413088491dae22bc45a823d0b3a1a4471e83970886118c2308d88985b2fcc61687b10f6a0ba45df4c2f8c4a18b456d4c2d97e6079c12d832b01ea05e436c86e10ada15cc3698c2d0eb2502c3ad85f718d2305c16381152cea5a6c55d83571e5530b619580f502f20ba46958c35038a4e1c424881b185a57e42b68df70c8218ac30f82550d5656440f797d307ae028c21b8d6c985b15b46fb86250c3e1ac435793d90ac623425f9c1e704b605e4771832b06b1096e07a8179186e2fcc653825b2bf21ed4615425b81ea15b4616856f185e05e42b9816f1d2e096c2e08ef50bf23be407a87b31855329e07a856d185a15bc61781790ae605bc74b8ca704b617046238ef4994f05e4abc80f502f21b6477a949d0f624af25f9c56d01ea05e42b9816f17e613e464fc56d17992fce61b817901ea329c6608bf30f623be25f9c56d02f232e45f9856f197a32fc2e082611dea3b1c623d4952e4530de1718b46982f15bc2b987db8362063a0f3ceff02f23b7c1ac82e302f21f6c370862d064a3b7c0f386250c56187c4f193128fb71b8476f856f0da61f6a0f3c05500ae079a56dc35904952ade7718eb505aa39a23edc2c3058a48cc06d81e689f30b8c0a98e9684cf15bc2b9822103261f6c2b7817d17a9079e73382d51d6505e60f3817904ce13e254dca071ead13e636c86d32c1e58a43ab94f084cf13e460c81e704ce11b40bc960f2c5201f403f83b505fa1cb43db92d91d863aa47a6804f007a4be40978ea4950301f403f82f489f313e407a817903ce1b642b6856f0da62a0403c807d00fe0f5417e87570f6209f46f28ddf1856379c2e082611dad22c64588f38950358a40bc44f982f2583c0bc81e70db2189430f84f91eae4f5450386af2a8a58a2503d4490ada15bc5eb8c171bf913e60bc856d09c613e2432c86507920f1c7a1486590ca3d3227cc4f90ade379227cc7bf02f230640f38f3b09f2281c2b188b0940f0eec02886891832079c133846d02f215b42b8839307fa2adc9a049bb8ada15c4b0e48b19e8e166c75e47f187fa0e4a27cc7bf0d1230640f3826708da05e42b685711e7e3ae475083c9009e00f4b14839307a60ff49a08f3884cf05e4b078267036a05e40f386d90da61d5c3f84267836a05e413384f90f6e1fc617e85c580fa58a227cc1792c5205e40358267008e079c09785511c7e521a133c1b50ae615b40b580f50b8a0acc0a7817906f230640f386250c3e15bc3df87bd05e6099c27c87b915fa380c68189bb07a61acc1348c7902fa0d143edc35d1d691ee631e86f12dc2511227cc0f51501099e2b9856d036a05ac2e282b302f230640f3856f15b637c44dd83cb09f23c5a0bcc7b902f20acc2e241798f72099c0f386250ada187c0bc87db056a30cc17b81b90d621edc6ef47db8fb615b40bc8da5025e377a0bcc7b90fe230cc3ed856f02f23064a6887b90fe230cc4588a070b362a6a619c1131c0d1fc60bc8c1929a21ee413381e70c4a187c2b781b90d621fc4503859b19fa36ac0978c3305e21ef4700832b25d62db2619c179183253443f88a070b3615bc0f3861f04ce18940dc86b11b5633f417082f7197a1ec41408d811c051fc6312861f03ce099c0dc86b30d6201fc3dc856f0ae21fc445883af056a21b4b1c4c198ade15ccb0148b18fb615bc4588a9b9b5604bc6f248b184ce1f6c0bc82e10b8622c454d950f0f6e36ca54dc7db02f2170c4588a9a95d315bc2b883af0a860eb254dc26702f215bc2b88a81269a14d454d83cd08e60eb254dc1e704ce1ee417086250c5618b4370861f0d6610dc12a8207281e0cdc1938bc1067a491a540cd9b0a5237b2458c2670f621ed45df47f18ea61fc4b1a47db8f7205e413381e70db218942b6861f0ade15cc36986af0d6255140dc80cf27b2063c45887810fb6045c2ac933d29a237942cd8a071572352a3edc1e702f256343ed48b1916256342b7857303ce187c13386250d6206e40c787b927b21abc06786d92a8a05e42b681172c965a6cb4c933d0f1e4acca688d4b15d2166c503cf2d0af23a82458c7b903ce187c13386250d624f6435780cf03721b64aa281790ada1f6c08b88d126791f6e36c86d30eae22f23dcc17904ce079c36c86250c3e1b4c3dc8a0702f2099c344862d0dc215b430f8a9b0e5a1ec43ed81132c9e2a0417a8195037206bc9298217064a30dc7818e9b11621bd42bc8cf7185a4b346914a818fb6593c1338a9b0e5a05e434481e70ade)))) (q (q (ReplayFast.packedGroup 6 0x396a54ac12b0266390a2e3ccf50dbe219436c856d0ade038cb6e84ed1cda03d467e8cdf196214a46e28dcd152a171c2e196d29963337c0f18cf719ea2194312856d0c3e15bc7aa8e5b007603c4789820d281e3a9c3598cb11a7e068c1be82e11b7237046e496d3282a04ba67eccf51b9604cc6364cf79e8a04cc72b4cf59e9604cc72c4cdf8db215b42b786d31b22363cb1d8d951b1a17043ab87b71b2517162e2952526192b062b6856f0ba217245604cc19d0204ac78945c58b8a0aea57ecafd057532fe26689d4997b01440278eb898db31b479e4cb39e9a499479f4cb18db21b4c3ae960d1a7e2f5a550c0d715411a462b6856f0d2132be0de926e994f0af4b174c9fa7de3d5a643c6250ada187c2b785f92b221ad263ccf4708863cfa63bc8110fd131be2b6856f0d564a92636cf4b099a39c262ec497098931467ab93ef1e91312e2b684e2988f15b42b883d329b91c162b68571012210b4a3696b681c70154071870495fb15b4702499781ba58a403e80f68577265c79982bb261a265e57e899698871b6436f805500b213b2620c0532919265e31586df132e3ccc29082bb8576394c09a8f031c3a503cb498ecf06ce3b924cbc9971aca0aec72986d90da6144c7428c412cea04a47818e1d08520334b4a875b248a1d72620c5131d0a265c0148dc3025238724cbc2bb1ca618ac36f861f132e3ccc2908433026a03747658e1c932f3cdc6b285131d0a3c0c0948e1d1e5e0aec7298c411e620f14621899701ae311c5688aba988f15bc2b884c9099a5ae47964c438576394c36c86d314b21d72620c2bb1ca61d4cb3a8ee5005202b4b1f4c37885214d261ac56d0ade58ca617d7ff246930ae214971e97ff014c6154abb89ea072c27b42bb85763b9455d963e95fb154479b4abb95764d84a078f028e0b15cc2b880410e092b660d6823b25950aee9b082bb026204cc70e97051e65286611e940c857700ec60c8eb7009e2b64767819906ca3c7415d8221045238d4655933b15b23b3c60c8eb70076013c0cc83651e3a0aec1148e35044250340628aba85773cbc50c82bb0fb21f94315861f1056078c57e8f371e063874b458e3526fa3a14bc4830f08661dfc19b4a1994323cda57ec56d0ae6078c0f4950b1d3d2b6655d8ad91c6a06e460c8eb7009e0aec01d856d0ae6498c0658e9f032e3c0c103940f04e63a14110808b15b71f643f280b895b32aec43f8f02957704c470e42bb876a0aea54dc5530a0d2a0e0de875525110aee2b6856f1e5e0f146f08f310eaa0aea50cc56d0ade1a243458f350ea217e2503c04f033a1f524cbc0db1cd5243637086d327b20b14a86487f811e02b2348c1bb0d5217f227cc19b05aa05fa12dc25315b2093a0f3c347188505e6b338ede82df170c2e08bd682b7056c0b78179182e2b646178c3715b61edc5e1417983ce0cf4312862d04b62cc412984f902b62d7c0bc86e104be25845a3832705c63c2c73182d71d5d13e6312862d04cf014c02b825284b72d7c1a281e682b72d7c0f383451662079c19e86250c5a15bc0ad923304964dfca218b5f03ce0cfc27c415b82f21b8414c816f16be079c19e86250c5a1b4c161826728860cfc50c84f90496305c0ad825a89f315b4691816f1a5a1bc431e856f16da09541348d290b821984347831fa55231ca133c1790dc21b4c16382c302de079c19e86250c5a099c02b8ad9049e30ac193833684cf05e437086d3058e0b0c0b781e7067a1894316824b04a6014c133425f867e2dd20b7c0f50d22097c0b7832b16e905be5a3857301ea15b40b78b5f02f2327c27c8b1884bf2d7c0f3833d02f218b4370856d0ae60c7c6918bff068a312c12f816f09f2321a12fc6250c5a1b84369825f05864dfc125469183ce0cfc5af4267985608dc19b425b9dea0d8476b41e796be21fc34881e704b6099c4cb8a0718da2af4486861f04d22b6455d86d90da605e43ac875b27b21b84ab38115058e0cea4cbc25b0d2221fc4868ad903ce099c0bc86d90ada15c43698a070eb21d6c35581bb0bea140cb5d8a45132e31bc55d933c948b18ac30f95ef086e5a6405649978db21b4c0bc87590b7e265c63c8c510bb231724cbc1790db21b4c3ad85030eb206ec2df861f0f1e2b6455d826926be265c57e8a83215a2912503c87f0d222b640f393d902f21b843698ef91d8a1ea416a82c701b639d2486c1790ada15bc45e85f9153522f636c856d0ade1b4c97f875890ff1a4456c81e727b2096c13381790ada15bc503887f178604bc61a8c411d2e3abc0cb88bd0f762b6c2fe872d292a47e43a783db121922f60bc812f0f6e1aa445e8ef498832f0c0f3825b0d22281c17182e917be1edc56d8c4706522d1a61ac1bb04d62b6a56cc56f0ae606b40c7487f84aa31bc63c924705c60ba46208c77065221fc13a4a0784ce2b640978c5d04b6079c19a8ad903ce1a449ec825b02f218ac36f86e10da60b1c5038adb23f21544a92852095b730d43dd4a0783ce1a4412d8a0695b3079c348825b02f21b6436987bf0f7a1aa43ae960f140e079c34893d904ce15b463783571e4e3a742bc8f1c940f09a419b46918d222b645038adb06b130d60bc93ea95b7079c3488ad9140e0c3c5e18179261a1544afc4ad984b616fc6178c3517861edc96c415b82f22b6c2df8c2f0db215b4369815b1d8e06a461a82e90eba) (q (ReplayFast.packedGroup 6 0xbac8854e038086010402282eb222240f47cc877f026e443a696cd2d1b5728dc17dc6570082011c17d4d2d9a5a25e44e389c10cae380a696c9451a5a27041958a0901b2279a696c6571a5a36346d58e03928a1bac3868041008e26f44b083472ece276433d8f29138619bc94f88fd1202228c3e8984508fe467a6d5c6eb128a1c34004832b13ca0ba41a39767142656745304d8d938e0cac5054d2d83c6251406c81c525c227b44a283e901b20104023827f068633bc18289fb26563ca44808c8d9ba627a220bc98f027a29945658a2b082e274c4bc832b1b19105e4c78acb128a2994376876500de010c023807105320bac17f84171dba45b483084b909664a644fb441783c601b40218041008a011c03880f11eca40f483781e90efe4144696843485f70fbc298843a839b03644de413d991a0bec4c7806f00e20bf409e8acb13ee36341748df313a635144c28043008202940788f64827b25140208045027a27f40e6898d039e4e145eb8cb10cb20864197866304aa5a044ed41cd827a0bec1c0807100de0bf40228047039a105c6e689db02a6443220bc9fd05f60e0437b8043008201140238df3058228549c381c51092149c05284171b1f1dfc7ec41cd83c601b4020804700e22f5c13e82611b5504f617d838100e201bc17e894500da073409e8d8f03c609f41748e0180820114023910d1f7e07a4899413d8dee04f44fd4d8f802e55dc695ca131a8a262a0e6c2fb070201c403782fd008e4e140e6896b05d246143da81ca839b0bec1c0807100de0bf44a2878b0082011c6958df3039a27941a180a506b23f4a0e6c041008e0732695c38100e201bc17e80471a5626f417491850f6a467a695c045008e054c4b0910c85f7263c4a2806f0082011402380712eee29d453289ed0dd603645058df3138e0bec17283472ece29c49c2897702a63e64886910b222210343bf910e991b29ec57786ed128a1c341fe876500de010c020804700e228046c78df313c20bec6958e031c023efc7b28e15096612e46464e0380de01cc28685351a8d380653d8aef1b1e37cc695807100de0bec4f08043008e380c7008043008e41a420684092312157c8c94e0394f62bbc6c78df31a5601c403782fb13c2380c204804301e2419c2ae906e9c07010c0238e0181e241926fec24f25060922151c281054537e602693e49bef01040238fed239a10248f14df3851a0fa26f8c0d912d537b6528938512e5379e1a382e906d1379619b89789bc74e145624ddf8c6618f431b8c07158937364b089db05c627f24b0c2e905d626f24a2c94512c13726379966a9b8b0aa43c14db98dfe51926daca7f15f214a44f194b111de20c437d98349b670e046d5c0a51f6136961c08fda9b370cac9744d959ece04a48154d9385d641a26c8c39b2515363e5008017142d36366b680171b13283c4c78a169adb27dc4c78a009a8b0cb46584d3f91b212cc3ef4d2d8d5a09f2695ca0113c20b945774d238a8e02fa41aca0515e6348c41a4d2986524ba2691caf3140a0fa4975828d143522e62b288b9102a4f32690c7b127e1340e02280470ca6301c2c886ff0c0133f6a99923e99bf0e049014cbd8c6e1daa4c7c703131d32c60e786592cd131be94b94b08c5f015c029862f0c4e094a00ac579002a4b22623c3cb26393106a718009057130d638686f313961cca57ec0410ae615c46204ad98db21b7c27683cd2c712a56b6188d494330f6c63749bb86d60e724cbd81701fd2196099812b1c9250e473d47f182663cf22e2c6a70921158e1dc92f889c70ef497c42bb8576583c15d856d0ae25aec2718a950ac61712236c56d0ae65904931846c8b8b138c4cb819d0b8a1fc460c8a948fe3391c0988e108f73031c50c45638ac615b42b992630e0b3064b2045c589c62a54b278563983211b2271ca950576138c2b685710ac61714720811315fa388a2e2c5631cb20aec27181271d1617143828e228b8b158c0988e588ac70aec2b685710fe2138c15d89bb10ca2a544cb8c471962312c1708c35197a17143dc806110f204a42b18e552f823a1a2b1c9bb19be593c08996290ac6549403c807f08de110c73b8e2d0d121a2c73d827d15b209ec0f18e790442172a66fc43f1cae390c23784430d1638ac9eb8e488f73312c17085c500c221e444c889b0f7132f6b2e82ba986b138c15d89bb10ca2a544cb8c471962312c2b685710076018443c8899113604c472087b9857626ec291856f1c42387c23784430d121a2c7048e291c26154406381b904fa2b6413d8abb186a078c07a8e1104420e6c2e585df0f72378a658cc4b05c20aec4dd856d0ae258a41c9807d085a1714030887908d2388409481310ac5171601d803d007217147054c4b983232f2623cc4b0575265e62389971c4d311e15d965d09c52a5615d84e30ada15c454a8c471c82389a623c2bb09c62a5436c86d30eba15b42b88393085a388c70b872f0a5a2efa54aca95132f0aec09881291cba265c7474a9585762a5409881291c96265c73e4a958db21b4c3ae82bb09c604c454a8e592c5201f457ed52502523a2a54ac2bb0e5e2efc2b685710a5a0e4a2b1ce572a4a3a22271c2bb0ac6138a2e3c4832929138e15d856d0ae2187c271862b267d1716707964f1c2d138e15d85c52c5201e4035856d09c62bf46238047290e171c54a8e8d024e) (ReplayFast.packedGroup 6 0x224023838122b632f63d989cc939325844f080890dfa1ec432593f10c0604f44a2806f00e20bd44de83471392275c96988ff26d232f42df8dc71b0b0bec4e04cbd8cf6022403780730eb21abc3af87252a55272639185e927652586301813d0dee2514a1d88e923e634044de4603827a02244a28045008e180c4e9898f26d61bfc2c98c2113c227642df89690de6198caea4603928a010402289c912c2261430181cf0cc632f4569865904320954b4089f6997b25146d5953692c304f437d8089128a0114023898f0dfe164c2ca86530bce30844b08971130e264429293a7197927260448945139236144c7897b2ec628026c2c9c9027a022456982fb14562a7c3d98043008203c40528f769a7f18cc32586571456078c044894500da0104023807104fa2b1433182610d262a7c3d98c8da2b610247dd4c85811225140228047131e1bfc2c9897b0b7e31f24e4c089008a011c90588f1115e22d44e48c8d0dfe16543298c84991b27244a28ac52ec627da642c76903c604f40448945008a011c32e8c850dfe164c29285bf18fa28d24e4c089008e4dac4e489f6990b188c30e876903c602244a2806d008a011c038827d0cba1bfc2c985e70b7e31f46c28add067a4e4446f4c7d8cc64ae2610c045008e36e2602d3ed26ca480a5f3c647260127264a283470c8a022490586f511de4b5441d8abf1b1605cc7d1497b808e2b4c9b58aea92c3022402280470c064dac2ca8655131504f609e8089128a011402389ed14ca4dac37f8a710b2616542df865512ee12b633192b9254e142220bc7230bd21d5a09ec9ed095a27b420b88fd11f620c4422813d12ee25ec4b08a0a827b04f4a488a7a827b02249c3813d02a60a0437c950692f735148268a7a92c325140208045270e25dc0e7938514e2198c31a8cff14f632c432c832f0432271c2e7c2552d0112b66808944882f23a48f989451a0227b21b0c98b1f46261a143c82f128904f64e38a0b1b1a4ba2044c945027a105c3748089050e0d844f680d9141637cc4e3920b02a60b941408dd886c30a1c09e8089128a105c374870d095a173c4f281c529fa23c447788e926d2228c8f9897b13ce25844fd86630ba23bc4533873306c24aaa4bdd3690aca1d9462c85d918fa32144f785bf13f20ea44f449618082011c7948c8c8b9f12b41438089027a105c0ec8df3137a482c0a988f11a2a4da44f385cf1b4627e42e8856f0d0249344fd44ad882e0ba420b8287027a251482688ef11461d9438680890aca25842ba86e90ed2500439a913109564d4c13f84ad09021c244eb8d11139112b6037807105f912ae0378043008e01c425684ab05fa41924b0d20b05ca0a04c2c460f94ca27dc00b8a0e8bbb19242c84287928a04f420b80890dd250ec47a87d111de228c41d86450e1a088401b860f12c20ba41a397390e72379c96a83c9034e1774143889b009a01824b0c045008e27dc4fd86490b22552c2df89610e65183e038806f05fa251409e841701121ba4a1d88e923e6078c3b4878b00da1a2433182610a121eec13e9683227a27946f98960811304f420b86e9128a0114023860f1a7e02246028be7130a16fc2c8865312e225ac29283471911022669f8945027a105c3748045008e262c044897b130a16442df85e5130e30844b5497b827a18f42b28d3f0c1e251420b86e90e1a1d944b5801705d225b46f98969050261643b640899a7e262c3078945027a105c3b282210c92193430189710a4a0bb462c85d911e223bc4bd85bf0b8620ec4c383a9040a25ac6f68173002e19bc6c580889a7f183c4a2813d082e1da43c5806f008e01c49c287bb1bc634fc32d8655146a180c1c082fd13f60ba48c24d3fa70a378c4a2878b027a1da43dd81cf0c1e105c374870d0eca0104022821904aa34fc301904d11ea1f446f389fa9a7f01bc0218045008e01c42c894670b7e0bfc4ec82eb20de1ccc77b918522220a7c69f4de3839e251409e84170dd21c340208045008e198c31b8de304320954639974911e222d434785bf0ba216441a389f69bc7251409e84170dd2196c32a8c050c1e251409e8a2b05da36ae47491f30a1227da307c417027a2514022804712ee4e145388be70b7e1744b028a648c07378c4c24417928a04f453a86f3082e2634a1d88f50fa223bc41886450eca01bc03889fd05fa1c64baa8347142a619c6f9860f13b6373414082a506d24d4c12a84b31c01105e09e8a750de64e145eb86370eda4e145eb894511d247cc28489fc827b04f47018dab027a105c70186031a8a25c417d8e028c07380c4c7813d082e37c47028e0705d601c403782ff008601cc507896d14164e1450986030ba203c48364e07928a0364c3789ec9c0b263c4a28041008a274c4b489c1039e4e1432d82191a8a276412a8e05137d37c67018417128a25e4195832f1be225b2701c417027a25140208045008e2bbc51d8991039e4e14af9865b04322bac12a8e0313c2519c1948ad3142e38161a195709c07251420b8991270a01040e7813d1476196c022821915d6198c696c2552d02280220bc945082e2bbc53d81e31a5a285cc378de513c134b620b8d2d1be62782696c41715de29ec0f1806f00e20a6417f833b05d61bb44a287650086011c76e916d20c2280425c84b32531105e09e84171b5601c40378d2d05320bfc0a980451c06))) (q (ReplayFast.packedGroup 6 0x190c61a876b139616fc4d791310b225f644d38a8890ef01140238876934f022462c85d9268e269a4f7c0890c9a19244cf89ad18b217644d385bf0b865f644d749e98de60224038801d03163e8c4d7804726d64ebc4d649c991f61f34a2c4961a9e64b5a4a2c64d0c9e25c2367c04726d63e8c55f4603a5e6173694b8da88b6b0e042928c04853f2b1451a86ff0b6d0a6e326878e852f1bdc3208c28850f371c4e0413d9322263c4c24089853625640448297050e34a49c28009027a25143798ddf053e284cbaa89fa853f0a1c9c282970012377c4a280891a5244540239467027a0a7c47888e910de47cc28492a125a627dc38b89f913de4eb4927854313ce60dc4f444d580860114bf482c104aa0b84923429f8de631ca14dc287052e0cbc6584287921e022414b813d128a0a1c37b86f31ada0a6c6c48d9b051a25ec24082e10b950a6e0448297128a35b41a3800900de01cc675977b0cc619bc33488c512f6321469f8a4f158a2afc3d885e90e464c9c9bd85070ead0a1e14b89450b6a0a3488a890f0b6a09fc14b828d0b9a263c1438009027a02244a284d50c060a7c6758a0f14261ec4325829b0f050a7e044829700120a7c4fd87b11561180e301890f0b6a09fc14b828d0b9a263c143806d00e201cc344826112c209f42fe8d6d053e31d44fc4603921e16d413f8297051a1734143808900da010c022804700e2180c13e86cf04c227244b08d6d053e452c16091410ea215e48a449618b9a263c14b813d128a010c0228ceb0b96283c17082c105370bec14d46cf81120a5c3018597128a1b3c3c9cceb13f5135613f8297051a1734044813d128a198c33786690d9e1b2c26a89ef13f627a499389f88d9f0a3450986031421135626a89448c071b7400487b10c9617a46e292bc8b9b0a1c044813d128a280450b8ccb19d61b2c331866f0cd22a5c5758a55264e2b922dac90f050e16d44ac45cb868e09848fa85088b6f011402386530b2916d64a2813d052e00246668287053e35cc044898f1b360bec507829b8536282226ad38726562404460429f827a35b4500829b05f6279a14dc041008e0e0405285271b1e3f6a143c91b050e50ea14bc96105360a7c14b8991096714bc4bf4361a3ea1e4a14bc29f0536258409e86030dee25140378043008201c417a8361052e23fc47e88fb26d220c441d8845096628044de8d45196227943bf80f106860c1c0948f768967245c4a287190c6a04f437b85650eca0884022804705020b8c6c59463054a12cc88685cb0af90d869c2813d0086276457589fb05c632c43bf80f120dd0a5e0e7813d0112251402180410036007402286630a1228044de86fd01ea19646a28cb104320a5c4f2877f01e20d0c141907d25a64a7c365823f047227e438589ef0b7a1b9426a875a853f0a6c2918961027a180c37b89450c7a511447788e9107647cc1b085b50b6e14244de829f262227e214fc29f249e279a14fd44511de220409e86f70aca25143b283811a2a176464085bf13d20ea44f78717092e317414f93528b6f25144fd87190b9916d630189610536148ca2288ef107623a48f98361128a16dc4c5436181122514344938512d225ac1a38d8b26a205cc1b0429b92c204f4301806f0086011c038829b0b6a4e14553896907023454292908105420bd48c045b592c20a6c4a285b512d2262ca9b88e923e616de284896a8b6b0a6c4b08041008e1b3c2da85b68d9f0a6c301813d0086011c1c0852521021b3c65ec0f113b11b3e09e829b05da23a48f98043008e180c1c08525210234544a2806f00e2142417a89bd054246022dbc9450b6e28d4a9b88e923e61b3a553d3851b7625c2367c50913cd173e331868e8b6f01040238969138216d632d84b187de10ea14dc9610112173c14d89611b46180c258899115d6280404487230d0204f44a28719068e4a8447f88fd26d220ec6c58173249e16dca1a8a3a896304f40448043008e16d4258865927e21ecc3a7875120d20b8c4f844b18b6a25846d1898b12c204f430186f70aca02244a2876500de010c023807105ea25ac38c834705020b8c9508d4711fa1d3c9a984b1232516d604486fd05361c8c340856f12c201bc00d801d00e201cc2da82f527661d743d9850709aa1b9414b8d4512fd0a6e4b08da30c0615d4044807100e617f414d898715ca19649f887b3154d0a6e4b080890536173e4b489e10cb232f49f8429b9a56251438a89611b4604f430186f700860a6c5758a170c6a17041a182830d9e544c430857d096612bc849429b928a19a438a8961027a180c37b856500de0104022807105ea0a6c2e0898b13f6073c32c85cf04310a6e09e89450eca010c02280471b56424c823908320da12bc171829b26a627941a195129b5703c409e4d2b92c2368c301813d00de010c023807106020bd46dc8d451a5636ac4b54db98086011c5758a011b57170417191912436460a6d1c089270a26446c6c64b1a41258630189611b1a054c0f1813d0112010c02290490f6240fa6c6c9610c06054c4e4813d0dee15944a2876500de010c022804700e20bd44fd871905c651cc81e84b3221936168f9882c9393078c09e89450f1601b40218045008e01c4344826104fa442488090fd207612ec25c910522061dfc2ad87be92c3078c301806d00e225844f089c904fa27641308d85027a) (q (ReplayFast.packedGroup 6 0x4c8c44f801d00e202240c6844b02ee1c543678a2f1b8e29aa0bbc4c3069e19c40e395172646227c01b94d517f223fc3608283115e270448189d313ae0f9c1f2857f0b3e05dc14445598986071c1a780730c961bf469087b1083603d44c786710082011c0fb85590cf23ca4318844b07c2545a2acc2550986071c1a787b10c96263c33882fb0896545c1f086310d2e15645fc828313820f8c4e1455989860d3c33881c72a321c2cb1092bc889700740388089031a130c225828317f21c54367863f145d112e4e0863f13a5106e33a85e9273e1c8c7d18dcf2bc607dc3ab926d0ab2112c20d87068967192c4c3898d096634824c3c4c30112330c235813d11ae25a437c864b0e1a25861758d1911fa228c39994010b7e261c33a86b10f6a25fa46bc4c30ce20cbc195896d038e212c4b544c388d602244db84c311ae266c197896112c9266e325800912f225c63d8878292c311ac04489b70986235c0f18019003a0cac4ce81e112e211ac04489b70c96197c3378669134226bc2b7980691af130c044846b136e26c4331887712ca258419588d692e333ac4cd4961811211ac4db84c310ee25944d886630012010c022921f11af266c675899c90ef02240368071065e09ecbf444c38112130c4d8899908d626dc0218877134a235c078907691af022446b48778112130c4d8899908d626dc43b8965134a02244c789ad0086011482488d78f6a26a243bc08908d626dc19689a50112130c4d8899908d626dc4c789ad0086011c4f780f1136a1ec4842838105f6267a261c089134a1a24044899908d626dc4c789ad00da010c022804700e209ec261896502a60984884910121fa40ec3bf84bb2209130e044806d00e21a2413d846b136e198c02080450cb24afc10c899d037e212c4cd44998b7e15e43ae84ef0985087602280472a01085632d8637008201140238215043a095421d84370a46118cb778da888d721dc24c897108d6022446b89a5133a266c1a68cc691af21dc235863711ae163c4f248d7893225c446b846a90ef12644b8846b0d121dac43b896112d6235e12e88d692e31b9c37986f10b6e29924b0c46b10ee09640e084990c6e198c020804711ae0d24a1d96ed30ce4b5447884630e1627e4a4597f091af126423586370cc6010402392d706a223fc64488b50a465e64349487788d61a2424c876b0cc602244d2899b12ca1bcc38c834730cd210e04488d712c91dae044806d00820114038865b03a609ec10c449990860d2424c846b10ee1dac4f389fd30f60bb23b5c4990ed6331c235487789321dac2358663144227b429594468ed71ba43798a7489331264235876b1a520a3424082e110ee1bcc4f685cb12ed21de23586632e76563c4b5476b92c214ac4b088770dea11ac31b80451b521dac64488e913f227b48f9942b254227dc362838109c925862358a2113ce1bcc663484388d602244cf89a505da23a48f985091335126623580891086267c4d2899d05da23a48f98498908711ac4b08a0b108627943798a3c92c311ac31b858e90ef11ac4de89c70de63a42302c0f11485163e1a78a88893333544cd431f8c6e0c7c346446b949e11ac32189610112011c24c88770b1e4dac53a89a50e1a19c4ba4835113d9163e24c860508d602242c7899912ca26b40a9808912ca1da4020804506763e6a2c7c6050b1e261482688e923e6235e96b896a8b1f12644b0858f138e482c47491f325ae27da2c7c46b014a413447491f325ae23c440d846b0382190c0f8815313791266302846b07fa022403188d709322a5c4b244998c0a11ac1fe806311ae190c3388499130a283c0e08a9e8933181423583fd00c6235c32186f109324c944b644998de2126482688e923e64b5c4f2406380c6006c00c801f0b1d235e4b08089134a0a3424082e108d6235c4c288f9014a1aecc2b48d786920a3424082e112c2491c12b89768c0b010c02286050012235c194921e91af1814023946708d6190c04488d7133a283c33883490de25d2438c89e491af011ca33846b0c8602249cd8a89135a33fc4cd460592c221dc302867121e611ac32197490e3227b243bc6f5138d18164b08089134911ae4b08a5508d6293c51089770c0a02241a489a48c0b25140448045008e181431e89a514ca164443b85bf14d64b4c47f88af235a27b2302c9c70dea1814a1989a68c0b022438a89a514d6235c2b786752eda282a26ac6751b9d11ae52a8961011201140238a4f128a552c302899f145625c41a486f10c7a1354194846b141118160228047128a552c3b4804112ee18144bc97e9043a5e9c3c7460586522a9c30686050c7a283c42589f6954f02244d28a652712282a544c1c71a8529564b08a8914a92a7e1a78cd8952f26b44ce899b0de2306a544c009144216dc53286f10112269412b83490932491c50582e1051a120252ac961011226944e3867104ae5a044f64a4f92c229c24e4c64910ed269e0448041008e535494f899f0cde3ca44d04961934e2584379808913360d2452789fd0e1a2724a6a4a4f8112266c1a48071003a062c023936b1f46447a4f7c089133a61bc4cc49e98b7e3dac7af49cb85da011c9b586f30ed250ec4a2878f0f6e413454f49a793f6258604489a712c226c24d3c071011200740c587190de60114023896113d226d44f7834705d2467c401899f0a4a) (ReplayFast.packedGroup 6 0x73409e84c30ce221dc3c9898a83c307344c7813d09860be4386855911fe23ec40d8845069215ec562840b03c2284c43b81c70966262a205c57b05f202240368071027a09ec0e684c3008a4afc4c58d7d081627622bdc2f9011201b4038813d04f607344c784c308d60114946857b1b124afc4c28d7d0816274a2bdc4c305f24a341a4870d0ab223ec42288ff103607344c7813d1906274c43b98211309156668c84c285f3130c17c92d713f90be60e6898f159602240368071027a09ec261804511fe206c17c8a15257e2634baf89db08170cac4bc42f9827a2f5c26181cd11fe23ec422881b06925a1c4ed887730422632143c635069219c498492a725a50786386813d0986284c0bb89d8839b073409e808900da0104022807103c209ec884840b1f2d0786235813d15d6097426141cd88d604f457584c304ba0784235813d15d6130c044806d008601140238071039a09ec1a4905f05f2278414382a113220da4610885515a622d431a88a10b9d0be6020808900da01c409e827b1f76010c82f84c308d62bac835878b008a00241ab921f025b0c3c09690c8850f07340f0846b027a2bac26186710eca02240368041008e01c40f181c10c76054c13b8ad322b63eec76c86ff083616dc4638a3b08060be20e6c1e108d62bbc0e6828713221c34235813d15d6130c338928d1afa346456989e111fe002445a841a850f11ac577806f00e25fa41438a170652278417f82eb22790736235813d15d6130c2ac8ad3039a55c22acc06d027a0224038827708d62bac2618045008e1954a3385950b22278437385bf2e9e28020f0c40b03c1106e0228047180e164c3199780881711ac09e8aeb09861e2c044806d00e209ec3df87bb04ba04c453d80470086415c2059059096a154482d440b80820114023874f0ab61d142af8593086a2b4c51d838122b2102c8ab41e188d604f4575890b09861e2c044806d008200dc023807104f61eec1a4825d0e5a3ec40f0899118422b4c2bd85791aba3ee446287510e9e47cc7d58fb5254206841e087172da50786235813d15d6130c12e81c12f2a20545018a00839b0d44500417785062fe209ec13d098611ac12b81cd0e1a346448087d102ee379c500417789860d2409e81cd0e1a346447d884502ee078c0448cc304ae11ac0218041131e106c4e9899b065636240f09457024e3d8a20dc4c3027a07343868d1911fe19040e082571036078c0448cc3008607bc20d813120a5106e02181e1826204d4c38905e839b05dc261813d04ae0d240e0867108d6073468c88ff11f6206c4138845045e07844c7841b1596276c4cd832b142a12cebb79456883711ac2618349027a07043388257039a346447f8827045e07840f180891986010c02087b107cf417c0988fba83c305cc5778fa315ca05f450041cd88d61c6450087150e3204f40f180890c9607343d895b913f10736325898f02ee130c1a4813d0382078c3388089003200745658ae113b619042b7867513360cac50a81e12a5a545a0bbc13d03c6022466184c304ae0d240e0867108d61d940228d7d02ee1c540e6898f0c960f9c5658ae10c821f4c0a9856f0cea22e450a90fd21fe0f84186863087cf192c4c781e30112330c02287b12b7244240a98abe839b1a245778ae512f63e8cbaf8173102a20849b64177898604f46be81e30112330c344846b11f2346447f881b2ebe05dc4bd8aee82ef263c56587b1089504f6261846b02ee0f9c259864b1336073409e97e92cd209540e9841a827b05dc23584c307ce12cc4cd864b011204f44b4898d0dd61c346618960839b05dc23584c307ce12cc4cd81cd12d22634141870d17f107360bb97e9098611ac1f384b3133615640e689da8ab30954261817708d60f9c259899b1b9a5cca259c99115de5fa432782552cd225e40e989e12812285a1f3c17708d60c244c897e90c9e09543c796690d521ab41f381d3142d0f9e18484c30ce211ac0448043003a0114038834f07ce2784160818b14020b847d187192f062b921f3c4c3038e0d3c338846b05065a1c5fc88490e161c5441393a315c90c2632586fd12e105de261867108d605dc4c8864f06122bbc1f381c7109628021f3c4c30ce211ac0208045142e074c69482191a5a2782184c64f098611ac02080450e1a0a1c50b81d3065208644f083491a32095417591f4850f1c34261867108d6010c0208045008e0d3c0e38bf926465354360827f0506236447d89e1108a519c240830915a60b843998129024e27a20bbc06f00e6235c259832d02ee0a1c3da877f0a1a0f9c4e684c305062fe43868bbe87cf01c403782ff0086011c50a89bf1b26282a143c32d09860a1c12a83e7083728544df870d05d60d248fa94d487cf130c33881c710960f9c1418bf90e1a27f21f3c06f0086010491289cd0a5e44da143c07100de0bfc325898f098619c4020804504324dd40df85bf07ce0d3c991889f0836274c17d8287138d106e261804105062fe435d841b0897010c1b38f9f0542417a20dd3a92ded0f9e261846b142a36244df870d0dd60bac722873282ef12cc19688d70c96130c03986fd1a421ec420d817716da26fc1f385bf265227921f3c4c30f62192c338937504aa0a26b4089e482ef01cc32584b30dfa34843d8841b11ae263c02080450ab2086492085bf05f6130c1a78671038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88e1118089020e26c43328917027a26dc37a8465044a5bb44b242258112041c11189b108ca199409e89b70c860f8c036807305360ff424683af122e00740228071088e100c4788873116a111434683970b7e0894607818d135e166c87a4447820e0ebc48b8043008a011c0388073222e41fc150917d088e112c24c9333096717f46108600893301bc038954e88970ebc04480470536007403891c105f6022400e801f008e01c4039818d075a26bc893859b2375111e023879d2385100e3219534844b022402280470b7e15e4c0c42238446041c4a44223827a256431c89170ec61bd43b684650c7219cc1f1806d00e6041c14d83fd091a0ebc00c80890182007403888f111d221cc45a86930d1a16fc11284471c6e0e5c5428c0f044606347ff422588ca18e4044801d00e208941148a8503163aea1d7c12d027a36d214dc547025a14e455c41cd8112007400f80730399041e1d7813d020e27843b18089133204b44f180470536276c9b587ab0bd2274c3c789d70de2193432786a10cda27044b481c104ae615c364840322b5102e19a97e8853704f408389e10dd20a6c20588ef1146112a205c107027a27843b78529138d0ebe083813d13c20ebc4e9840b15ea236a205c13d020e278420589db075e274c378829b08975ce44de440b827a041c14d8089133204b44f187ab0f1e193c661896904ae45a214dc12d020e278c0448999027a011402385bf075e274c14d89db0f561e3c3278cc312d2095c450429b820e16fc1d789d3025a278c044801d00e2170c17d89d6820f04f4096808900de01b4038807305360bfc08389b915f22bcc17584990b7e0ebc99e844b209a2654474864f091e5a1c50d840b04aa61049234499827a04b457c8af305d61bd42598ad713921262259c13d025a2be437a904d11de228cb9c8a04893304b409e8af315f2010c0238ae70e1e29fc399936311b6461483787cd09761dba205c041008a23da1d7c045008e1772083c29b00e201bc17f846b12a21bd417581070c7a413447888ef26d220c445183af0b7e1cccbb9857d0e6e1b1c388815107820a9425c840b006e24244ea440b8a7e24ba1d7c2eb020e010c02083af1f8604c483643af85d6010c0208047075e41940988fbe875f0bac0218041008a15e481e81311f31041e175840b0f5e14fc49e804320de011c8c2806f0036007c03989c90a160ebc8c784b9020e461c52e446b827a2562225c089008a078c12b8153198643ea14dc13d025a0224023936b05362be44db8ad30f561be43c7864f13225d7c0a9881910625424500429b808e4dac09e812d011201bc036804100e201cc14d815b13724cf453f846b148219343c789cb089623a44ca848f2d0e0fbc50d92610d3210da235c12d00e201bc0368073008e4dac99e813d0b6a2654327878f0f6e2ae214dc04726d624f414d8089027a1eac3c7864f198611ac4d285b512c911ae09e87ab0f1e193c32686330dea01b4039846b12ee566c2df86b70a762bea235c6f52ebe054c2da8819106254244f6429b827a1eac3c7864d0dea011c9b58089128a267c515975f02a620644189509027a04b450289e70f560a6a225c6f51dd9102e5308aae869704c40938f8285f7062cbf7413d827a24d2153c7810cb20cc2144c1c70695078637c94a2827b07843d9813d0c96529209ec2a703c21eccb75898f025a01b400f807100e60a2453f8a2114e21c842a0813d1492123453583ad0bfa11942e09251239e0e6c52e42898a5e04b4044853b13722bb415381e12dd629043d986fd00da01c43c08659132a09dc12c8288827b1504044801d003e01cc33e813c854f263c096807100de01b4039853b26790a2602080471b65078609681e10a7620d20f0c12d0a7629fa0e6c67d0e4e04f629f83ab283d04b60f0808900da01c409e827b039a263c261867100de01cc1a482a704ba04b40e3828910ee54641b482fb13a6112c3d9934a85f7130c09681c7069219c4044806d00e204f413d9323118a212c02281cd054e09740f080470c6a357445087b313e10a26096830109860a9c12e8349011201b4038813d04f607344c7867108d61e2c022804706ae43fc8a68289118a0bec4c28ceb1ad90bee31a85791ab90a2609684c30ce247ccb418842825b130c153825d06920784044806d00e204f413d81cd0ce211ac3c58045008e04b46cd88771b1225b41ab89e521fe453496b85791b0d04b626182a704ba02240368071027a09ec0e68671008a04b4bf492bf0512102a096c12d09860a9c12e867112d25a044b5412d854e130c12e81e1011201b4038813d04f60734022812d21fa452c3d982fb02a6273217dc1cd054e263c23589d32ec635b2096c4c3054e09741a4808900da01c409e827b039a11ac021804108160bec0968d888817130c153825d069202240368071027a09ec0e68043008226fc096c40b20be3eec096906a8817010c020877f277a0c3c5f442fb854e130c1a4975f102a0be68f995de854f0784044806d00e204f413d81cd131e130c3388765008201140238ac5054e284c6cd92bf13b2262c0e086412706054c7e388a11f2e440487e88b90efe1df420183e1087628d2153c1cd131e04f456281e10dfa130c17c89d90df25a1c1418849108e05dc9b4888110621b143858a71197a533c15382e10932371c17d8a3485f3) (q (ReplayFast.packedGroup 6 0x3e8c2b7939f2bc6006c40692692bd5096622680c3017e124424580990cf65be2112c019291d003e3f388670176003c1ce422380721f5a10ec1b5056e579caa64215877e00fc3ea41ed88a202fa0e6c07900ee18020c6c1151881054e00c97dd2ad104f61158229224504b68029001044e4042083c63b038209640f640c185020b940f04089a0ee04c47e8407386ce4f82038c65b03aa02a410c406f88ca3422036c32b243d018e8b3851f1fd5011e26386bf097d01163db919480870064040933903761d62020c019019e027c99c8758806f19242f79714803b0b4c6b3401b8c9a19d423e85eb0d5d00660448913008201b4022806d0082011c00c801d12da519c507846b0086018c327801b209a23d43e888ef114620ec4748a150de215944838763006e0fa44f2827f0e260ba464c82d92e721ce43ef836903320f2426584ab13a901b60318043008211ac00c8047068201b4a33864f003601bc1f4827f05be4cac47a904d0c1d01be021806300da193c00d80470032519c565846b2eb227f2036c063003a010c020808900da01bc4c6406d8082006409e872d1bc9018e020891f00da0974031406d803a11ac00c8047131627eca3397591589018e1a0846b038e00640048ddf00da41343b686c10de60b7c42488b514e22994333841a803b010400e8341008b0d144f2401d808a022412b846b0086010400e807100c6283c3789247031627941748a1500e6284c33395d50b7e5fbc11240738112010c020806f86aa23aa031c0450382095c235864501120074038806300da5a148268acb158a062c4fb82890d9d01b600c88e911ea123c3e8830506d209fc170848080c7070423586450032018cac7876d05c223a4240848f04fe0c12031c04508d61bcc3788a64808b01141a08062808b011402380190012164c2df954b0c9216dc0e0825708d61914020876314262824333841b2baa231c35e87cd102e0dec202877080c7011402380192a961924235806300da4b344fd406d808a011c00c80090b2616fcaa5864908d61b0437482df17ae21242f388af13f646b456e4063808a011c00c80090b2616fc12b806f08d5010e020846b003200240968089008a011c4dc8a1b0682041c1fe806d132a095c0218ad700c6164c57685bf00df199c20d95d5118e1b041c3406d825a0064037806d008e01c403994670181041e0968019001201bc036807100e629042db80c1a67a010e2358041025a286c04489b92eb22812020c0190012010c022921f06520104044891304ae243a020c019011200240218045243e0ca466180411226246c1a280c11ec63ebc187834a818304c40949055061e409a00fcff1209608b482a401b827a1eac3c74019827a022400e8071020e0ebc0e680190b7e006c5758a3b043a2b4c2e082fb15c9006e00c85bf011201b4038810704f607341d7813d025a01bc022804700e6006c4cf8a3504ba289c00f8a2b0b26288437f957f0a7e0bfc6188a36803f073400d8107146a02244cf8a2704ba0064036807104f60ebc02280470ba222843d68a36803700642df808900da01c4083827b075e0114023821d003e006c4c58965130a09742e888a1131a1eb44bf401b803216fc10e808900da01c4083827b075e0114023801b136226b47e385d1114226d43d689a8803700642df821d122e006cba6893c8037007c00c85bf043a02240368071020e09ec48b813d008a2b147e3833b2da90066044806d00e2041c13d81cd122e04f4096806f042a006451a801f13164e0c7e3829f05fe2f5c17580c114e1006610a8019011201b4038810704f6073448b813d025a01bc039825d003628ec00f899127062b4c68185e705fe2bbc53d82eb018355fc89e401f811201b4038810704f604f43b5840a8037532ca9b4019803202240368071020e09ec48b806f0086011412e905d220e0a8417a913a8033006419e808900da01c4083827b039a245c09e8041008a2bac51a821d158a18f49c1898b0ed6196c10c8a131a360a0c2918222803302240368071020e09ec0e6829b0082006c00c801d003e0114039818d042a030412e8a53146a19cc10e8257158a262c0a9865b043212442ae8d1a818302240368071020e09ec00c829b0182085400e818b093108560448107039a0a6c48b813d136e26c44d0899f0dea1994aea89650ed60cd410a418d875e006403680890536030448b8107027a007c0399333075a06344db89b113421bd4332901f063e110c8eb418d880600740388089075e4ccc0c6844700da041c13d801905360304225825d0933401c8a9822d2239112e044806d00e2041c13d81cd075e245c0208045146a2b145eb93830e42262c3d1865b26e5100e00e807101120ebc999818d088e0064036829b0182112c201901e8897245c09e8089136e26bcac589ac888f011402385932ea21642201d1b9045a44b2112ca110b82283a111c6f51f81054e0238041039a041c51a84350a4604f45758763011226c448b92ed02a6262c3b5865b142610dc0e383e10d9107360e6829b044604b4525812f14910736083808900da01040238071044a073413d8c8c839b0a6c111810714a208945258089134201b403983fd091a0ebc03882590d1625cc6fb81cd0965089614d8223020e294404489a104ba01b4083808900e209ec14d810700da01cc1fe848d22c1) (ReplayFast.packedGroup 6 0x72c2c144618c561894230492bace61174bcd491f80b20f44657491b885a548a48bc0cd07a65ac22e2c3db0b89244e0648053022e0892487c0cf0d560f6c246490b8012517a444c39b119e222494548f3a05a04c47c448e5a0f2049c86e48db8296063a45bc61f0f01227e38c87150e2e338a447d0d921b610247c4487d818e0202128c2d504a1218602b81b10101214637b86fb197120ce633846518a515fe37b857e903b13342c141e183c220cc901406f80de341240cd0c921ce1a2c87842678c461874133481580fe01ec28347fd80120a341958c1c851f0a3c0b54303860614223fdc28306091fe61fc88508f9f55d4a2d42f580ea0bd2366c57107663c7a365c6eb10c2228c2bf8733029e0b8416146c9831606bc0d8875888e70d1c38c828508e65cac47487708d8b1bec14186ca8d87071467446678e424de499992f70eb119860db81bd058d184ec0e8ae28c1b0d0c94f9209060d178e64e8cb70df636821ebc3d70b470dc41c845a1884e0e3220ed6910839167e01c92f88b3b0134b8c83bb27c5160e56884f68b0315b437f86e480231954b8a400d833200443f280b9001600344cb44cf822a5aba262c6fd0bd24e7caf1981d257a1d5c1ec8117008112ae39184d50bd20e5c3ab84ef099d10460e2866304c236dcbca4231829e12aa117c6c3038e1d8c31b866704ba1dc447888e9104e22d445b848f046208bc6118d5d1da611040ce88e4873b02cc05a802929710d4601c803d007e00ec8228f5f085a410a16dc73b031907c637a8dbc827317bc357411f8e421d6a02ec039007a09840f5405b8bde2772023cf7f1fce13347ef400781220492001c343253e23ec42287cd0ede1b049074001929e07c400080030a5214ac50f80070a7629f2003c58314c6250c29b8a5b007e0aec48392b10b7e23fc47d881b0f9a001c4d1804712ea2774c3989c52a6e29ba023c039007a07ac12a8261008a29ba003c35113d5000e2948539148d00064a781f1128624ac001800100ba00e401f803b0de61044a2d88f111de23a4479886f115e220441d848f0ff657d40238c5d02721b1436684ef09ee225c447881110f6218c3f687f90202047c29e812f0b06131431b80070cc2001402d859d0b4616fc3af82e10b0205fc19f82da800f001c02e839d0a6e236c511458186824dba262c00500ba016c2f18581098a1834182931b068205fa262c039007e131419f931b05b6186417084150ebe1b2451444c5800a016c262817f06823baa2c0c00700ba167c2d0866b07391316002805b0c26071ca2a44118de600e401f803b082204e408c95110a761254262895f2b7a21f2208c7fd11ea516a0f8c94312ae253c0f884112dd600f42c086590ca225bc4c18fbd113e14ec8f99311132516063d994a4882307c43d989750cb252920f8c91303e21f3c4878a6f007200f413081eb1032207443088710b02104429c8a4c8f9f5bac50f41f192261eccb758039007a00fc0f88a3304c207ac40c88610a5e242ca0d8a2883e31ecc37e95ab007a07c43e787b30a5e506c0f196eb00722b0c50682610656149c9bb8fea83e3191c3d98039007a07140f88819102a21842478fbd270e4f7c4fa49138a5e3632487c7b327bd160631a858092171bdcab94909868e3ea2208c039007e0f8c31c84650821241e47692b52561240e649970e91ef17bcb3e46c98bde28ca1a8c3510d91160601e803f0b8216022c1c63d209a4d942c148db807200fcbe64583807a00fc378858291af4abc20a48b98322064c03f80330759006600c9204914b00646fd48a1803235da428c01910a121de00c8d4a90cf0064a5743f380320fca42ac01923e1211e00c97b6908700649774835803229b2410c0192dfd1f9e00c9338813f006404f47df8032521a3e9c0192bb11ebe00c95c6894300642504793803248da050c01901411e3e00c935e8ed700648f641d18032074239bc01924791c9e00c92c28e270064962470f80324b02384c01925651b3e00c925e806b006401a408180320202364c17d0d7d1b1e33b98508d7f2a6495a8fa88d7b0644a3881b10ebd1a866788c728d3300641ec932c82cb01fc21380b102ca0e522b1c0510ac50bee17d9526802b068c00a437d807a0df233ec63f2de519ce3068c568c1f1bdc97845eb8c7a33fa12fc34704bd1776376948889031bac24041ed819207b22dbc3b7137501b6004806c8b6b065cb6745918cc6316a2c6c00928d115f6004944c8587002416142c980120b22162c009058915ee00487088abb044c08a875e8ab300246564549833e328a04ec09d24ad14fe3268c0c83af075cad144e9ac524972272c7632509131e0048d1e89871beca6744bf8dde2292259c63b2b6112ae375957c89330d9cbfa448b8e1a5d92240c70d2ecd11f6375977088e70d1cbbd446b80ae38e2228cd3d0575112e0049582888f0db4a97441b8a521392205c2bd27fd1016101970688070cb453b43e980325f7498643af8dfa1e221c3c61d0c4211821bdc0d912410d2e1958a76863f4c549d884730c9a0fac33c85710ade0aecb5c837908c23ca4af7854904d25a2a17dc0190cf648cc39185e925ea57f493580090b190b9608a966305ca1c9428342e5822a54e216fc45f08b218c216cc33706760c4c163c009058d0a7e26d94748537043c082810909d2039200dc64d09aa))) (q (ReplayFast.packedGroup 6 0x45426782db01ee5afc4b54093a4421a2440a827d0126030c05f802d0056076cb53824b181e063a049d2211416270c287947513d648d421880932d2260fc19b965093d72564050983d066d270e9108689102a09f49498a0b242e1f4c19b89c288af1554910801104f21e94344881504fa1e744f5845693f327e47e7812921a9272e2ad8d74938f48cc46d82c6937b271c84981311fd126d609a8fca8e1f1c3c09a81331ec5268602690b0931b280c81b81311f251eb609381311f191c3e7db813120b50b0630f862b08650a3e30f862b087508b611682c484b72fa434589ca845b0a3c160421b8c5a096a0bcc22d22350046507821b00221d4c0bc94e305b61b8492582c282f3151c0bc40ed8dc21b7c0764179843626d43d687450e761d4c3a780110f3a1e6c0558689102a282c387817925262634c25928e931b59944c689a10d16284421089fb03fa26f459e4a118cb60fbc0e8470f81564f2c387862d2c62597c129928e8e1f196c10780eb2bee1c3a4dac9b5141f155413c49b58a8e00443ce87ad24421a24b448753128a26d2505c06b00ce141a4fdc2c505821b840fe494596fa11945c7446b85aa003210dc0110d1215543ce879b04f220543a987a5128a187c370862d0c56583c10d8e1b08d60b1408a8699086e0454a9289ea93d3151c94949458aaa09e416d8011128a144c4ac494593b6004634480110ade25144f482070ada155413c875313f62a924a2c74f128927a6008960f0c56187c2aa89e9022a141c1ec84372d3e03d44f549e98022155491080f52c1e187c34489e90a6a58524f5c535261900462aa801092ef01344bb49d780d6019c28549af80f201d4285494587ba180403d850a8023488413c873b0e8a00444a282132a461e6cbb6820e928b00443ce879b128a151c0e792212796529c1049254928b1e6c13c87450e7600444a2865b0a361b94189820e928b151c13c82db244209e400887530f4a1a24b44881504f61e743a2873b0a6a146c3728313277a26bc4a240118f3648844eb801093a75a444e949a786ca45da008c79b0021115e3449221252609e439d87530e9e063429a89a680230044910868908ae196c4f4c3ef0a8e4a4c21b445784f21e9429a8456931708249d24457802209e43a787530e761d143d2879d24421a244c58815031a27a43718a0b041207dc13d863108ae27ac9e9825288af508c22b4a0b937614824c5c27912da20540fd8519125e051a233c467171d123e46e903502523dca008c2790e9e1cec3a287a507aa0044283806714165b4401983ed26920dc4372827f0cb618c40df80310e1e485c2918bc10c6e1dc4474848f16d20c1498d898a94170fbc0fd401187aa33441c6801106de07ea504c5110c6128167c281312051280e09381291ee9280630e86290c4a24bc10c40718dca07ec03888208f270cd43c992a293fb567c70581271c1927ee5dd85c1177127e609a812b1f0d270e4e189a093ef3df40989020827b04f409649f5ac4611824f8cf6f026a422a4d3c9cb17d21a2c4d349ef826204cc7ee49e1815202acb6c49c3938627824f4c2c713d127b615e8218928b25144d3c9a706ca04cc8d749eb835a236a4f4c3210669279e0fc820b0c6127966bd84651a99086e30f862d0435278eb6c80ae93c346a4099907493b75f2c09981351ecd27662e885c91aad275e10981ff2d2218c44e9c3ef015d272e4e589cda1da049c84949cb826604ac81b49af97ca01ba107c0eb17dd07ee0fd820e931b26bc4c64373afde303c1b9926c9393196c21c49c7826604d47ba49c581a25a624e1c68b17d1097e12f8b4906862d7a4e0c133134d26fe341824c937b43f489782a120a508461308bf105d22faa0fec21103f926ee310981a936b26d48b749a7934e25fa4dcc6372b9654da4dbcdf51bfe37ba4d1c1b32f2209d20a3c4e7028e268a4dac363232d25de0288976936306940cf903c935f0d941b39178935b00ec01e80391ebd1c263848bc90b922f12384c5d12cb103b607687089353098458749a1934245ba1bfc25d06fd267e026899e934f0d9c1b29062934b0c2c37249a38ae61b924d0c36722850dce1b983aa933f014402790a0933b20040ac499b80ae06b4040499980963fda199c333177d265e1df838490fb014c43e499580ae02024c9c13b09f1115e22b8c0e93230b541774945a26a0d8c8a74251928a09424c7d09f216a3fe4b4790b2931b44ec1b1915293170d0458d498782d60b1a4c2c053018a0202199c5c90665260e0d981b9058d25fe828836320a9227e44f929e92f70d9c8c545858b0a1972419c6891066313a4bcc3b923a525de0258ff492eb03540814973809a32fa4b3c26104ba259a271c05109c525c6066849292df1934998496d8caa1bfc90e4969899225a24b5c61f0c5610da4b4c4432d1e557c2db43a3828649f20f9c4cd03e655241d14965847606b40c54961814a2c524afc72909d925669cc8d94801b08a400649518252049c7bb4949a012110c8af49459fe6110c8444251a0de3fcc81c902304a2413a346d155236a5324283461585d2172a207c639116a21bc20786150d19219e3d58866898b1c8c262470f8e1e4a8a49ec32d255924d60e7856d0caa18c2497c00919511e9e3d38cf289ef133427b401980a600622c1c1b3040209f20a2c14502d1072e06b83c51542) (q (ReplayFast.packedGroup 6 0x13f434489a10d12150c2448a4f14b610ec39284fd0d12124403280712ad20fbcbcf4071866e0a9c24f83ef2dbe28040384a5b88761a246e88a5088771a2427e843b1343150ca9f41d1ad22074221dc6890876583c1478a508877268452d86890e8a13fc525872509fa2954528877d06565f9c24f83ef125e5b4421d40a189b6028252ec4ff27f1296e3448a5113421a243a28725149e03ac269927129324fca52ac68914a715143df49a18d122684528c543091126862699216916f01444d047718da622da260c7710de61302527d60f051d293637f85f30eb1292e3a7972891bb4af49f8861f2ac901ce03988dd22a922e62d788b88f271e4c4f847458ef61d143e14a3d87ba1cfc28541d183a248d24f7c7ad170e149c5d3418ba8360f540c58cd093b30f1c2ef49b793de28f2295c9b70a5620864ec88208b9f4a8495385ce87e3292c1f8907294970fc409390d4936b26d48d14a49800e276a520d70713b528f67b68135210d26f638789bd0d1627c64f8813102663f8212dc25b130d28eeab68692945718d431d8b10940b48a47f5812921dd20866b08d5a8f071bf43c140a7814e02ac410833893d30cdc19a820d058d199e0999076801b199c006497f92a2290481c42a7854e0cd2419c1a1033643e23d6c52b0a522de23d0ca050252049c7b2468d8d1a1eb4818468d8f5a04a47b740ed86561972008c0112d3e03b2333d0b522520b548c54011945614ec3448011244227a2008c0ed10664884b6e883301da1c8434687490d120f7428391f901d6488440a80110cce1e84be180068ccf144c04887490eaa1c843d186670a36147430e86290d0616049478a03042e16244f1483381da00442898819a44a61823c9c8330f2609747d7813112fd1e4e037834110651a3607685132442205434683ef01da206404887210022076c28d87930dfe28ec3d08a3d0122278cbf395f0947b5db4b6e4a3b8d121e8c341827b145f287c514c13314511e4e40a8a0b0eb203ac3c98117006a4eec2834a0381220c4c092468d81da1a3440cc0ed13d62064076851b0a26280c37e800917e5280e40a87210022585450a49eb8a26276a40cc72101da004434487a30a261a0c40a922104f628bc09a8a1e8f271d6437281172ab11a3691095228323292484a812b2071062e21a8657283610e41f6839081db14ec344922113d20642054c0a901da07420a4c1490315074632d81ff0c61064613c89eb2b9e27ac0c89221102a074400886830d1a0fbc3448793115209f478d93488f271a34008819104f24eac9108721102a27ac508818d0f251a360e881170a0e0f5440a801103225ad413c92210e4227ac4b5818d0d12612c13e817883a309e4390801103224eac910881513d61a243468a11031a0744ae787938d06612c60f83370862292a0e8c011102a1a244f582792442064434695cf03a11a3645e984b04f90746008819104f24eac390881513d628440c6984b066e25620c8d22104f21c8440a80110d1209ec50881912d6a06340bc41918d1a004440a8689244209ec50889eb03221e840e8955b2882074c1aa41d193d60fbc13c872100222054344922104f628440c68a0b17d20dfc32d81d0832309e43908011102a1a24910827b14220634999881528ea06445a98a3b147a42f416991248d1b09e44f595cf04f21c8400888150d12488413d8a11031a27ac1f7868d0f4220642879221102a1a2413d8a1106aa15f43c989589033485c21a9531094a0f54a30468da4421a2440a827b04f21c8400884ef0f46522c1ea868c82f320640bc812714051a36039868d11bb0d8c89e47938f260cea432c8651da9123e46e848f025604d47ae4a4b87e246aa524c127026643ba523c0532ac6023c0764a4182623e52006d161225242d40069018947b0b5c16a917a947742bc85182d121510ab63ac92790559285e034804293d714ec4f5801104f248843908a170a6a1bf43c194bd0c3e02d40c68958942f09e4390930d031a151c3449221142e25144c34a378f4218c211ec23d24e928d60658042946720640958a1e93d727ac5154a2f9f763fb43458fe2945328a482f4a2b8a7609e2514d0970d164232511c0af04265a424f5c9eb00221c8451181150a9a2964283940b0a69289e00482b50eb1288e4f5872114434c340c64a1fa3c2459c34591e893d714ec4f54a1b840e147a4f5c54713d5285e1ec8492942b1b943ac82a92765284e1b390ce94231a242b7856d25c631424f5c94500221a24244813c930f261c4f54a0f818e010a3cdc68906760cdc8a2857d051a15bc3cd4a03a0be1a2c84b497b92f645824fdc36720dd27ae87281272115270e6b88e56930f04cc09590308f37314433085fc82f32064093908c827b423409390e6825b04f4096817922a11e5ec1f833688af417c09390c887e304cc095902a855f0abca1742d9a28e04d47d640118a8e0042116c02f130d083e1308b0a83b7583c1604093886a00b41f896e28023024cb4f81db0126155413c87a50e8a1d4c3cd879700221a249109293102a5b74289843505b2583c28d857d041e0cdc329822c85b30cec91096dd13b5076e049969f0aaa09e43d2809300221d4c3cb922114165b7429a81db066e0cec16c851b07d224ba0edc53513b5024e2aa82790f4a1d143a9874f0d124884949879b0f2e1e7400884570126) (ReplayFast.packedGroup 6 0xdde24f83130e4a0fbc5e183770afa53ac19d976d0cea135a29ec7150f9d135e5e08bbb164e1c54261c5291b050dde5e18313093e1c9426b84d516d22f045dd83430a7a1bcc2b3935106ee2ee413f858088cf0de49b543778eca1c54a08931086df0bc404043518e2a2fe2189c00d17790ab629494fd288a2c420c5c6ff0c92062cb378a4c84830a04261418b806e1bfc9b582af287d01be2f7970311490036344800d00de062c12080f506a109062b6856f0d121f0c3848c48831701bc156800d09fa13fc120831327b2062c3bf8a1b087a5854a9283339d1a04d4706431385760de436c862b0c3e1b4c21995ef148a1dfc50b42418a8a0ab403782bb06f200349ec86890f7e090445e88a912d509062b6856f0d121efc0c583331891062e7a482bb06f21b642b6856f0da61a2427e84ff06d64a944fa88d113c90346163833a80df150c2a280d109b20904156800d0d1206341898209040e0cb4100818b10321d14938942100dd062e0c58439086a1d143e0874f06de0f54b684313848213640c680d1055a0034344835109fa1bf493883770efa1d3c1f6929b0626286c00682ad0482034426c818d0d120d4427e83770efa1d3c37e927107da4a6c18984d32842119ca4c806e88cf063424743ed83660aba1bbcdd114362062068c24109b2063400682ad0a62144c50d89450d1901be9de89f101a20d0c0374313862657ec57f802d02bb57c40ae4313862610e21b5c053141d09062a1824084b7269419a42418d12294c006849f06d6081c15684c909b6136426b818d048214d440c4241840e0804104825507de54c44c585230a26197c120825b08ce375a120c24124e9096e4d689771782096c31b95810f9623c445a868f0346254485d436b801a1a2419d833706a21c942be43518bf620a498c850c86270fb4c004235846a08fc31842ad8d1200341ec85431515010639284ff008101c631b96ef2b010036038897b001908ae9888b56801b01c400686d9045631441ec82ad0d12550471481311cbd0ab650f96628457003434483dd2c4d089e9e282270456400a088c3b9152900360388513001a01c434489cb0d1227241ee8071055a55040069729022e161c00682ad00e220a434489c907ba5ca403d860108621084aa096630222291c08b84d703a204f42d48312855b27241ee800d2cc65ca408b93c284b71f843f6898f0202235406b90388363284c4fd414b86d60edc1d040a782961b2204bcfc50252433a006c00d13921d543a7868914a2161a006c0710a261a2400689c907ba01c4aa081b0801b27243a484ff0e4a0f74006809713921d2427f93f900e214c400689c907ba13fc12d898500e2108421687250e920ab43aa892f0d1217f43a7849f1a22135c1bb813d014e0c4e1288456814f015c43085a9014e0c44aad42519452094212dc9c903631c941568312801b27243a48a5d13921c943a489c504b601c44e2842108621c944e482ad0eaa148c0db8351036217b40ca80770e9e291c00684d714420942514c127213e433c7fd846b2185288600684df0d12150c2a281d108ce1a1c09387cb0442427c86790c3217620244c94a13824e284a189c7550e9e4f0a121c24305bd025e1898091012d24be39289c90e9227142f9865300e210b42ca820d09a655a4497942e938b272403889c50eaa1d3c28993c2938b1c9415640978626025c4e2431381d60494189956894070c341af49c98d1228844e48a02944f1dfc29a4a2180e2288426c818d0a2605e2510c9c900e21a244e5400f91aa003c3f949c99392144c03849c9939201c43928a1f0d1213f40bc954112fd287e51394e29403035c080428984ba0a224e4c07112f71dfc52a40718d1228040388a1f18a2525415d837905824c34a91969f1031122615d83792a7e0a3c244479b8ca65f7a153c49f242d062e0c5843480e301c45008a1f054e0454a92972914650a9e50f807114020a9c5179729022e161e4bd854312890a9e0388a01143e127c90b83ef09b20a9c1ee8a2e854f28843cd89c913c20a9c2bd8587145d2886344941b276a28ba50fc07107b2598c50083d90d12150ca9f88189407150c9634a0180e21a242a287c0937b1a2c67b46a18cc61a824d0c52717cd23de0d692ba8d9b15bc36644f7877613da262c64b09890bee02b82fa91bb012caa94197832e547a074c0e91405086e312821a8b430f4c2d047938f6e23da3a6c6db031912c63818a5680830f6402042ad822a49ca068cd7f08ca3552038c0d10eaa1d4c0388a1f18a21d34392849f055a28a2068c72501a25a7c510443d825604a4712425b893e0a9a068c0d100e21c94269825b0a8612c421e81db054e1d2451744b1a42e10f64a2897a84b71a2452980710d121d1427f8a4b09a60344392825b054e076c07a9788854f1b940758a0281a303442a286890f7e2062068c543093e0a9c038872509fe13f434486fd096226842a2877127e24af40c5941b11ba24e407594990c3a188426b837701a24f2c04b8077006a052c21e40d1a7e2188c30e80d110c209341ad8792934313fc5258071137912c624f807109fe148431093f1149626f2153c0710e4a13f4344849f2a62151432b865b054d10ee1a2834116910a9e3df879a80e313f434489a114b601c400483350676074c37f84fd0d12150c24884890cb60864b3c84b080e3)))) (q (q (ReplayFast.packedGroup 6 0x3f407d80752d7d2b8e09a8fae883b033420e4ae186ce44fa56ed7692c5e07f24e9c62b13a52b5e0ff82130c612b4e84991e5097247224bdc97b078e47924d3c2071152269c77d4ad182523f52565c4dd272527064e0815295732ae4099812b205d2ae6843812721c52ac655c8ab123b60f0c8df4ac58d1611ba0f4c1e902ad2b0e5618f71025240ca561c131024e3e3a55fcabf1ec204a48124abf8262049c7c04ab9878a2ae255ed4a72502092255cc3bf078e471a55ac3bb078246ea558c3c107924702557d0d1024e41c2210c3470e324d5428241e78686079a17ac07705e90b2e33b864d07e22564210842d2d22370c16586b50bee57bc4f382728e3b045c28343458e3a19b41a24aab8e363642262c7b10cea1312553d08f02623f92552d5ff01f6129c90b46038e1a1ba430141398c9204e2551c6ff0be20e2a550caa1026a04ac7c14aa1a18e04a47db4a85af6a04d40958f8494f7191c2b381c10cda2a1241ec71714f5106e24b841a868b05f41a2828105c620f254fc3450cda2ff254bc47f0c9a10e235fc8cb299a52fc60144498cde0e6c35f822908912a56340982a95171c5cba44a898d02093a542d5a7309129fe32587b50f01120e38b83431f52120c47d4a7dab321a4c05183e117d929ee386871919c9205e40b92b894eb3f4409490d694e31c5c67347318dd21cc2536c885277217620f3c34903cd29ae376988094cb318c4d048838736220a449c76705061bec4494a639ba64a5ca664a61a9e64ac24ddc1672225208e1a28822913b09a499b8c952ea65a9491989ba86830b8c44e422f868208ba52ec6dd0eb50a8e17486ef0545296e40d984894af09840314823b092208c5fe4a558a12231e6c294d2902f231c42288173041120e24b848294a71c8c37f959694a31ba4ae994cc949f07647e648a584de229461244838df6120a526c71f050a4d4a522c73b140928ce87281291fc128be33d82692f0928a683b812721ad288e247877f12b1288601480af1409287e1968d48941f14a45074a179a322fdcc244a1586d60cea509cfd1026a46aa479c8f30252049c7b44a0f8e2e360a1abc35700e5199e33391aa94131d641788a1493f7032c10195be93cb188431386ae8863274c29041d183a2288c05a41d1886207424e9c6210c4e274a4e5d58129622e8a4e2c00919c125ae15d837912d510ee21d89c493930bac1718b5a938b2c7419f8b1a935b1f4c29049ab836a05a24d3c1bb0eb90a461488b2c934b1b4c36c875c931f0f4ca1e498187a65e1a3cdc3910f3650f24bdc3c9078a477a0f6c1ed005a5b221d7c3af0f7d25463a587410dc9043e31186290d65039e08780e6926b35a48a5492f8d5a1efa468c2d301fd22f62e88558908f211c329809f087101fe1ca839300fe59da447c3c9077a4742007c4cd001d215632b953090731c1c5ed47c38d0a24d23a2c0cd2a451cce03c8c3a8e0f2d641a68b6e8d931bcc37886f5192d1b0e33d8854829306bc0a4460198c22dca2fec6e9297517b6386931f0e6514f6aca80911c35120e141920c881b2d945b5838116c10ebe3c383af0f810fb631b86630d850dde32286c286df19bc37995dc86d70bcc1b7435180fa20e2189d4c927f501be2fa806e802f2f7c5ba8b5f002e2ea2188c0d9002e36ba148cb231636005c58e426d81b22d4a12cc1a7033e066487b4201857610342038e208317189430f8c870d5d058e064825882a712644d3913881430ef41e191bc80db19ec64786b0808704541ea850c80830aec1e183b71e7d003649c800c8033144c4fe400d808601b407a84fd2c5218ac370861f001a1dc46c6930d07d2150c3a9969f06621224163843327b25e24b098aaa801b01b402180f50c4a187c369800d0efe14c40b180190d62010435740198c3e189460086df0dc215b42b986d309fe1c9427e87550bee31a400c80a12a4a2a72050c2c70662054c0504163857615b46cc8ddb07023542021c939062613f403696290dc213fc3928163261a150c1f4969f06ee010c3a9818b13d20a3c3ff4043ac52189430f80430e0e1d54afc4163862613f403696290c4a18b4370861f0da613fc39285350a8a010c0ad874f02c6054c2a1862d0dc20c9c19e856f17822e3c3378b9d0a7a2eea0b1c337066a0ddc3598429090608640b18080808718ac30f86d3040257bc02142018c4a187c35886b50b8e559a0c5c377155500661b580190d6901b627f872509fa0d4410086fd031a55a418987b10c96363413683ed031601b4188418b84021bf418987b126b60d4450d872509fa192c2a29569031a062c1988cd105520a443ac86970d560d645f78b6916fa30244a8888e84030d4427f84fd06260804136c93904dd08062a2826d09fa13fc1a88313066e09a4100826f135600dc55a8921157a4e5c5514587868e4d42188d3fb06221d6434b8a0889af4754ab5912a84db1c9424f857d067509ae135826d01010dde19b826f84de09c404043518a8a2e7424f831309fe1c9427e83770c961bf43d8935b2ad2150c1a8857d065a0c2c0c584d713021d94c358b8f16fa2c9c59e8b0f0b0e2ee21a8c31306ee192c3d8939f0e4a1bf4ab4827f178613fc1ac84d716d22eec1a88b268b0f0f8cbae44d7a73e19ec35886b50bee0064647437797860ddc5e086f32ef22df43218543171e19bcba4871916a5) (q (ReplayFast.packedGroup 6 0xc7e2e285470f7d0c5e0b8804b2c2a4c340718ad90e8a03349a7866705760de42b686d90da61d5c2b7875b280625bc0de8a3701ea189418b87a311662fcc179969a862f0d7c2a5417180965854986809101c60aec1bc86d90c561b7c4f1807902e22ba42764171809658549868a3705760de4048862b13c605c44f0960b0196219403c8ecb2d4a03d40f180e319ea0f041af872d007e1b6431286e10ade15cc36984a31cda0c5c3ae87df2e161c144de8061105621e444d82210bc21efcbd1879d116204b42038ac4862f032c03b80f50dc21d44b2f812113d105c636c86250da61d5cb15949480970d7c0258019021330dc07a8c2a8097144c084835f0db21b4c4fe96510efe14d418b85450a86546c02589a502e21aa44d34171934a59444fe86250c5a305c126862d0dc205c44f4404b93860c7c02582bb077e59444fe835f007e1894316861f0ea21efc35980ad0196081c0dc808304e61e5c110823908da2b6a18fce2d024e38aa18bc3fd2ca227f41af856f0ae20c5c4d296b909ee0c7a0b5c20d02d513de31686e10f3a0c9c4f4431f938659444fe815b0a9610fc230968b10fe08345f689b105760efc01f856f28ba014402791a515510c5eb28875113fa0d7c15d83790c5a1b842b78571062e151c3ce83b3064e1e5c1ef8335015624e41b543178c4a18b430f854b0f7e1acc18b82070f2d042628986d90da61d6c084835f13fa03d4b4596510c4a18b430f85311436300460c8bed049a2aca084c6d30db21d6c3ab835f0a6a04242a2965113fa1b4c36c875b142a284427b8bec821359444fe81bd06be1894316861f0ade15cc084818f0a8e546c50a8bed0d6a0934593825d177904262b785712d720d7c2a58461063e291c8fc8108802b200442e80148bab1b842b6857318d203421afcc610baa0d7c2a68c5b06650d7e630889912061b4c63086d90eb62264089875706be18b43708325056a53fa44cc5d50d9b0064b0a45d586be0aec1bc85d5113215342a994e32d3e0b0436648998baa318448186d318c21b643ad85d506be18b43708a59064917561af82bb06f217542a6855318c5175663086d90c4a187c36987570baa5bac07a8c81180252522eacc6118ce4c342a7862d06be1b8419286d30db21d6c3ab86250ada187c2b78a150d6a2fb4a01949509ee02d4bdf8a8089ef1b4c36c875b0ada1d5c2b786250c3e18b43708325142a1ad4a01941918960ed42ea9495037a1cb42b988c92f7e0acc91a9603005231d4a0282bb007e018444c8e751e9e13dc7a048c98c4a18ac19d88c901512856312861f015a032c45482070042581c50a4c6798c2144c6334c858972372a630c35f0f6e15442aa8557190a58546308332990b0aec1bc8c638582582c1f446cdaf7e0e721afc6d30d9a154436c854d0eb61d5c2a78c630e5a0d7c62b80db022603dcb278a590052034c30480cb1a66247c641c3b5103b3c3c733881d1e0d1826312862d0c3e1ad4a4a860899035bac07a80b498eb067c0cc8e9286bf0d7c29d8a1186b2097c74181271ca11b36986835f98c61cb415d803f06f218ac2b7857101c602442898bf1000e28dc29b85390a76008c0f1951b0766056c7368a110f6e155c16089e3019652544328de10fbe069c4de882b2a0608841a48d3506be38cc79084430d9928466318513146e001c01182bb06f22fc429d80910db2189431586d318ce140c2808553146a278cbc2807714220d6441c8e5102663c92633c6d90c4a15b42b786d30eae15843ad83db14321d14605940298c7318c199854d0aa227f436986d90eb629640bd4c638a26585462d87b70aaa3186a9297c123f2269262dd61512071b64369969f2f821d6a342c6851205124e03580650925315e011806701ed2a3e2cd8a8e956f5854a07930c93bf01ac0348d1c887b18b4312824b066e10f455b851313bd10f619b82bb06f218ac370861f086610f4b05961b13d12ade655843b1dc639a475a8ecd08d638ca4efc62d0c3e086415e89fc887b18b430f8219057a5852199c43d0665162e03c80b483272d642b785730326277c55b406d8b1601b204ad2170129314e86f81291fad313e1bf980c938f271c1284c418d2e562255ac3c515692b8e5719150987704a47d349df96b2277c5b74291844e0a4261ac51312fd2b7656e86b0946f0aec1bc97892f420b023b0c2f713921d82153c2a70a950b4e18d8a3685a330d416982d11ef204a484c4c35986a0b547d28129217d27264e48b3305d22d0a1fbc3f70a9530d67bd8129213530c6aff961487e757fc40c41d58056008401481d507e530a632786772cc20334b154c25839a17e40578595005a5f82610c5130ccd307612f93bc93d727ac4ac4c1ba4261e02607c12721d5303683e812721bd30262149608980f1934a984c058cea17fa601c5ad0bf110c69868430936306944d8819f024e42da4bcc3c7078a25e25fecb1b16922ccc0bb8b5e97ef3fec0948f5a928b25145de4bf181ba001a4b0c96117092fbe5828b191606036458a4bed9c92049c73d4beb97ae2d645ed80d916dd1cd638695a50e692f9e19a8a2897cb1c9427d94ac8f071c9437e8783001a1d6a57dc4272d650226b82808895f33e2c098902e95eb417c579c13322cd2bbe0948fe495db43ac0948fe684a3115c128813c95d7032c28f80f51add2b9e2d7958495cb) (ReplayFast.packedGroup 6 0x2e941c08bc8809700640258a5901a2081c0658c2f00fa01ec0c5827c81a30064312856d0c3e15bc35a85f918a258dc5eb404b828e1894370804b27b2081c07995db11520342079c019190e01f4b2585d480970ff4025801905760de4312856d0c3e15bc35a85f918a22f5cb1b80f3183211b40ad804f158e5344761415b803215bc2b686250c3e1ad42fc8c51057600fc030887908de3d220a3c0190c4a15b430f856f14361ad429d85f902b6314400c8bd70ada15bc5e78bd91746183c5e34109896a25ca071c0e30575003627d800c81e70aec1bc86d90dbe15b436981b50566051a071c4b509763962054c2bb0ada289452f838115190256296963c80970aec1df83c11e8500660258019012a076c04a80190152012c1af81092d3e330204ac04b0032045405483d906be0034283401981520064b29804b07b20d7c04a85432a7e038c3a986ad2cc9038e025809509fe0064b2980a92ca25e84066952301220f641af86250dc2150ca9f88a50046049407182c9058a10145418eee81c7189405480192ca60334b2895232f42012c04a84ff07b2229403486d90c56187c3698add14324eca04ac0192ca602a4b2897a103c65c14066952307fa038c02583d906be0aec01f86d90c5a187c2b785730ae21b4c9e78a0b102a1c7473680f32cbe0edc4868a19155a1d643ef846d0d5a1f54030953f002a21a421f968d1d25006605480192c2a1b7c0b580f52f4202520b5c04b06be02a41ec800d00321c74370961514160fa44f440f38fe2395200cc01906be0424054c04b02d65a7c986804b06be03cc006816b2d3e05ec08a80fd09fa02a415d83790dc2187c2b981710ea60b0cb8480772e2e03d4055853481e7012c0b8875302d60d7c316960101e6538c0de817b17fe27d42a580110f3a23ac93b821b032506f6025816b01e60aec1bc862b0c3e10dc0b8835f144e0ccc5ff89f50a961e7447587a5037903ce02581710ea605ac08a80a906be1b842b6857301e65a7c07b8815244200a461797bf042e03d4b0086250c5a187c05686b30f7e00443ce85472c624c3c0c941dbad3e05ea0b8c16b0db21b4c054875901e60ad478d416b80960d7c15d83790dc205ac3a986cd02e20034b2882c50a260b0429e8a3682e3012c1af82bb06f218ac0b8809103b6144c0b8c16b0dbe59440b880f50efe02520b8d651009605ac3a980a906be13dc2a589f519565a2c0b887be82d7012c1af816b001a3c6a0b5c6cd0db21b4c054875900960d7c15d83790c5605ac048851303b748844f1416b8c4a187c3579651138622a464f8bbc815302a4025874f06be05ac0ed800d120605ea0edc04b015204541ee835f0a0d06f63ff89451e8905ae02581150e9e0f743aa835f0db21894370856d0c3e15bc36980f318ae141c51a800d0d6a0b0c0db92e281e7538c02540a98d9a012c3aa86e10ada15cc0b5804b2c460d7c36f80a909b60034466965101e6144c0ed40f380961d3c1ee835f0db2189430f86d32c165a9451a89f50d6a5254a918945138502a6b17804b0e9e0f741af82bb06f21b64312862d0ada187c2b786d3102a141c50592e3276e1ad405482c1261a2adc98197888153189431580f30a2614c4b2880a9067503ce57585348097012c36c86d301e606f40f3875b134a089428980dd0dc215b42b98c3118ae03dc161807d00f631a4348965e844b079c4d2804b194e1b4c36c875b01e606f406e862d0c3e15cc2b8851318ae03dc01a807d23f21a446c6821902460cda0f3c04b2f8203ca0decc57287103ce0de80f306661b4c36c875b02f61dfc4d286d30db21d6c1af853512d6171ca7a831e81e74c340de89a50da61b643ad804b0dc215b42b980f301ea1dfc63482c315c903ce0de89a500961cb407986e10ada15cc74081e7042f0b0c931966483cf0aec4368f0f1cce0f0406b881d07a22ba2079c6d30db206f43ad89a501e610a469240f383ce06f44d286d30db21d6c025835f0c5a1b8406d80f30f561e744d38327182e10f2079c9a50da61b643ad86df0f7e17d42fb8ae909da152c2308afd01e626120f3c5230da61b640de875b06be18b4370856f066a0c9c19e879d02b6079c47d88c10455079e3e68b3d28fe2f020dec04b0c5a187c089964f037a4c340f3817b056a1dfc19d93fb0431079e0de804b0c4a18b4370856f0ae6085c07a877f0f4a1ec4b45832515ca056c17896031df609341ae81e71dfd085e0de804b2c9e0d7c316861f14b208942148c2b042e1ab4ac9892e844b18b4370835f009606f43a88a59064a0aec1bc86250c56187c2b785732c3214d41789603044a0314af7824d08760d5477f4225822603dc15d83790ade15c4b4d83df044a15142a383b2844b18b4370832506b2097c77f41bd809608940de817a844b4c3402581130db21b4c3ab831708520334b058224837b1b643698757037a30ca18bc6d90da61d5c0de804b2c9e044c39680db18ae296407b802901a61824065891f190649ba0b5c661058e05ac16241718c4a187c983404b8db21b4c251875d062e15bc0b8804b2c2a4c340718ad92e3633d41af85c50f56151c24486a7281e393c0998f128d4f01ac3ef872d0e0a0aec01f8e6d07824be444a935d190a610a2e2c0e315b21d1451b80f505760d7c1bc87bf12de152a251c317009658549868171019a28dc07a835f0d4e))) (q (ReplayFast.packedGroup 6 0x2f6c5ec8587178d041600c827503b208d43cb4095803214442898a2912fe286c19d817912da2b5c5ec8ba3170652cc32f8bdb1762190c51f4047820a011c2a8810d0a2214e429b853b0a1e144c2df852302de025400c85bf02de002453a82b10dca006415a833728ce17e439997fb1806169407b898b00520d5c05f91fe812b0e74a3387332ff602520b7c21b042620f412892f2821b14e429b853b0219057e1ce8a74821b006428785130b7e148c086857d051a5efc1ce816f02be086a0b7c327042607641bf8275277d057e3858523067a1e4447d87cd0d7e064c5c3410d81f6037c190833d04a2084caef821a808f04142a880190a2614ec29c8511008e06ec004810d0eb61c8c10082af14ea5a941ce94670586080c0af81fd02de1a1a086c0190e820432157c5130a76011c0dd8009056a1d6c3918359066e519c809946f012a097c62941bb81fa03ec03a8029015e06ea104cbb116b22f645d18ca116dd06ee19a8a74808f006429c853b0a1e144c29b872d041215f4bdf87230e820e74000953d2f7e1cb406d809714ea2bb415e8ab5052206ecbc785fb04ea137c07b8221005e1f6c41987cb2da61f84023942d17ed082607e807501f600a405780df2c321444289944b06420cec1ae82910032082411a4291a782025a147cb8508ca2e5212dcb71069a2d6a128c8fd11f622043e689cb168a2ed45ee8605174d086e5ef8b8917c22edc67e8ba884272f5c5d88bd9174633f45c1418bb0722e22082c18b0aa214ec00c85110a1e144c514897f14365a9422b8105066e0cd4109820d15ae002461285a90d020d641484105803225fcb5287610afa0a34bdf8661016a02cc03a81cd005204142d585ad05fa09420c5c18b043508965cb8465170d086e2a88c34842f0a0c91542018dae29720c5c18b0aa2144c51480190c3a14ec31186212d4a286c56b81d10166197403b802b0bce144c0c7824d03e70d743cb41e79712079c5d4418b8a2215440c5419391fe23ec43787cd297e2f645cb8413162d062e0c585131451062e00c853b0a6e14e428785132d4a286c0c581930be6179c37f85f10b2a0ec410682af016a0cec4a8807527f2271a0f3cbcd0bb22f820edc8ff11f64da445787cd037a371c5d68bc511da2e420decb9f288a2e9a0c9ca1b0a1e144cb5281930e461a042d385a9003206c44e28335037a1d6c36b835d064106f600c874b053506c600c845704a21d2c4a882a904b60d946064193832606c422b41938032500c4a882a91501062e00c8ad7308d05be91681b702da5efc1ac8abc82d70f1c5624147828e1e0a0adc46312f5051e3d98be4823b14c442a41098832260207ac28d1141038e1468b6881a30eec4b940a994820fc2025c3bb03e501060cd8990803305ac06880e30aa600644ef805900aa012c15d856d0da6310c07a804108fe04740548cb3021214941c08a7f15a904260118021003215b441a8a790b8629a2020c0f5009600644ef805900ae015415d83790db218940de8193051e11b40208147158212d479d86128083010415d803f1e9a39cc0848f3e81eb310c00c89df00b2015c02a804b0ade3d447608f3d18da2a3a071c0d100960aec1bc82c102b6038c07a816f2c1608020b7c0190ada15bc51c8a310b8628b20adc04b05760de4160801913be0164020805500ae00fc62180a918da0474100840708da3d0c79c81091cdd047602c80550032277c62180a91966015c2b78a391462062c2788f3a81eb014c02c846100960aec1bc82c10032277c7a38e3d080e31e450e40d1809603443b8855701a2012c3b885550096034400c856f0ada1b4c53f85f901ea056c3ef804b05760de4160814702de12d408e415b80960aec1bc82c1003215bc2b685f91e8a3d440ed816f08120e7471240d182b6154c068416f803215bc2b688211ab205bc6af415b81a2012c15d8379058200649868537135e5a7c0ad40e3809615547aa40d181a2155c071418b803215b42b78acc823b101c7a140e380960aec1bc82c113de03442ab81e701c6012c79e8f4505760de416086d90dbe036c63684ed00960aec986853907d22ffc5f88e3b1c4a110c2048d3081c7012c15d83790582038c312930d07d2047419b9615040e548c0c5970a81c703442ab80e283cf15bc2b885370a720eca071c04b05760de416081e701c600642b7856d0bf24c341f48bf104021f7c29584511ab1079e068804b003215bc2b685f91ea2051c00c94b50f75038e00c856f0ada17e402581db01c6051c3ef41db803215bc2b685f900960aec7a58f511cb612e40a3411d80963c4a068c04b0ac204740ed848508fe00642b6856f261a5f04a92807b0bfe58dc06841db8096158423f848700964c340add5232c2904760ad81db00960474be0930c823b012c00c856d0ade17e47aa96370239076e025862b0ada187c2b8961b244d047608e8d6b0a4e36c20dec05500b200644ef8c43015232cc2b68193158211445674193988600644ef805900aa15b42b78a9115922b7c0b78cb2802b00543ea418b803254520bdc0cf07b21f9a0b8c5c30ab1012e025816b80323592025c54f0a9a012a0adc01905760de4ac68c49028f00642b6856f18ca051a025c52f0aa2012c78d4147803215b42b78d9c8097154402540f3a4ea08f413487968097144c0258a9c81a3006415d856d170a) (q (ReplayFast.packedGroup 6 0x5db2115c0190af9089600c969c84370064b48421380325a5a075c01901d5082600c82b88407006415541fd80321d0a0f9c01924e5079e00c95ea81cb006407241df8032558a0edc01929b106c600c95648327006491d418b80321cda0bcc01924f1057e00c9260813b006404e413d803218c2086c0190dc9011e2968046820b0064a21956106b903ce31186290d5d011e29d80468167260cbc7407b83be2562023c5230aa2144c03d80b301e6193c51780470a6e14e4288822d107a079a023c07b0aa2011c28980b301e628bc1ad810517ce28bc02d843b2b4223cc5578a1b0d6d0416156861707265684018855d01ed03ce2a885230a6e14e41ac81fd020a03cc6658225236104163838208816701ec2898551008e0de429197bf016604143278a2f0a6e14e4288815f107a08ac1604105af7e15441bc8523021a14dc29c813d02be0414101817881670064289807b2f7e074c2a880470166193c51795e30a6e143c29c8511036249820afcb8917c22edc5d48b470c86106a059d7bf0aa2148c15685370a7204f405980f3020b08945ec40f38436064a059c18b17b501ee289804700f60cdc05982fd12b102ce2a8833702bd01ee28985510a46076c08286890a261544023872d2d660aec29b853909aa0a34a738001059204e461e83932b420e5403d8623005a00cc3af86b7076a60fc07981f30166296493e897704421a34561898d157e0674c21936700c21f2c44d87e10bc20e6c57c937d02523d62082c513020a154414b41058a2615440238523020a076e29b853903b608b2086c5390a6e148c077810d04262f6a082c5510a220c44156839d29ce29643af8585020a0a42188c97f05fb02cc05a802d18bd0ab607d80fd006201f41c6419383262d62023c53b008d05be32486b2808f14dc0b780470aa20ab2160cbdd174a31bc0dd42ad8032148c28985390a2208b441e81db0c9e5d4c0f3c2ad04560d6c0f38bb50c0225f45d3422b80325efc930865f0f1a08ac47e8bb5174e2d144519810855b2f745d284c31659076e0ed8297866e29d41ce8a2883b720f414b81db176a2e9c37684f128fa2d720edca630dd2076ca6d833d16420764c1f429797ba2c545ca8ba50c8a0dba116cba9176e2f845c48201092e190c60784c08457595c531864305f9085e5968177168508060de8bde83cf298c5c58b21250e2d8a0edca630bfa2c243238b76837b2ea42788bb682ab193c0e7826913da05520b7c5370032011c3db936b037a05bc29c851103b6193cba995e327922f845cb8b8717962dcc59786010c7e488a0edc53926d62e9c5f08b97170e2f2c58b8b7307c619bc532416f803206f402387b726d6148c288816f03b6193cba995e3174e2f845a28b8717962ed459793c70df603c41c08d19292631720edc047037a05bc3db82ba82df00643db85390a1e144c004828d29ce076c52c895102de1ada0edc41726d6148c3af85bf17c22e5c5c38bb516ba076c48441bd8032011c2918511045606f40f3975304022e2458f8b3716c22de45bd834f042d080632187b70c9e578c9b586c90ee623bc474888123e6080419a835b233a4c4416041e78a461edc28985390a2208ac0de936b06720c442df81e7045a2cdc5838b6116f20a5c5bf422d803217a43648643045a1dcc33788f111d20ab40df8c4127b6586451443118ebe1adcb0c851f12b106f60de8b6116962de45c48d3b16f506f600c87b70012105c9b583112ea6097c18b831f11f61f343ba81bc863f227c969867116510c5e5d48b5f16ea37245db43118f6e0d6419b825f233908ae00c87b70a2214e4287851304560aec32781d32ea64984af181b085fb34bc6268a0f1a6108065a38ba9179a2edc078838118b906c600c86bd06ba0c8419186d70dba0804a2987572b9a0bd4a9e8697018606c215dc51300320cec164944b057608044ac82f51add0ab61f186430ec613942ed8565178908b65c58b91161248c459c422ba6d60024bdf841704562d2c5c48b810b0e2dfa115d36b0a4608b4a5f88e923e63404115422d8c862ea458c8bcd17320ab4052838107c6235a03dc0190012036c9fc95cd021601ec11642c98c521b1cc1f42c58cc633c4ac042c196520d3c5b642bba896539c06f93f704010ac613a97bf062509462828b508437560404ac8e923e64bcca3c871916a1011e04a804704360944c1242af99b60c44686425181de148c29b853904272f5c5ec8ba317062ec410982ec8437011c086421391d247cc477888114864ac45c541bb97664ac45ca410d8aa214ec29b853903762e245ef8bb7173204345d441bb83762f745d38bb5044a13c48ee41bb8cc6148c0dd42038cc606ee41e93212b01064e38c8ba317060d1ca4b4047808e02540dd81930a6e1544289853b0ebe2964a7381fd96be2dd45db8ba91b922f820ddc047012a064c00485370f16154428985390ebe1d5c2ae8a5905e21c8c07b94e700620d641d983df24de29d40658934832703f42a8855c821b13c423291dc812b02540868bd70a4614ec29c8bdb17b2298c5c941798032148c289853b0a6e1444514897f06762b5c32f8bdb107a09443c6410d808e15442898178812b011c2a8853b0a6e1444289875f012a00243ab8723021a05e441c820882f305e40b7ca29143625fa086c0092f7e539c15985930cba04140bc8b59179e) (ReplayFast.packedGroup 6 0x51e5a98bbd1aca02ac1808337098a2eec6c686fd0c960cc40068bc30f561c845879387109222bc287810d082e0aa42df8147175623b42a38b8e815735945de864f001a2f0c33b893910ce2ee42b2806f1756151c5c7816917761c6c33580ab17823634b9687a72b9e14445b48b3d173a2df409e87670df20a0c24b83e30c7e06fc40940ab801a2f0c5de88eb0f56193c33b8155083e02ac19c822d06a905560378bab001a2f0c5de87ab0a8e2e3c0b48bbb1272219c5dc864f0cee055435785bf11da22ac0af87cd180e0834a2241558ed201bc5d5800d17861c845de8547171e05a45dd839b11d619dcb8d81ad02be26dc0aa822d06520d44109415582aa0d520afc8eb0c9e19dc288815f052e0d520d6cfc9025204d48698513234105a63d585470c9e13542f48fa3273e578c0d68271079a26541b9855d03ee07e44f5406f9bba00365de806f1aca193c3c5826d07ee00345e08b6902d22cf402d8bb90bd62d4a136c00d17821c9424f826d00b608ac5dc8b530bd62da2136c00d17822cf45ce945b11de20c4a698b5282d32da45e086f5240e2d4a006c64f0f161bf418484c50f625cb46a7832f17762da459e85670e2a2e740b48bab0e4a051c006849f05361d5c2df879482d3125c2418893171e1274593406f80de3592060c0c1068e620c416406f977a2c3c5ce806f178209b4a7e406f82d22da45878d8d098a2eec38a946b16fa285c288806f164d09b647491f31a022d4a106c5231b1a1ffa0b4c16917822c3c5a99743265623d4a7e8b9c82d309b43d886fd26b62e742628bbb0cd20c0418483310f62192c587876516fa02940b483e3171e19e423a836f041a2ee461e8da4841b4dac01b838d057a5f9c4bf41698c8e159c0e28a7b0c361f74593881f10e219ecbe989a104aa5aa45dc40558686130a020cb0f28862cf2012d00f004a402c01196951fe604cc093901d0a263fea012cc571fe60f6c0128c571fe601547fc804100ae13ec4ba90030fea20140338065004201a403595bf03c653b47fe9243201d00960128069053209bc7fe816905ca083480742e5853200941378ffd0082015c02a84fb2006066c7fc8059202e137c7ad803905ca3fcc4ba87f30b3e138c1db901f2e1a4052137c29904dd0106020806500420f447f982a11ffa403c92183db82623d6a1e8c04105cb0a646a9404180aa3fe402c9017099a406c264805720060b941e8884100821cb44eb43d180b2405c80c805700aa13ec48290030336158a172c0551ff2016480b84cd20361324033806b153509be033802309d5074613d800e8397066c16a8df881d30f143eb4015a42219e4b04400f839603a48b2800f02324efc22b81df29c6452cb3a84df057a29641728029221244f403c83b507aa0f740579235007a06848ad916907fa078c00a41cb88664322074c26f01d2144c9df40e984de13bc00784332192115c06d914b214e3594074916103961324266915f09de116c01881d114b21d7a0e8c51107a20f6c92481d100ea07ca22dc5112d2a1d7c1ed94b903a10f6e2d3845b2a7903a66e180e900520f6cb4a875e8a03552450044338a2609ba1f3c1432d79075622a8162801f003c85381d515e610cc00790a700aa13bc023400f84de003c2a79160801f0f9c007826f18ae011a1f3c54d04dd003e1f3826f001e10ce2a69164801f417c13784ef078a077c023900900b2457c4a4800e87af113ca14426fa2ce2bd40958135229643247dd969301ba22cc03941d581b6417a074cdc318565504604864f03a901be3258316808b14b43db847f0ac209bc02285ef0f6e11fc32685030eaa0fbc380852d07ae01bc29081b1019603a49ed426f808a17bc3db852d0a7d011602287b708fe27942968a970c9a10cc2b085030a0209bc03480272be227ec01b426f808a11fc29687b70ac2140c280826f13ca2a5c326843301961e3c0d99715072200b4afd452b801a4cba27fc4b709e913f69198143250660aa0bec66d02fa209227dd00305aa3fe21c7c3d9071d042e1dc84090b6216da072c0e5021509b61368bbe863f1c9418f4489903622d424444f78c7256d2272c261160d0846175821089b715dc9a944c3882204a4a2b44c18dd21c34c3c43f783a60fda259c2750f4a5792258c7a519e50c86325959d255a14cc6058703064214fa251cc77285912861a38b02891312cc237c14f096111b60d7978a88c31bcc2e64451a87a160221ec54d008d10ee327815e886f1c94250822a808f14bc023441f8cee107c6004089811228a2119cb7317ba08cc5d34155866a055419b40478a9e011a121c4c31641006600c824285a7006416941d58032075220ec0190839107e00c8c2887ef00641fb42cb80320b2a20dc0191595106600c8ad681cf006407341d18032074220bc0191411101e00c889c87d30064a7443df8032279a1d9c0192bd908d600c823487630064a4c437f8032262a1b7c019308d07ee00c81fa86bf006492a42db80320b6a14dc01905350d6e00c841e85bf006416f435780324c2a0fac01903e9058e00c8162869b00643a642e580320b920c6c01903190ce600c8c1e866700646b7432180322bfa18fc0192ad10c5e00c92e686230064c3942fd80326172164c01930950b0600c884285770064ab042b980326022155c01924990a5e00c97528523006496f422d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x1f344ae94911281025e024806700460084092830f0a9e155c07b8666809301242a780210092370c10181ad003e0194034806b0922124c106897f14ea0cdc9a182bb012e09ec9e0404998ae008424796c500ca07e49218ea3015a06b4101833703fe007c02b804900a60d644df894d1242257449680ab1229083600f879d0f7d080e10680670046085c07b8202842f007c4a68065004201a4215923504fa24441308aa0841b06b4033802301f207e419886590406123c0ff92590839080e0fc80211b861dfc4bf41f992b20fc4214960a835b06b419e806700ca01a403596a3003e2534331846300ce008c03595df11fe23ec45a87cd253a2444bdf80f9123254dc4ae94e51a82541451141ad803e06b43ce894d02d305a448a41d180ce0194013806900d6582cadf8779143d016ea0d801f00ca009c03585610722123432b805a82fb019c035854d18ae142c24796eb2c15016e49e813e804b0164029852923c200948ea401f80b6144c0e885390a6e07e400f87b700b2135449489311bd2251a00fc17d003e24a4531895483f3047c00f41d182fa1a24006417d80f6019c034806500d65a8a02dc07b00ce0194034806b2d46007c48e805b023f14a4496405b803e016c488882f1195016e00f81e303a2245496b88fb0f9a51fca22891900b65efc1bd895480b7250448c805b122101ee29d8010803f2574011801f00420494032864b00f6047c3da81f718ae274c247411f9b1a359203dc02100ca14c40578c57023e1ec461a401f8c96007c485807b0a62582a03dc01f06565784325890b004601ec22581d30f325efc34d851703e901ee146890b06560024033802300d2570c62b844b00f6163428a927b0405007e00f87b50f62359200fc1f91b2e05f402980570492019c01180f912322444496891501e2095c00f41f980ce008c07c8065004207e418487b12bca0c3c91a897e83f33594363864b00ca008c01087b5064202bc04e806900ce0bfc01180f913921e820fbc52f183507763318a3a83a3073c134867b27a106b61a9862f04ce0bf20bec06500d2293c139805700a619ec1294025888600920b4c68900ca01a4110825d03a1057e337837682ab16fc295414d87d6196c09e414783ba053208fc52f1ac9041629d8d6481db198c31d8261038a5a0c20888c514f90396b758343060214cc29b883d01da4a8407288ff11f6206c4229821162a10ac927821681db1e2c5f540e5add614dc41e853306020d0c3c592a111fe23ec40d8845304203942158bee81cb5bac29b883d0cc603643c5830101ca04643068b3281cb4854198924f17f9038e33a87b5064101be5ad8b432ec62c52020d2eb16b1006e13a800e802301045a9801b12721514008806f16d235940718b3d05020b8c07287a5178236045ce40e59272010400d8545002201bc5b48d6501c62cf43908b530d124b3c593825d0682003c2598bc081c71c84004822b0fa61ebc28d850f0f3a064415a811e80df35940378b53067e006c0208547171e199407285bf01da12c407140ed808215145a980ed17550396020872100de00245a9801b0a8a00445d587570f4a03b2037c0410a8a2eac5a98d6500de16fc07286fd01db2e746e48bc081cb01046b28721167a2d4c19f8301003600445d580e50eae1e943ce8bc1066a466437a8607099642aa037cb3d00362d4c171973f164e359419f80410a8e2e3c332806f01c7205c587406f80821a0c00d8547171e199434482c9128a26e45e087a502a901065a9801b1786198c28288fd106204145e18b5300822da406c8bbf00de152c392801b0cc6141447d8845068e51dc24f9387161e0464142871912721fe4b72852308e62f041979215028e2e72037c04116a6006c5e186630a0a23ec4228b69263606fc9ce8b27270e2c3c15c83f50f8619645dc85eb178101065a9801b1786198c28288ff116a206c344893712660c040208b2703b201bc58789a90c764ae4bb185cb0d2618542df8b3d05c20b9c1e38bbf01c61f54400815f0a9610fc15c945d07fa0294be981eb0386053c0ac82c30aea03b20afc009044a4cba037cb5300362f0c331850511fa20c40378105967a534c5ce406f80822c9c5a9801b1786198c28288fb0f9a23f44518009051a5efc41b8bb908fa2efc18f851d0a963c8c0828bc10ffe5602020c01b1786198c5a9822104ba01bc1ae96810081055632c8dd50a224fc20a3c01b254223ec42288ff16fa149c32c86630d12229c5fc886b164e073c15c8305171e251430c867d081e2ee2055c529045d01be00d868904c2078c13a800f0f7e2f0c59383492ec60d7459e832b227d006e5a98bbd1aca051c1848bc100de2eac00d8b691b922e7200dcbbd1aca051c0378bab0e3e00345e188eb067a1eac39080ab161e4b3c59381c104ae055432683ef00360b4c5dd82cb068a05f40c68b3d0b7e550a0aacbbd1aca051c1848bc1001a2f0c49c8867177202ac5878b7d0ffe6124ba59444828f00345e18bbd1aca23ac3d5872101562c3c0a38b69061a4b3c5a98b2702aa2f0419d876300de00241158bab092a1c7c0af8bbb003612ac5be8a5b1119057e0558b0f04ae07040068bc312722ef44338bb90c8223ac19e86770cda22ec41183e116fa193409e415581562c3c0068bc30e422ef43d592cf164e095c0e08b53098a57845dd83451679) (q (ReplayFast.packedGroup 6 0x3994026806100ce3b240d28199034e067c76e8eb11e2a3a643aa86cf056e36fa033c04f1cca0134426803f00c206540058f0d003a393408a885d012e3c240338e2f10fa0f7478a8a0703463ac474c823b2a4d019e0058f0d003a393408a885b10c600fc0338f050482032c70c81292d3e39fa033c5690ace066a00ec03f109a002c786885b0fda218c0278e65009a15ac2b4856701aa1f1446a84c900c2052c0a18e2f1d92021470c80cb003a3b7408f80671e120f3c782819b88860e7a00ec04f1cca06840cd801d1d323ac41d18efc8297013c73288d50992013403081431d92052c77e87b904cd052e063804f1cca359c06a88d105ae3b74758823b0d9e549c78a81a31d31050e0d281a71dba5ad478a400b89de002c7268113826602e67888087808e0042005c567009e399442d886302963c1401f884d0fda1f8442f887b009a021c0898edd04a63c5403081a10336069474c8eb11d92050c2d78ae711a6088411d8efd1c5e234400580b8829713340a54087807e216c043825684db144c73f4257aa4a39fa043c7ed009e3994026856b0ad2280406b84cd0f8a3c1404580871c5e5b1c70c4241909a013c732804d10ee065403041979d623b740cb8e98809f095c06d8e4d009e3c041e084b90482217444884f5024e132496d8e7e84d704c47844257853e3c32027c04f01b6099c726404f81b6393401d826d1d9209ac784940726b24b6c76e8f0d099206941e28271112e2254402887b0ac64be412b82531e0a013c74c8f1507ce3ac213bc3671db909ce0988e4c84e313bc55d84ff04df011c788426b84d604c609881270266386473f97051e2109b606d8e4d0262049c0998e191cfe3c44065891a84d7036c7264267824e39fa12bc56b0aca0a840ac42538ace159439781a90792177a120c5690aca12e41c24239826641c2118c5bf23ed08be1158358845b1c3437782eb0506183409382a483f3194c0fc42278e4a4f9a112c2f91189088e377834305d6122a040d2e50101085e0918024841b08e4bd542038aa241ca0bfc17f1022088a082c3fd020907e61f5835683ef0cac14686ca82fb311c820943082df17bc0b740e5814a295a00dc68904c2006a00bc3fd01ca005c5e1817d1279005e072801682fb04bc08240e59aca0394bd883fd020a05f452a8b5b30de2d220becb4301b32cd406c8b3281cb1a240be8009065a074c47182f707fa07dc5a180e501e2272483041f78d1205f436b942700120cf4381832d03a60ff432c94b7020a299c47e883113922d541208b3e83bb125c2b3871b1111074698288e4835b03ac003415194de29cc64d8d9f02a23432082c0e5020905f619694c12e3a1f02082c105175103966b28b790a6605f407281ad03ba07442158b3a83bb14cc32b80ed0c2a33120e8c18b17f506b632b8b431a1e10ac0768c1481cb2e945bc96170d120bac377848b0b922d940728ba082fb14cc3318657121605f459d9681169d05f60be85330cae242c12a8261035a2d0c60a85e3257e053c66e85091b0a54220d6c5330cae242c386826104aa2c2c5cf8b3b257e0bac118417d8a66195c4858403161605f45a1976319b905f630a8b4e82ef05342b041518dd61c341a1828305d6499c0bb88a702fa213c46c815106d2175ca42418b97ea036460a417d85060d0c69c938e82f70cac1a58551245d05a60bc93f6803f007c21b4047803e011a0a6c01f0879047e00f817a823b007c4d640f5803e1b0a056c01f108d02ae00f836a813f007c1354097803e1a62044c01f195d020600f80f480e3007c3fc406b803e219a034c01f0581019e00f87e680cb007c04f405b803e1f4a02cc01f0ed5015e00f818a8093007c3934035803e1c4a013c01f24dd009600f80348047007c04040218f5e007e008801f0a9a1554010895d00b20124012892c8043007c2aa854d00a601240328021004e01ac0be941b18ae14741c889e31031007e029801f00ce0194034806b129a24c429d96a300462574a3c88fb0f9a516c496402380ae144c011851d0042049402485391252007c4a68067004615840e8811d124611944f889b5065603e202bc06700ca01a403580570a765a8a02bc05700b314e4494405780a624c400f894d00b2015c03889552b0e23fc47e88af114630444a3892d00b648fca8885bf0db616ea038c0531262007c4a6892d00b65bac4ae9479023e118202dcc57003e25340248065004202bc49184650d19014e29b80108093008c0108071024a014c00880490aa614e42ab805a80e30044024801f00ca01ac29c848d07de195c2ab81f680a70044297804980e214ec0388537012e24542ab804900ae014c1138088812f012402b805304920954038853b0a6e0226033806900ca01acb5189310e2e02244ae863708c60772038c0710113007c4a64071803e019403584910112151c024846300ce015c029806912ba5a8c490811f0c6e198c2c780711a4e2452044c01f00ca01ac248854700ca007c024805700a601a43df8089288609f412480968113007c032806b092202243df84930676253415d81688113007c024806700ca015c011805300d21efc04480f928865dfc13b8097801e089c4b389b2811302243334049803e253404b806700d2019403584910092151cb5180230042049418d8493067a114caef835f029a23ec32b86531222) (ReplayFast.packedGroup 6 0x1d401980fa808703f42474033891e037c070802910da281407780bd044200cc1d982f68067008c06b8c3b13f22a1416880ff16661fd440885b509f2009c0a081f116ba272424c87b10b0500be0948fd8804f04a47ce402382523df200ec08f0125006e0a680108017006c86b800b1841006e005812720ed002e00580dd2bfe5f048ba8011029a284c0488125098e10141b3800e8017002c86b812b010e46aa005c115001646ac2a68010802b078c00d400b8256549486b400780460054786808b009e399400e8e4d01aa009c003800b1e0201342b5856902021fbc3e3802f01065b1470c402f802a0074726813704dd008e0278e65003a393406a80151e1a022c08087ef000e159c02585690ad6013c732801d1c9a0354013804d0f8e002c780800707a6245c70c8137010a3c4471784232df900560058f01000e0f4c00a8e2f0046052c0b14023800e005422a8e2e802b15a42b5804f1cca007472680d5004e013400a8e19010a1f1c3f787e30f8a008c7828007005e23546b3942d09920e6411088dd02ea3ac4a938e9902860684764811f1db900be0278e65003a393406a8027009a005470c80850171008e003800b2a3a3c0200ac00b1e02001c1e98427019a052c4b88015066500760058f01000e0f4c2b58565005e0454062801d1c32109c06680330b420e540118e99006202c4bd281e313ba055ca908066803b002c780802f022a001c1e9804f1cca159400e80431d92047c0678065012e266c0d981111dba3c547588e99101620441de82d510021fd47829671088e0a6426480f901a6040a021c01d00163c04017800700863c541de8f0508e20632021c0c5005e04540058f01000e0f4c2b5856500be1fa4021802300ce06dc4058e99100207a202fc0c500163c040178115004e001c1e9804f1cca01342b585691022019c0648e2f010a010c3f287c901a603da021c02f000e0324717800b1e0204541e9942d044208a47588553099e010c0448a4b09a606c43a480a6803b0314017802700163c04003804f1cca01342b485670196218c3eb887b00be3c5400e8f05074213242a984ce80bf03140178115000e159c2b2805e822300bc08a800b1e02001c1e9804f1cca159c08f80cf012e266c0d9819681970314013804f1cca01343e540c580163c040178115000e065404b8ec9034a069c0cf8edd1e2a3a642c4821c805f001c0058f01009e3994786808b018a386409a8f112c8e3c141dd802f10d21fdc500826c818b022c003800b1e02013c732842715f61d147828e7f07761404017408b8992001c0058f01009e399426683d71e09009e0058f01000e00ec726803d1d3200e470c80331e1a0334213856712860f4c0278e6515f605944c7839529f63c14013895f1e2a133476e8a530e5e2a4a019c0cd07a604540b28022800f002c7808567000e3c341ea80330076250c7268115031a1c8c394850a8067022c0658033026a3862019c08b00163c0401980c512363c440038f0d2d3e04cc726403381163c240278e651c5e04c472680d5022e021470c8033000e3c34784800b1e02013c732842d12365acc782811109921534910414b8aaa3c62098c0072d3e3c32045cf09009e399473f80d7026238bc0458116826339fc0058f0102523864062808f02565adc78841118ad2159c088411780163c040278e65009a15ac2b487c701721fbc21f844302023c142649428822714e400840b98ad615a46bc4007800e39342778112800f00442778006805f15a42b384cd0741001e0238f11026a04ac70c8e7f01ba57fcbe08edd000e112c2028116801715a42b2800b005e3c341e08385096a02e2065c5131e21012e21f804b089e3c12019c1331e2100be0178e4d04d6002c2b48565077e0e0c1fe84091c3200cc76e80cb1cfe309c08bc3671d91032e01781271c9900ce08b85690aca002c0178e4d132e12ec78880cb1e2a0f743aa80330a19032e08b85690aca002c1df8383081238640178e4d132e12ec788803f009e399402685670b7e04c43968857032a06740d381a31d623b2474c80cb10ee13f2098c3fd0262548c1334131905200ce2ad8f18805f002c01f85690aca04540198f1507860e0c1fe81311dba052c78484091c3203dca71818d073a00bc01481fd05320adc0f180af135e3a641be80770e52063c758414b809e399402685670aca047c76481a700c2226c02fc5df0e5a017a098c0331e2a06a42b2856900160f0c1c183fd022a00fc0278e65009a15acb4f80f7031a39fc06981311e12102410a8e190f8e5a940458e2e82630f642a980898a0e1c942864033822a00cc784818d0e7e017e1c78f188067017c78285650ad2002c019838307fa04542048e192a4a39fcb52818d1c5e25a451e405f822a54a40c6403380be0efc1db8f091e0a007608a80651d920074717891304ed007608a80651d920f740278e65003a02244308edd08d63ac200ec56b0ace033470c801d1d6208a42518180803b16bc00e8479039a1d3c78c401dae2600ccb5e400b90be216c40887e100160ed402f83c1077e0f0c1db8f0d1e123c54782801d1d9204c47268067019203347178e19285a5aac1108229087e22e47584067809e39942b58567022a02244308edd03063ac200ec00b07863c541df8f0907823c34032811504e5002e00e8e4d007e21340058f0d009e))) (q (ReplayFast.packedGroup 6 0x28429d852f17be096c5b8941b17925d5c58a804f002e2e12050cbdd0a762f7ca9b809f91d247cc29c853703750276569809d238e12ec848409d896e12d4841409b868e0ba439a40418a76010204cd16b06ca44ba04bc00905520432015c44d01920c5c0154093866e002a048d7b903b25e2a047d76316b5020eabd941680e7192433d85ef0f261edc03996a901061aba045c203001502263db802f0ebd021e3568582810b11441ca4077849259b4125406da27e429416b911880cb01dc236403f8aa21efa01dd4250daa012c32b941b242e04fcb6f806700ca0e42017c08500fa1edc022853702ee121c2428477008e00bc2f485f70e961d0434f86950d5654f4b08833300765c44075809d00da31ac0968aa7136e27dc2668b2480771edc0bb8487005e1a540228333008e0214247402f8f6e05dc243848501560214017803b008e363401f833b015100fe3db8177090e1a7402283330d4a00fc0e9835e807f011c6c6833513b500ee04287b702ee121c023802f0d3a0114199848e805f1edc0bb8047005e5c4403e8004805f0214023803b010e00ba01dc07d008a1cb401d803f00024204b5984d4810f14dcae6402f808e1edc03e91e9008e01f43db802f034e068c0ce910505f6446a017c07d008e02243db8177008a14dc3968689005e021cb8d859729560f241e191c4811301344cc4087808e1cb445b80a123ce27cc9a2402f8d125acc01788b70aea223ca8140858f6e05dc243848501565862041c4850f6e0114487809f0a061d7a03ec5231b1a01144f74073806e06d49b587b72d5204e406784850212079c05581f5028901c62e085ce80cb195c03c847b246a00b4032821a80cf5f9c1f792268097019c5028067006624f40254065a836057403240678cae1e1c49e8033061e019ca0796dd1b7e01ca033c03307e50186027803316f22a9440c8033009e2de46e88d650a76195c3c086d5242e1e1ca0d80612f4211fc196810517ae05446d74061809e2de432b87810daa485c0488dd11aca14dc3c3941b00ca1c044d795f1246a0cb4bf3404f809e19649f88d65009e19649f8878100ce019403086d507fa14dc4d795230861019e02786590f0e01840ff83fd0e8a10743138c1a80cb15846b2406190320ff401995ff01fa03ec03a8a20809f0ff4019804f00bf206450280332bfd010e02185390e55013ebc4804b95ca064201cd41b1b1a192c01c40438066538c2b04039ae3e147c05a8c010d6e01e403b8c04806700243c0864b0f0a0cac01c803316dd00e601c8033002200243c0864b304900e601980090f02192c5f18b83006600243c0864b0f0a0cac5f1842b283600e458896df07264fa46094039806600243c0864b28362f1c2b281c500220d0c01980090f02192c3198dad0a722e4a019c03900121e043258be308561e14019878506565b7c01c8be30856506c588839327d22c2a019c2610066039400797890bf65494912403d8a6e2dea01cc07b17c610ac272878506562e24019811916c20c0c5a54033801e286c5024031aa4a2062017d5a12b521ada015c0c30cf2064a014c7671499009e11c919a804706ac27e401980b247ba009cb5d0a522d3a002c1df0026001424789f900320ad48668367218e031c11d80bd00562592009c005091e27e400c82b5219a0af485c82991f22036c84e804d2182004c874818d004610fc0138029076a0ee41df90e321c213741b69249009500a60d0803900c20df443c80a508d1008e09d909d05aa0684026802921ca008c1dc83bf21c6438426e942880530f640b1855f21dd004e84e90c105aa06847c8804d0072004c01490e501924b7411085b5101220fc3e582ef076a13cc05f92dd005a026c04c802e805304ec0d083c5004705fc2a4822124ea431a009d09d087e004c0114019891e006401480fa805f013406890e32d920eb426482050b4e275409e83c1084a438200cc48f003203ea013c45521c9008e22e90e28033001400c90e1043e123c018802308be03f4156807d2aa213a2011c027091d0066002821f21ca0064874848f1f22036c84e8023004f02fc03a80fc804710fc22e90e3099a042a00cc48f031a28142aa873b1ac9001624789f914b200640028d65007a009c24780db0046127c276402389c214849e9807100ea084a00cc0051aca00cc01e802715de123c06d8023008607cc03e807527a60064266892b00c900666b28a8500321484b74943d005e1e74153402f86e21e6a00cca33003200ba021c1d500fa07ca01ec033000a1b6c6b2879f0e4a152c22c8520804f0014247818d09b2123c0c68a4504f100661df803f01ae01344fc8a0103961fcc61d80432d99001654289f90066123c00c86210a7208f455080051466009c1a68520804f013c0d280db0046013457785610efa019c013803d01d2204402f835c80cf188430e82bd03f60cea002c033047a2a840d2848f01b6008c06b80c925ba02fc1108245005a30ec16a855315de001403281ed243213242cb8103101e0612002c59d2e320014c0b406582523f7202fc221048a264c61d404f8f3a1e7c0c6856080332a1400c8033047a0d9c550401993f200cc2a0801914060b7a025c1152e8900ce4fc8033091e2b4402583631509012e0d78c32808706840d2802708162a82019c48f006627e415a8a8506c62b42019c48f0086) (q (ReplayFast.packedGroup 6 0x4d45aa8bcb068e0b1201cc005179600e45aa82610a1223fc47d881b0f9a5e5409a9580807300145e5800503c60cec14c81c3127e24ec5aa82610cc612b42e5850905ce23fc47d881b116a1f3494e9581078e04d43ea899d03d500ce46291f30a0a2d5200bc20f17450016008853b006601fc002852f0076005c01c805e806701fc00b803b000a14bc019804d008603f2026c0050a5e013c5c1852f000a013c01984e526ee206201dc017000a14bc019803b009e2cda01dc0050a5e005c03080050a5e19643c3832d0a7200ec9f8804f1a0e34dc241803c807761bc0278b60802f001429780610076195c297800507de306c86585371ba200cc026893d2dbe019c1038083002e1c1c5b78bb10d8a2d02041c80308fe555203fc0050a5e00cc026804f00c2214403f865927e21e1c19685392dbe2e2429b83ef002e489c20c8bdb16ea2d1c3d48201176e2e64071867b0ece0a0c07896f703ba31c203fc52f000a013c5c4803b8a5e00146e8803a809b00149ef40418bde15340444005800a00d609780078a762ea2002c7b50f66001c0028bd6800f15443d98035009a001c215807f05d60bdc020917303a6238c83d407f8f6a1544003842b009a2d02003c007009a1ed4589404d8aa200d453b80070f66013403f834314ce2c44515870d011e22f413f8cef031501fe026853b25d6154401a8a77085619641a18b55251a1744a5b8223039e30e2026c551006a29dc29d87b3009a10ac32c8d4900fe005c041407f88560bdc6a486e70dae19643318a771a82074ca13833d296e299c5aa88fd013620c427782e9085657fc32c8a77002e4c0c0a7807f054641a464b40838dce2dac386928d0c6a174458e81cf296e028420682eb0105022e1748347090101362a8803514ee001c58887b3009a1284045404d8aa200d453b800716221744515870d00125c742508a672ae223fc47e84e526d207dcc018bfa806b14ec01a85510efa242cbd880070f662fba01ac77d0ef614ec3d9803500820bdc1ac80a701b22d2437782eb0cc61c343b28509068e0a04b40809b11fa1204770848b084256cc9a98263218a01342658a0d0391029e01a804101b20d0c53388fd1062198c11640418f6a01045b740a186862cd201ac77d0ef6001c3da85510f66287c58980350942023e588808baae20844240403596262c0c28488fd218a2c02003c7b5011e022c003877b0efa0cac5ac803501422d0201acb4101822f1a003c08b011e078c3da85510f6629dc003890b0ffa187401a80a72dce0cf45ac94c511fa228c5d898151745029e39483a5098d00d601a87b50aa2022c00396e7067a242c319828d011e1c3405382e919f205c496940a78aa2022c00396e7067a023ca7b87b5179d00d63da855114ee023c5e340078f6a154453b808f0f660bdc00380a7015200d405582eb22e62d645e3828105d6023c38687650f6a53dc35c81e1095e369a055cc7f196a32ec17494f681531bac3778cb4814f0d1c5ac40358f6a023c01a80a71afa2caa053c70d18fe33b461f40358aa229dc003808b03c6076434080a70da21b5c3bb81d7064a00d409e40a78f6a023c0458b592e3a1ecc17b85511746029c277947c814f0ba453b870d0eca029c6458d5901521ae2053c2e914ee029c39494c528fa23fc2789369194a337c6e040a78f12188c30e8a77014e238c83440a9a2e612a48b840a7988e05f40c385bc8143431447e8d0081171ed4047853b055e1ed4045808f1992028430888d88143332417491311a25023e30a8551011e0cf405480a116aa12fc05340a18152023c1a480a103b22c6a054c08f0a76097a053d6e71665028605088e1011e0d2419e81e30e1a1ed429d87b304be05ec4e48b1b16661bbca4295af0b7e2d5c94d95fd014d028604783490c760984331853b103622d434797bd0b7e17445aa929b029e07ac050825e814f1a044d1955c81434a6c381865103c605ecafe80a516ae2c6c5a58681040a16e41c5929103b5023e31d826101161c342a8853b14ce55c42e788ff12022d542df881b0fa229dc94d814f06d207ac175808f02f62cca047c0a318f60af41ac93bc8117154429d92eb06860714047866304c2299cab888ff16aa022c53b408f8a764bac3da8b58811718ec244406fab6e1eea025c06f00961ba431b808b0ee623bc4518b5f0e7206f49c68ba8811714a45d4406f80de012c29489ff098101be301804b9aca0016002853b17be012c0508bdd0aa2022c32b890b002e01ba002c08f0009022e0028b710116023e5c285271749022e02580a117ba154429d8bdf0cae005c0768b14800b02845ee8005170a195c02585510a762f7c00b8b1501da2dc4485808f1685001629d8bdf2c4a0ff402580a117ba154429d8bdf0cc623fc47d88b5108a029cbd8865901162d0c5b8825b2d0e1fec1838b2d037e186408c82b9000a2e5414784f704ca103c384825506b22a22053c8b5103618e41fe804b01422f742a8853b17be198c58a8961014e09845e481eb08de5f5a045d7b1065a074c5a188e3174a03c404540a7916a206c05383fd0a762f7c3318b1512c2098495c81eb2fa615e433940a78a762f7c054886a81431a24025853b0ed21eea025c04b168614ec5ef80a117ba029cac088e9015347ccb1240a78a522e92050c52f0065012e05380a10a5e013c0258b84814f) (ReplayFast.packedGroup 6 0xbb47a98b9111de192414e8af700cf002459c405b9716010c5ca853b1732014c3868b8d00ae16fc35b80430a762e645c58b9500a62e342aa85510e1a02a402b85bf021e13c43448927124a01645bb852522c647640d3815b26cd016605483e90485015e27880a90a522942021cb8b0a6e2e340228b7700fa02a437982ed092e23bc4408043011213bc44284bd08ce2e42021c0a90b7e17bc2ec8b90807f00fc451804317622e8cc0a8b588087010c3378a632cae14a43d6864517420fbc02b804e8087004402c88e923e634040214059a2fe516c0278291171501462848b50809f2c0c03d8b1900221c641a38539161219bc3e78b0a809356a466885608053159401440478ce2011c00188e90d761dba023c1c7069e19c4991403f8e1a23bc47e94372d0900f603e87b726d600dc02085ef24fe48cc26b4027a56200f2010c5e900fa1edc044854d236d005e058800a801b0a3404040018022003400087530e8e1cf4023853b05e600fca21825f03e601240e8851b012d00062ab800d0ea61d1c39e804705e607cc00080af00910006013800d0ea614e406487470e7a14dc073804705e607cc3db853b0ea21cb4115805b094a146c010835d0566032c03380592a362fa44c3800100da005a000c98707fa1cb4a14835b152a25dc4bc8247000209643ec945d10ea05ac4e68051009d01b61fe8ab11d460274345816b034e21d44a587d880cf14ec1ae833d0a3614e402380b52cfe01b41b7807915623a8c32f8247266a267c5f48987002e027455c868b00ce166409787cf0119032e2c998290b165b42064c7530e7a003402382f303e60324115851b091d0326023853b06b23072013c7530e8e1cf400680470f6e0bc41798751004e09f49008efb00f207cc0648d17086a194c1c885a304565b7a064c9db04ea025c15980af0a3250f42c9805b00da08d2013c00d0ea61d1c39e80470f6e14ec01f944304be0bcc0f98027134e4ef201fc359045e0ca40104005800a00fa063c005044d03160028232818700144f740c1800a4d8a05fc005178102f600297c6817700144ad40b9800a255a058c0050f7901be002806e815f001419b40ab800a2ed2054c005172d029e0028b2e814300145ae409b800a2f7204cc005174d024e0028be0812300145b9408f800a2f4a046c00517b1020e0028b4480ff00145c34071800a2c5a036c0050cb901960028bca80c300142bd40578cea10ea016cfa10b363eca00cc005066900360028019066a006439e8747001a146c1d84013800a004a006c0190ea200340ec82f5150201843d580570a8a531c1a986830a8e1884032824f0496348c0d788db005a0eac54a406586fe4ff2030c00500320034540875100c21efc01f8c2d0a6e14e40129121067a0c2c1d99335152a227c47d87cd00ca2e8c59d9537174d0196002945b16ba2f6452a8b44801b00140328b23165e1bcc03d8b3100da1a243db800c80db00145988b2f0f7e00fc59585370a7200942c88637164a0cf4545406585c2004429d87b7185a00141a4867115e20d8447d825d2f8e1f34a2d8ba2804b016462a811d064e0fe41fd8295004901261f881ad13b5006603d80050e7a1d1c02480eb00c200fc00c8169149101260028061007e1d1c39e816907e1006600280610032012401f80652aae1e74a7089aa80cb144c024c7470032012445f873d01d606d4030807f0ea20bd404795f7004a05b42738389015e276a00cc06105ea020c0368065011a006447b8071076502360dc82f504fa0c4c024925300fe27ac01380af04160d1c1648c2d075d0196036804924a6018417a873d0e8e03ac03f87510126076404695f727ea0244032802523fa37f454a83a72795024e94a80490e7a1d1c075807f2bee009425283b3063a024a036c005010601843a3803f0a265eec3ce829b05620c8ca708149189e01b2049d6a113b5023e030808d80320232041c083011b00841d94083800a09fc1708b5d166636045a74019800a0a54149807f004a0fe418c801880ff00141fd94830246006600c879d007d01c637184a7094a4b940a3802480cf069ca5540618f6e004202fc2ed11de228c440852519fa31642ee98150b7e0de44e88b5480bb00142174051930e110c55c404f826604ac7f7404d84420d748db83492f2d010e29c8b4c80770014049403981320d8c5704029892e1bdc01440338e2a01c200ac0050d12088400a878b007e010c019803903c609d4143834904c218ec331804d19f6142438c88ff0b9e22d401d929c809b088400a868900de00e41a486630e460134027867f118623fc2828a712541013e01c83490aca098431d86630eca335cbb185090e3233ac2e58c9111fe23f42e788e71a160b34115881b092a136c083404d84420054344806f0692098431d804d19ae5d8c38c85cb1922173c170800902a9013696882310751010e34482210f16078c13a834904c20d7489f403b8ba607043318765104e0a2cae2808d01761f943f5885910f260bc1fe83e508020ffc1cf915d188e456201cc3490c7600e41128c2280730d243b2803911fe577a01cc1c1104e079422095c48067001401c86630d12002c037872d007600cc63e929d16aa0f1c130863b2ec614242e588ff05ce206c457805d03de07ac0e18159100e200444d8a070faa2764028849a8067198c019403b800a)))) (q (q (ReplayFast.packedGroup 6 0x165c0508021005215d403880410cc61c641a392a111fe22d494e82610c76173c05d80b90b960b9c42b4021805201c400c80a100820d1c03e802101060024146802b12021f4402a80a9006e024c0b08057011202f402d82e1007a5c040118a530b660f2c20d9269010900f602a809d011e0044065803c80b70da412a8011011a018202bc04101421c64053952700ba239a02ac09b0032001c6b240398572010a015c041068e1c6428294d50cde029c02183f5017900860388041068e1c6417188f9014e00ac0b9938110760082015c1d905c601f402083470072026c02a885311fa0da49698255011e016c01580c880ab0a0403e80410e321d9445190c523d61b442df8099013e015cad940398112076403e8041013a023c334968104aa016c01580cc80530064050883701060b8c010883129a60262010c041068e214c47e83690a0a57a49698255002219bc047804300ce032200cc07b014201041a3871901220d640628021254223fc47d88af108a0154027806d04aa02c40e780390052019432a801913ba26ec0b385bf011e086446f817300ed00a601080a10122010438c8347254223f405f80a10a6e00a201cc07b00da095406283590016000401c406d8142008404880c500f6010438c8347254224043e888fb108a015402788fd0cc60a14b9583692d02173c17080830b7e00244ee80c700ca00a605580290131008605080c500f60d64020834700da0084008406d814201ec02080910e320a145fc80a706b2023c3348ceb1096013c0df80870182025c036923303be086202ec09d00b9016e4c4805a800f001c02d402f805e016a010c02100b500f601e805a800b1a24002402b8056016a063c689018d03360b7805a808b011402d40b38d1202ca065c79300b500de01b805a80d701ac02d40c9a366016a060cc9500b502f618b805a816b1a24bce40b18d1202f2057c6892e4902a69b5805a813f4dc402d409d9f46016a04bd33700b5024e2f7805a80df1a24037408d8f6e016a044c67b00b5021e327805a8103193402d407d8c92016a03cc68904e901ce34485fa80db09a402d406788ee016a030c6b100b5005e00c8016806718d4019400d86520032027c04f00e1017e067808680b72e8c008853b011a2f6ca2d88e923e634045ac403f807e026a026cb0516e2273c048404180f6024a017c0450a6e14ec29c8043005e2dec5bc8a61171100be3db8539008614ec03e8537293623a48f9805b176e2ea40178bcd00e601040268b30805f1edc4428a6d09de00ba02dc53700b500fe29b8bdf174a516c47491f30a7206ea003c72d000e14ec01f80c1175100fe29b803f0156026453580a0807f14e4021866f0a6e1c3439680070d12017c01f860b0c8a190c31e8597009e01841888b79080e0cf43e740618e1a018447d87cd28b624043e888ff10e600fc5cd8b9f164620dc1a48b3b0892527a030d2b11a322c9202fc0430dd214ec3b688e923e630b4029805b8cde4ac412840278a72010a003c53700ce009c02d85390086001c02f8539008614dc013806700b60bb447491f300c214ec6e98bb680c30bb447788a31102149432486e90ec61c44278849719a631140048061053a14ec5a34061829a3d4a02fc06d0a6e016c033802700c22eb402f8b9e80db009c29c804307c614dc033864300b601b429282ed18b217641c088f10b7e170c4378baf0cfa105433a84630d5e193c0528b0c80db14e40218537004e019c02d800797361ba41fe80c319a6001a033c02700b614e429b80ab00f6024c02192b111fa23ec44588a300ce192403285650dd6028404c870d0eca01e2033c067015601ec0498043256223fc43983e300da019403d80930eca159495888fb0dd623f4451888b0e1a028404c8079892e134489882cf119d01b633a807b012619bcad68a870bca118c22283972dae4634368880d243a042409e4067815601ec0498043256223f4445806c804f016c013807b012601fc326847f07de14dc68b87010a7202ac1bc8043256223f4445806700ca56b4036c0991106023a033c07b01264ac447f88af26d21bac15f808f0cea576c60583df0b7e221c038402780b61ba401380670c9a14ec23f852d07de14dc68b85390146010c005806d040e503c02780f530ae2cc2036cbb70e2211fc60586b70cea16fc5ea88ed115e2384100873080cf009c29d8b88804f14e4033804300da23a48f9802680db019c06194cc80cf010c337870d0f1a23ec3e6806728b641345cf4067808619bc386847f0c9a345c29b878d11f61f3437495ad001650ec0338b0b17362e8410391a7120d019e29494cc80b71a2404d8953129e016c5c2853b08fe14dc29c8bdf1766010c0dd88ff11fa23ec457888b0f9a41345e495ad17a22e944838a99155606741e4950280b7026c29d8bdf013e526a02cc8ed0085015e2b3808e80a34ac4028404380222e2c5a680a900862e4c3798c7311d247cc284805a80872e2c0218b950152015c23f8b7700a62e343888c5900b219245c8405780ae016e29d8b9880af016c5c580a900862e5437480530e1a2e3402b869b0d4601645bb82ab07de06fc806825501460f7c02786452fee50ea02cc4f10152149462c82ed172223bc4518af723f6019a02bc043172a2e2c38680a900a62e3402b85bf09e2125c3b180f3029a01645bb852518b2) (q (ReplayFast.packedGroup 5 0x1cc00e8a0525f6064200ed7070061005603d80148033006c00280110a76007401f800700de1eb400583290032013a00ec0110a72010c29d8537000a00bc3d6958111e223a443791f300a200d45c4800b08260ca4027401984c2018c00780731bd50056002803f0096001a001c0110a76007400c8015009e0c04002825f16be014c5a8871730f2021c0098005008e000c58d866f039e00e200ec33f000a0064903807b175232840298bb68033001437986f51676001400a804f003a006436086bb0602097cb959513115a163c00286f30dd21bc45cf8ba500a62c8c32a89dd13762e6c0e782b90b7e01645d0401d800a1bcc37486f50de200540278b4f173e2cec5d2806b13762e841448b230d060b244b14019800a1bcc5d44015802214ec002801907da00d400a4019800a00bc01f92eb0a72010c0af8b5e802b078c180803a800b004400280650132028400c801500a602ac00e807f0702001c04d80c3029a023402491ca803b020401588fd1146605404d80450021005604c80a100821c641a392a1002a231c04140158082028438c8347254223fc45a9369000a019431a801901320074010808f002a16fc63e801e804318d4add85c1003f013c2bf8dc7029e046c03f4015802a006414680090082028400280650116026c3918681003e5eacbdf807124d6172c17082c70eba05e4b3a4015800a006403d804106ba029ca21801500e1007e391800901d60a340868681152a5eac1ba8189042d007600c828d001201ec02080a10e320d1c95088ff116a0014032808b013618d433182550066173c04785bf0e460074a21807903b2333c034401d86ba08fc10640058142010401480710042001430a809a800b008401480710082028438c8347254223fc45a82610c76173c2df8023000a48ccc14807f28f6044c02140058142010438c834700424a8447f8827005201c4011808f153e029c33188b5253a118c130863b0b9e16fc439881b2ec6020c00c802d008651ec03f80111546194cc14814f02c200140578d16800b010403d81d908c60984331800f000a0074126953b014607aa00ec043016e546c00e8439003e0f84a5080aa805b00dc05080410e320d1c01092a111fe209c01480710046023c54f80a70cc622d494e846304c218ec2e78019007a1a140fc807104c201fca6b80a5005900f6014802100e20284020976301060d1c38c8663254223fc45a929d08c6209c011808f153e029c00c81d9006e00f41c382b8807b01cc14682372a4a02ca01bc0a100821c641a38021254223fc01480710046098431d85cf116a16fcbb180830012044c021927f28f6591403f40238e5a) (ReplayFast.packedGroup 3 0x18f416e400b800a00260178010800300441468005002a00bc31b800b006a198c000804f2f7e20dc194944f02420cf4006870b2e921f3c3788b9e8003005400d8005005e00640058001006a00240f18261003a004c2c6800f00ea01ccb6e82d8803b00042aa801c80270a3400a801b000a00bc00c800b0002004c163826103c60fbc0918121061e0c5400f80af1381007e387807900e6017c056953b0169004e0028015005e09840f1801b0032002c000803500120b6c0078075003a01cc18796dd02a62b8c1a38012803b18dc0129217067a55bc2df86a10d76173a007c2092a4a5c9a005c01b00160ca40278261001e))) (q (ReplayFast.packedGroup 2 0x54dc477883116be534c5d4400b800a0004029800b012a31ca005c0050dea1bcc59d400180060004005807b16e9002e3c5800b0002000c0028b4904be38c43798b64801b000c00284f10dd251f45a4400b8022000c000800b16e22d241748027000a000c000800b16e21ba403d8b750cde17b402696570b7e) (q (ReplayFast.packedGroup 1 0x6000800b000e358a000c01100065204001800916ce14dc00080050f16005a004c003000a2dc40068b64800b0014004800b800a000403d800b168e) (ReplayFast.packedGroup 0 0x1000a000c3c5803f0021000e002807b17bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40249 : (runProg 6 (evenMask 217) (s40249,get4 s40249 0) p40249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s40249 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z6967,(R u1 Z4 1)⟩,⟨Z1113,(R Z4362 u91 91),Z1113,Z1113⟩,⟨Z1926,(R Z5131 u48 48),Z1926,Z1926⟩,⟨Z2717,Z5867,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z174 68),Z3710,Z7148,(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R Z4587 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,(R Z5325 u91 91),Z2071,Z2071⟩,⟨(R u117 Z2845 117),(R Z6254 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z3886,Z7504,(R (R Z515 u12 12) u15 15)⟩,⟨Z1447,(R (R Z4905 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2285,(R Z5507 u91 91),Z2285,Z2285⟩,⟨(R u121 Z2976 121),(R Z6537 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z940,(R Z4163 u48 48),Z7708,Z940⟩,⟨Z1729,(R (R Z4997 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2583,Z5743,Z2583,Z2583⟩,⟨(R Z3205 u125 125),Z6766,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3536,Z7049,(R u65 Z24 65)⟩,⟨Z1129,(R Z4474 u106 106),Z1129,Z1129⟩,⟨Z1959,Z5163,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z6006,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3776,Z7220,Z225⟩,⟨Z1302,(R Z4651 u48 48),Z1302,Z1302⟩,⟨(R u121 Z2123 121),(R Z5383 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,Z6374,Z2898,Z2898⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4068 u15 15) u79 79),Z7597,(R u109 Z644 109)⟩,⟨(R Z1496 u125 125),(R (R Z4926 u15 15) u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5571 u48 48),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u121 Z3026 121),Z6578,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4210,(R Z7750 u30 30),(R u4 Z984 4)⟩,⟨Z1789,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1789,Z1789⟩,⟨Z2637,(R Z5776 u106 106),Z2637,Z2637⟩,⟨(R u111 Z3257 111),Z6806,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3585,Z7086,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,Z4510,Z1165,Z1165⟩,⟨Z1981,Z5207,Z1981,Z1981⟩,⟨(R u53 Z2760 53),Z6102,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,Z3809,Z7328,Z330⟩,⟨Z1335,Z4676,Z1335,Z1335⟩,⟨Z2159,Z5416,Z2159,Z2159⟩,⟨(R u57 Z2918 57),Z6434,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4100 u15 15) u79 79),(R Z7644 u30 30),(R u1 Z825 1)⟩,⟨(R u32 Z1555 32),(R (R Z4948 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2435 111),(R Z5669 u106 106),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3087,(R Z6650 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u53 Z1027 53),Z4266,Z7806,(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R (R (R Z5040 u15 15) u48 48) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z5803,Z2667,Z2667⟩,⟨(R Z3315 u96 96),Z6835,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z3641,(R Z7118 u30 30),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u32 Z1197 32),(R (R Z4562 u48 48) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2026,Z5283,Z2026,Z2026⟩,⟨(R u53 Z2807 53),Z6182,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,Z7373,(R u65 Z422 65)⟩,⟨Z1394,Z4698,Z1394,Z1394⟩,⟨(R u111 Z2226 111),(R (R Z5474 u48 48) u91 91),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2943 121),Z6497,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z899,(R (R Z4118 u15 15) u79 79),(R Z7677 u64 64),Z899⟩,⟨(R u32 Z1611 32),(R (R Z4967 u15 15) u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2506 u80 80),Z5699,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3104,Z6735,Z3104,Z3104⟩⟩,⟨⟨Z1070,Z4306,(R Z7839 u64 64),Z1070⟩,⟨Z1871,(R (R Z5056 u15 15) u79 79),Z1871,Z1871⟩,⟨Z2691,(R Z5843 u48 48),Z2691,Z2691⟩,⟨Z3382,Z6870,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z6981 u64 64),(R u1 Z9 1)⟩,⟨Z1117,Z4374,Z1117,Z1117⟩,⟨Z1937,(R Z5141 u48 48),Z1937,Z1937⟩,⟨(R u53 Z2723 53),Z5954,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3718,(R Z7157 u64 64),(R u1 Z181 1)⟩,⟨(R u57 Z1253 57),Z4598,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2077,(R Z5356 u48 48),Z2077,Z2077⟩,⟨Z2859,Z6270,Z2859,Z2859⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z3947 u48 48),(R Z7511 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1471 u30 30),(R (R Z4910 u15 15) u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2291 u106 106),(R Z5535 u48 48),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z2998 u106 106),(R Z6545 u30 30),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z956,Z4173,Z7719,Z956⟩,⟨Z1744,(R (R Z5001 u15 15) u79 79),Z1744,Z1744⟩,⟨Z2602,Z5751,Z2602,Z2602⟩,⟨(R Z3209 u125 125),Z6770,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,Z7057,(R u65 Z28 65)⟩,⟨Z1135,Z4489,Z1135,Z1135⟩,⟨Z1965,(R Z5176 u48 48),Z1965,Z1965⟩,⟨(R u117 Z2745 117),(R Z6026 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3784,(R Z7247 u64 64),Z264⟩,⟨Z1315,(R Z4655 u48 48),Z1315,Z1315⟩,⟨Z2137,(R Z5397 u48 48),Z2137,Z2137⟩,⟨Z2903,Z6394,Z2903,Z2903⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z4080 u15 15) u79 79),(R Z7622 u64 64),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1531,(R (R Z4932 u15 15) u79 79),Z1531,Z1531⟩,⟨(R u14 Z2367 14),Z5583,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u121 Z3039 121),(R Z6597 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4226 u48 48),(R Z7764 u30 30),(R u4 Z990 4)⟩,⟨Z1808,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1808,Z1808⟩,⟨Z2646,(R Z5780 u106 106),Z2646,Z2646⟩,⟨Z3293,(R Z6817 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z7094 u64 64),Z88⟩,⟨Z1176,(R Z4514 u106 106),Z1176,Z1176⟩,⟨(R Z2003 u47 47),(R Z5228 u48 48),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2780 117),Z6122,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3829,(R Z7342 u64 64),(R u68 Z367 68)⟩,⟨Z1339,Z4680,Z1339,Z1339⟩,⟨Z2189,(R Z5427 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2926 57),(R Z6453 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4106 u15 15) u79 79),(R Z7650 u30 30),(R u65 Z849 65)⟩,⟨(R u32 Z1562 32),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2444 111),Z5678,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3092,(R Z6670 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u53 Z1041 53),Z4278,Z7813,(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),(R (R Z5044 u15 15) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,Z5807,Z2671,Z2671⟩,⟨Z3321,(R Z6841 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,Z7123,(R u68 Z162 68)⟩,⟨Z1212,(R Z4568 u106 106),Z1212,Z1212⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z5295 u48 48),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u53 Z2817 53),Z6198,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,Z7388,(R u65 Z430 65)⟩,⟨(R u32 Z1401 32),Z4708,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u111 Z2234 111),(R Z5480 u91 91),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z2947 57),Z6510,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z911,Z4126,(R Z7687 u64 64),Z911⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z4972 u15 15) u48 48) u79 79),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5704,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3158,Z6739,Z3158,Z3158⟩⟩,⟨⟨Z1088,(R Z4326 u91 91),(R Z7851 u64 64),Z1088⟩,⟨(R u53 Z1887 53),Z5072,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2697,(R Z5850 u48 48),Z2697,Z2697⟩,⟨Z3388,Z6879,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7005,(R u1 Z15 1)⟩,⟨Z1121,Z4402,Z1121,Z1121⟩,⟨Z1947,(R Z5152 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2728 53),Z5978,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3726,Z7165,(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z4608,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2081,Z5371,Z2081,Z2081⟩,⟨Z2882,(R Z6290 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4052 u15 15) u79 79),(R Z7521 u64 64),(R u68 Z581 68)⟩,⟨Z1478,(R (R Z4915 u15 15) u79 79),Z1478,Z1478⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z5552 u48 48),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u57 Z3002 57),(R Z6553 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z968 u91 91),Z4182,Z7728,(R Z968 u91 91)⟩,⟨(R Z1762 u106 106),(R (R Z5006 u15 15) u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,(R Z5756 u106 106),Z2609,Z2609⟩,⟨(R (R Z3234 u47 47) u64 64),Z6775,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7062,(R u65 Z32 65)⟩,⟨Z1153,Z4496,Z1153,Z1153⟩,⟨Z1970,Z5188,Z1970,Z1970⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6062 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z277,Z3794,Z7274,Z277⟩,⟨Z1320,(R Z4665 u48 48),Z1320,Z1320⟩,⟨Z2143,(R Z5401 u48 48),Z2143,Z2143⟩,⟨Z2907,(R Z6409 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4088 u15 15) u79 79),Z7634,(R u16 (R u14 Z663 14) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4936 u15 15) u79 79),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u109 Z2382 109),Z5654,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3073 u64 64),Z6610,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z1006 68),Z4238,(R Z7786 u64 64),(R u68 Z1006 68)⟩,⟨Z1816,(R (R Z5025 u15 15) u79 79),Z1816,Z1816⟩,⟨Z2658,(R Z5786 u106 106),Z2658,Z2658⟩,⟨Z3301,Z6821,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3615,Z7107,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1180,Z4538,Z1180,Z1180⟩,⟨Z2010,Z5257,Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6134,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3837,(R Z7353 u30 30),(R Z384 u80 80)⟩,⟨Z1346,Z4685,Z1346,Z1346⟩,⟨(R Z2212 u47 47),(R Z5453 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2930 121),Z6474,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z879,(R (R Z4110 u15 15) u79 79),Z7656,Z879⟩,⟨Z1571,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1571,Z1571⟩,⟨(R u111 Z2483 111),(R Z5689 u48 48),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3096,Z6694,Z3096,Z3096⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4288 u48 48),Z7823,(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2677,Z5812,Z2677,Z2677⟩,⟨Z3339,(R (R Z6847 u30 30) u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,(R Z7128 u30 30),(R u68 Z166 68)⟩,⟨Z1224,(R Z4574 u106 106),Z1224,Z1224⟩,⟨Z2058,Z5306,Z2058,Z2058⟩,⟨(R u53 Z2821 53),Z6218,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3877,(R Z7397 u64 64),(R u14 Z459 14)⟩,⟨Z1435,Z4725,Z1435,Z1435⟩,⟨Z2245,(R (R Z5491 u48 48) u91 91),Z2245,Z2245⟩,⟨(R u57 Z2951 57),Z6517,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z916,Z4142,(R Z7692 u30 30),Z916⟩,⟨(R u65 Z1694 65),(R (R Z4976 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5713 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6743,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z1101 u30 30),(R (R Z4342 u48 48) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1907 117),Z5085,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,Z5856,Z2706,Z2706⟩,⟨Z3425,Z6889,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R Z7026 u64 64),(R u65 Z20 65)⟩,⟨Z1125,Z4417,Z1125,Z1125⟩,⟨Z1951,(R Z5156 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2735 53),(R Z5989 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3732,Z7175,(R u65 Z213 65)⟩,⟨Z1288,Z4619,Z1288,Z1288⟩,⟨(R u57 Z2091 57),(R Z5377 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2893,(R Z6361 u30 30),Z2893,Z2893⟩⟩,⟨⟨Z599,(R (R Z4060 u15 15) u79 79),(R Z7568 u30 30),Z599⟩,⟨Z1485,(R (R Z4920 u15 15) u79 79),Z1485,Z1485⟩,⟨(R u111 (R u109 Z2332 109) 111),(R Z5566 u48 48),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R u57 Z3012 57),(R (R Z6565 u30 30) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4190,(R Z7736 u30 30),(R u4 Z976 4)⟩,⟨Z1770,(R (R Z5011 u15 15) u79 79),Z1770,Z1770⟩,⟨Z2621,(R (R Z5770 u48 48) u106 106),Z2621,Z2621⟩,⟨Z3244,Z6795,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R Z7067 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,Z4504,Z1160,Z1160⟩,⟨Z1974,(R Z5193 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z6082,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z302 u8 8) u15 15),Z3801,Z7316,(R (R Z302 u8 8) u15 15)⟩,⟨Z1329,(R Z4670 u48 48),Z1329,Z1329⟩,⟨Z2151,Z5407,Z2151,Z2151⟩,⟨Z2911,Z6422,Z2911,Z2911⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z4096 u15 15) u48 48) u79 79),Z7639,(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1551 u78 78),(R (R Z4941 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5662,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3083,Z6630,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z1013 68),Z4250,(R Z7796 u64 64),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5036 u15 15) u48 48) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,(R Z5798 u48 48),Z2662,Z2662⟩,⟨Z3311,Z6827,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,Z7113,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,Z4552,Z1186,Z1186⟩,⟨(R u111 Z2018 111),Z5266,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2788 117),Z6150,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3858,Z7362,(R u1 Z405 1)⟩,⟨Z1363,Z4691,Z1363,Z1363⟩,⟨(R u111 Z2221 111),(R Z5463 u91 91),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2936 121),(R Z6489 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z888,(R (R Z4114 u15 15) u79 79),Z7663,Z888⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z4962 u15 15) u79 79) u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2491,Z5694,Z2491,Z2491⟩,⟨Z3100,Z6724,Z3100,Z3100⟩⟩,⟨⟨(R u117 Z1064 117),Z4298,Z7833,(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R (R Z5052 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,(R Z5838 u48 48),Z2681,Z2681⟩,⟨Z3353,Z6859,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,Z7141,(R u68 Z170 68)⟩,⟨(R Z1232 u96 96),(R Z4580 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2066,Z5312,Z2066,Z2066⟩,⟨(R u117 Z2835 117),Z6242,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3881,(R Z7500 u64 64),(R Z490 u106 106)⟩,⟨(R (R Z1443 u91 91) u96 96),Z4730,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5499 u91 91),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u57 Z2955 57),(R Z6530 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z926,(R Z4151 u106 106),Z7703,Z926⟩,⟨Z1712,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1712,Z1712⟩,⟨Z2576,Z5724,Z2576,Z2576⟩,⟨Z3196,Z6751,Z3196,Z3196⟩⟩,⟨⟨Z1105,(R Z4350 u91 91),Z1105,Z1105⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5101 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2713,Z5862,Z2713,Z2713⟩,⟨Z3441,(R Z6916 u64 64),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z6970 u64 64),(R u1 Z5 1)⟩,⟨Z1114,(R Z4363 u91 91),Z1114,Z1114⟩,⟨Z1931,Z5135,Z1931,Z1931⟩,⟨Z2718,Z5868,Z2718,Z2718⟩⟩,⟨⟨Z175,Z3712,Z7150,Z175⟩,⟨(R u57 Z1242 57),(R Z4588 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R Z5326 u91 91),Z2072,Z2072⟩,⟨(R u117 Z2847 117),Z6258,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z517 u12 12),Z3911,Z7507,(R Z517 u12 12)⟩,⟨Z1464,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1464,Z1464⟩,⟨Z2287,(R Z5508 u91 91),Z2287,Z2287⟩,⟨(R u121 Z2977 121),(R Z6538 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z941,Z4165,Z7710,Z941⟩,⟨Z1735,(R (R Z4998 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2585,Z5746,Z2585,Z2585⟩,⟨(R Z3206 u125 125),Z6767,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3538,(R Z7052 u64 64),(R u65 Z25 65)⟩,⟨Z1130,Z4477,Z1130,Z1130⟩,⟨Z1961,Z5164,Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z6010,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3778,(R Z7226 u64 64),Z228⟩,⟨(R Z1310 u30 30),(R Z4652 u48 48),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 Z2125 121),Z5384,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2900,Z6378,Z2900,Z2900⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4076 u15 15) u79 79),Z7601,(R u109 Z645 109)⟩,⟨(R Z1497 u125 125),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,Z5576,Z2348,Z2348⟩,⟨(R u121 Z3027 121),Z6585,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4213 u106 106),(R Z7755 u30 30),(R u4 Z986 4)⟩,⟨Z1790,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1790,Z1790⟩,⟨Z2639,(R Z5777 u106 106),Z2639,Z2639⟩,⟨(R Z3259 u125 125),Z6807,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,Z7087,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1169,Z4511,Z1169,Z1169⟩,⟨Z1984,(R Z5208 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6106,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3823,(R Z7331 u64 64),(R Z332 u79 79)⟩,⟨Z1336,Z4677,Z1336,Z1336⟩,⟨Z2160,Z5417,Z2160,Z2160⟩,⟨(R u57 Z2920 57),Z6442,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4101 u15 15) u79 79),(R Z7646 u30 30),(R u65 Z840 65)⟩,⟨(R u32 Z1557 32),(R (R Z4949 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5670 u106 106),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3088,Z6654,Z3088,Z3088⟩⟩,⟨⟨(R u53 Z1030 53),Z4270,(R Z7807 u64 64),(R u53 Z1030 53)⟩,⟨(R u4 Z1834 4),(R (R (R Z5041 u15 15) u48 48) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z5804,Z2668,Z2668⟩,⟨(R Z3316 u96 96),Z6837,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3642,Z7119,(R u68 Z159 68)⟩,⟨(R u32 Z1200 32),(R Z4565 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2030,Z5284,Z2030,Z2030⟩,⟨(R u53 Z2808 53),Z6190,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3864,Z7379,(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),Z4700,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2230,(R Z5476 u91 91),Z2230,Z2230⟩,⟨(R u121 Z2944 121),Z6498,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z901,(R (R Z4120 u15 15) u79 79),Z7678,Z901⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z4968 u15 15) u79 79),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2507,Z5700,Z2507,Z2507⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6736,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z1076,Z4310,(R Z7842 u64 64),Z1076⟩,⟨(R u53 Z1874 53),(R Z5063 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2692,(R Z5845 u48 48),Z2692,Z2692⟩,⟨Z3384,(R Z6873 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z6991 u64 64),(R u1 Z12 1)⟩,⟨Z1118,(R Z4382 u106 106),Z1118,Z1118⟩,⟨Z1939,(R Z5148 u106 106),Z1939,Z1939⟩,⟨(R u53 Z2724 53),Z5958,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3719,Z7159,(R u1 Z186 1)⟩,⟨(R u57 Z1254 57),Z4599,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2078,Z5359,Z2078,Z2078⟩,⟨Z2878,Z6274,Z2878,Z2878⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3967,(R Z7512 u30 30),(R (R Z545 u79 79) u91 91)⟩,⟨Z1474,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1474,Z1474⟩,⟨(R Z2292 u106 106),Z5540,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z2999,(R Z6546 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z964 u91 91),Z4174,(R Z7722 u64 64),(R Z964 u91 91)⟩,⟨Z1750,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1750,Z1750⟩,⟨Z2606,Z5752,Z2606,Z2606⟩,⟨Z3211,Z6772,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7058 u30 30),(R u65 Z29 65)⟩,⟨Z1137,Z4490,Z1137,Z1137⟩,⟨Z1966,(R Z5177 u48 48),Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z6030,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z3786,(R Z7248 u30 30),Z270⟩,⟨Z1316,(R Z4657 u48 48),Z1316,Z1316⟩,⟨Z2138,(R Z5398 u48 48),Z2138,Z2138⟩,⟨Z2904,(R Z6398 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R (R Z4081 u15 15) u79 79) u106 106),(R Z7629 u64 64),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1533,(R (R Z4933 u15 15) u79 79),Z1533,Z1533⟩,⟨(R u14 Z2368 14),Z5585,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3050 u91 91),(R Z6598 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4228 u48 48),(R (R Z7765 u30 30) u64 64),(R u68 Z999 68)⟩,⟨Z1813,(R (R (R Z5022 u15 15) u48 48) u79 79),Z1813,Z1813⟩,⟨Z2647,(R Z5782 u106 106),Z2647,Z2647⟩,⟨Z3295,Z6818,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7095,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,(R Z4526 u48 48),Z1177,Z1177⟩,⟨Z2004,Z5234,Z2004,Z2004⟩,⟨(R u117 Z2781 117),Z6126,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3830,Z7344,(R u68 Z372 68)⟩,⟨Z1340,Z4682,Z1340,Z1340⟩,⟨Z2193,(R Z5429 u91 91),Z2193,Z2193⟩,⟨(R u57 Z2927 57),(R Z6454 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4107 u15 15) u79 79),(R (R Z7651 u30 30) u64 64),(R u65 Z851 65)⟩,⟨Z1564,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1564,Z1564⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5679,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3093,Z6674,Z3093,Z3093⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4285 u48 48),(R Z7814 u64 64),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),(R (R Z5045 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,Z5808,Z2672,Z2672⟩,⟨Z3323,(R Z6842 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,Z7124,(R u68 Z163 68)⟩,⟨Z1215,(R Z4570 u106 106),Z1215,Z1215⟩,⟨(R Z2053 u8 8),(R Z5296 u48 48),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u53 Z2818 53),Z6202,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R Z7391 u64 64),(R u65 Z431 65)⟩,⟨(R u32 Z1407 32),Z4714,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2235,(R (R Z5488 u48 48) u91 91),Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z6513,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z913,(R Z4130 u91 91),(R Z7688 u30 30),Z913⟩,⟨(R u1 Z1663 1),(R (R Z4973 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5705,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3179 u64 64),Z6740,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z4329 u91 91) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1900 117),(R Z5073 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,(R Z5851 u48 48),Z2698,Z2698⟩,⟨Z3390,(R Z6880 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R Z7008 u64 64),(R u1 Z16 1)⟩,⟨Z1122,Z4406,Z1122,Z1122⟩,⟨Z1948,(R Z5153 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z5982,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3727,Z7168,(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z4609,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2082,(R Z5373 u106 106),Z2082,Z2082⟩,⟨(R Z2883 u64 64),Z6350,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4054 u15 15) u79 79),(R (R Z7530 u30 30) u64 64),(R u68 Z586 68)⟩,⟨Z1479,(R (R Z4917 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5555,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u57 Z3003 57),(R Z6554 u30 30),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z969 u91 91),Z4185,(R Z7729 u64 64),(R Z969 u91 91)⟩,⟨(R Z1763 u106 106),(R (R Z5008 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,(R Z5757 u106 106),Z2610,Z2610⟩,⟨(R (R Z3235 u47 47) u64 64),Z6777,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,Z7063,(R u65 Z33 65)⟩,⟨Z1156,Z4497,Z1156,Z1156⟩,⟨Z1971,Z5189,Z1971,Z1971⟩,⟨Z2753,Z6066,Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),Z3795,(R Z7277 u64 64),(R Z279 u78 78)⟩,⟨Z1325,(R Z4667 u48 48),Z1325,Z1325⟩,⟨Z2145,(R Z5402 u48 48),Z2145,Z2145⟩,⟨Z2908,(R Z6410 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R (R Z4093 u15 15) u48 48) u79 79),Z7635,(R u16 (R u14 Z665 14) 16)⟩,⟨(R Z1548 u96 96),(R (R (R Z4937 u15 15) u79 79) u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2388,(R Z5656 u48 48),Z2388,Z2388⟩,⟨(R Z3074 u64 64),Z6614,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z1008 68),Z4240,Z7787,(R u68 Z1008 68)⟩,⟨Z1817,(R (R Z5026 u15 15) u79 79),Z1817,Z1817⟩,⟨Z2659,(R Z5787 u106 106),Z2659,Z2659⟩,⟨Z3302,Z6822,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3616,(R Z7108 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1181,Z4540,Z1181,Z1181⟩,⟨(R u111 Z2011 111),(R Z5261 u48 48),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2785 117),Z6138,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z387,Z3839,(R Z7355 u30 30),Z387⟩,⟨Z1347,Z4686,Z1347,Z1347⟩,⟨(R u111 Z2216 111),(R (R Z5457 u48 48) u91 91),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2932 121),Z6477,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z882,(R (R Z4111 u15 15) u79 79),Z7658,Z882⟩,⟨Z1594,(R (R (R (R Z4959 u15 15) u48 48) u79 79) u91 91),Z1594,Z1594⟩,⟨(R u111 Z2485 111),(R Z5691 u48 48),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3097,(R Z6697 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u117 Z1058 117),Z4290,Z7825,(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R Z5049 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z5813,Z2678,Z2678⟩,⟨Z3341,Z6848,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3684,(R Z7133 u30 30),(R u68 Z167 68)⟩,⟨(R Z1229 u96 96),(R Z4575 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,Z5308,Z2059,Z2059⟩,⟨(R u53 Z2822 53),Z6226,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z469,Z3878,Z7492,Z469⟩,⟨Z1436,Z4726,Z1436,Z1436⟩,⟨Z2256,(R (R Z5492 u48 48) u91 91),Z2256,Z2256⟩,⟨(R u57 Z2952 57),Z6518,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z917,Z4146,(R Z7693 u30 30),Z917⟩,⟨(R u65 Z1698 65),(R (R Z4977 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5721,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3183 u30 30),Z6744,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z1102 u30 30),(R (R Z4344 u48 48) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1909 117),Z5087,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2707,Z5859,Z2707,Z2707⟩,⟨Z3427,(R Z6900 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7030 u64 64),(R u65 Z21 65)⟩,⟨Z1126,Z4418,Z1126,Z1126⟩,⟨Z1952,(R Z5158 u48 48),Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z5990 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7179,(R u65 Z214 65)⟩,⟨Z1290,Z4620,Z1290,Z1290⟩,⟨(R u57 Z2093 57),(R Z5378 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2894,(R Z6362 u30 30),Z2894,Z2894⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z4062 u15 15) u79 79) u91 91),Z7574,(R u14 Z605 14)⟩,⟨Z1487,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z5567 u48 48),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R u57 Z3013 57),(R (R Z6566 u30 30) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4194 u91 91),(R Z7737 u30 30),(R u4 Z978 4)⟩,⟨Z1782,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1782,Z1782⟩,⟨Z2623,(R (R Z5773 u48 48) u106 106),Z2623,Z2623⟩,⟨(R u111 Z3245 111),(R Z6796 u30 30),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,Z7083,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1161,Z4506,Z1161,Z1161⟩,⟨Z1975,(R Z5198 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2757 53),Z6086,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z303 u8 8) u15 15),Z3803,(R Z7319 u64 64),(R (R Z303 u8 8) u15 15)⟩,⟨Z1330,(R Z4671 u48 48),Z1330,Z1330⟩,⟨Z2154,Z5408,Z2154,Z2154⟩,⟨(R u57 Z2914 57),Z6425,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4097 u15 15) u79 79),Z7641,(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z4942 u15 15) u79 79) u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z5665 u48 48) u106 106),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3084,Z6634,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z1015 68),Z4252,Z7797,(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5037 u15 15) u48 48) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z5800 u48 48),Z2663,Z2663⟩,⟨(R Z3312 u96 96),(R Z6828 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3632,Z7114,(R u4 Z150 4)⟩,⟨(R u32 Z1187 32),(R Z4553 u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2020 111),Z5267,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2789 117),Z6154,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,Z7364,(R u65 Z415 65)⟩,⟨Z1364,Z4692,Z1364,Z1364⟩,⟨(R u111 Z2222 111),(R (R Z5469 u91 91) u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2937 121),(R Z6490 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z890,(R (R Z4115 u15 15) u79 79),(R Z7666 u64 64),Z890⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2492,Z5695,Z2492,Z2492⟩,⟨Z3101,(R Z6730 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u117 Z1065 117),Z4302,Z7835,(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R (R Z5053 u15 15) u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,(R Z5839 u48 48),Z2684,Z2684⟩,⟨Z3355,(R Z6862 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3697,Z7143,(R u68 Z171 68)⟩,⟨(R Z1233 u96 96),(R Z4582 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,(R Z5313 u91 91),Z2067,Z2067⟩,⟨(R u117 Z2836 117),Z6246,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3882,Z7501,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1444 u91 91),Z4731,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2274,(R Z5501 u91 91),Z2274,Z2274⟩,⟨(R u57 Z2956 57),(R Z6531 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z930,Z4154,(R Z7704 u64 64),Z930⟩,⟨Z1718,(R (R Z4993 u15 15) u79 79),Z1718,Z1718⟩,⟨Z2579,(R Z5732 u48 48),Z2579,Z2579⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨Z1107,(R Z4354 u91 91),Z1107,Z1107⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5105 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2714,Z5864,Z2714,Z2714⟩,⟨Z3456,(R Z6931 u64 64),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z6978,(R u1 Z6 1)⟩,⟨Z1115,(R Z4366 u91 91),Z1115,Z1115⟩,⟨Z1933,Z5136,Z1933,Z1933⟩,⟨(R u53 Z2721 53),Z5870,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3713,(R Z7151 u64 64),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z4593 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,(R Z5333 u48 48),Z2073,Z2073⟩,⟨(R u117 Z2848 117),Z6262,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z3914 u91 91),Z7508,(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1469 u30 30),(R (R Z4907 u15 15) u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2289 u106 106),(R Z5525 u48 48),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2979 121),(R Z6541 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z942,Z4166,(R Z7711 u64 64),Z942⟩,⟨Z1736,(R (R Z4999 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2598,Z5749,Z2598,Z2598⟩,⟨(R Z3207 u125 125),Z6768,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,Z7055,(R u65 Z26 65)⟩,⟨Z1132,Z4480,Z1132,Z1132⟩,⟨Z1962,(R Z5174 u48 48),Z1962,Z1962⟩,⟨(R u117 Z2742 117),Z6014,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z248 14),Z3780,(R Z7228 u30 30),(R u14 Z248 14)⟩,⟨(R Z1311 u30 30),(R Z4653 u48 48),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5386,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2901,Z6382,Z2901,Z2901⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4077 u15 15) u79 79),(R Z7604 u64 64),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1498 u125 125),(R (R Z4928 u15 15) u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2365,Z5579,Z2365,Z2365⟩,⟨(R u121 Z3028 121),Z6586,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4214 u106 106),(R Z7759 u30 30),(R u4 Z987 4)⟩,⟨Z1796,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1796,Z1796⟩,⟨Z2644,(R Z5778 u106 106),Z2644,Z2644⟩,⟨Z3291,Z6809,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,Z7091,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,Z4512,Z1172,Z1172⟩,⟨(R Z1998 u47 47),(R (R Z5215 u48 48) u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2762 53),Z6114,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3826,Z7332,(R u68 Z361 68)⟩,⟨Z1337,Z4678,Z1337,Z1337⟩,⟨Z2161,(R (R Z5421 u91 91) u106 106),Z2161,Z2161⟩,⟨(R u57 Z2921 57),(R Z6446 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4102 u15 15) u79 79),(R Z7647 u30 30),(R u65 Z843 65)⟩,⟨(R u32 Z1558 32),(R (R Z4950 u15 15) u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z5671 u106 106),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3090,Z6658,Z3090,Z3090⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4273 u106 106),Z7808,(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R Z5042 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,Z5805,Z2669,Z2669⟩,⟨Z3317,(R Z6838 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,Z7120,(R u68 Z160 68)⟩,⟨(R Z1205 u8 8),(R Z4566 u106 106),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2033,(R Z5292 u48 48),Z2033,Z2033⟩,⟨(R u53 Z2809 53),(R Z6193 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,Z7384,(R u65 Z427 65)⟩,⟨Z1398,Z4702,Z1398,Z1398⟩,⟨(R u111 Z2232 111),(R Z5478 u91 91),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6502,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z903,Z4122,(R Z7681 u64 64),Z903⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5701,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6737,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z1077,(R Z4314 u91 91),Z7844,Z1077⟩,⟨(R u53 Z1877 53),(R Z5066 u48 48),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2693,(R Z5846 u48 48),Z2693,Z2693⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z6997 u30 30),(R u1 Z13 1)⟩,⟨Z1119,Z4397,Z1119,Z1119⟩,⟨Z1942,(R (R Z5150 u48 48) u106 106),Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z5966,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3721,(R Z7162 u64 64),(R u1 Z188 1)⟩,⟨(R u121 Z1268 121),Z4600,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,Z5362,Z2079,Z2079⟩,⟨(R Z2880 u64 64),Z6278,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z3971,Z7514,(R u68 Z574 68)⟩,⟨Z1475,(R (R Z4912 u15 15) u79 79),Z1475,Z1475⟩,⟨(R Z2294 u106 106),(R Z5547 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),(R Z6549 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z966,Z4178,Z7723,Z966⟩,⟨(R Z1760 u106 106),(R (R Z5003 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,(R (R Z5754 u48 48) u106 106),Z2607,Z2607⟩,⟨(R (R Z3232 u47 47) u64 64),Z6773,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7059,(R u65 Z30 65)⟩,⟨Z1146,Z4492,Z1146,Z1146⟩,⟨Z1968,Z5182,Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6038,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z7253 u30 30),(R Z275 u78 78)⟩,⟨Z1317,(R Z4659 u48 48),Z1317,Z1317⟩,⟨Z2140,(R Z5399 u48 48),Z2140,Z2140⟩,⟨Z2905,Z6402,Z2905,Z2905⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7632 u64 64),(R u14 Z657 14)⟩,⟨Z1535,(R (R Z4934 u15 15) u79 79),Z1535,Z1535⟩,⟨(R u109 Z2376 109),Z5586,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3052,Z6602,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z1002 68),Z4230,(R Z7775 u64 64),(R u68 Z1002 68)⟩,⟨Z1814,(R (R Z5023 u15 15) u79 79),Z1814,Z1814⟩,⟨Z2648,(R Z5783 u106 106),Z2648,Z2648⟩,⟨Z3296,(R Z6819 u30 30),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z7096,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,Z4529,Z1178,Z1178⟩,⟨Z2007,Z5247,Z2007,Z2007⟩,⟨(R u117 Z2782 117),(R Z6129 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3833,Z7349,(R u68 Z373 68)⟩,⟨Z1343,Z4683,Z1343,Z1343⟩,⟨Z2198,(R Z5430 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z6458,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z859,(R (R Z4108 u15 15) u79 79),Z7652,Z859⟩,⟨Z1566,(R (R (R Z4955 u15 15) u79 79) u91 91),Z1566,Z1566⟩,⟨(R u111 Z2481 111),(R Z5687 u48 48),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3094,Z6682,Z3094,Z3094⟩⟩,⟨⟨Z1044,(R Z4286 u48 48),(R Z7817 u64 64),Z1044⟩,⟨(R u68 Z1851 68),(R (R Z5046 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2674,Z5809,Z2674,Z2674⟩,⟨Z3331,(R Z6843 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,Z7126,(R u68 Z164 68)⟩,⟨Z1218,(R Z4572 u106 106),Z1218,Z1218⟩,⟨(R (R Z2055 u8 8) u48 48),(R Z5297 u48 48),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨(R u53 Z2819 53),Z6206,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z436,Z3875,Z7393,Z436⟩,⟨(R u32 Z1412 32),Z4718,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2239,(R (R Z5489 u48 48) u91 91),Z2239,Z2239⟩,⟨(R u57 Z2949 57),Z6514,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z914,Z4134,(R Z7689 u30 30),Z914⟩,⟨(R u65 Z1689 65),(R (R Z4974 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5706,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6741,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z1098 u30 30),(R (R Z4330 u91 91) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1903 117),(R Z5078 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,(R Z5852 u48 48),Z2701,Z2701⟩,⟨Z3422,(R Z6883 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7015 u64 64),(R u1 Z17 1)⟩,⟨Z1123,Z4410,Z1123,Z1123⟩,⟨Z1949,(R Z5154 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2732 53),Z5985,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3729,(R Z7169 u64 64),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z4613,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R (R Z5375 u48 48) u106 106),Z2083,Z2083⟩,⟨Z2891,Z6354,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4056 u15 15) u79 79),(R Z7538 u64 64),(R u68 Z587 68)⟩,⟨Z1481,(R (R Z4918 u15 15) u79 79),Z1481,Z1481⟩,⟨(R u109 Z2328 109),Z5557,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 Z3010 57),(R Z6561 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z970,Z4186,(R Z7733 u30 30),Z970⟩,⟨(R Z1764 u106 106),(R (R Z5009 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,(R Z5758 u106 106),Z2611,Z2611⟩,⟨(R Z3237 u47 47),(R Z6778 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,Z7064,(R u65 Z34 65)⟩,⟨Z1157,Z4498,Z1157,Z1157⟩,⟨Z1972,Z5191,Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z6070,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3799,(R Z7282 u64 64),(R Z280 u78 78)⟩,⟨Z1326,(R Z4668 u48 48),Z1326,Z1326⟩,⟨Z2147,Z5404,Z2147,Z2147⟩,⟨Z2909,Z6414,Z2909,Z2909⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R (R Z4094 u15 15) u48 48) u79 79),Z7637,(R u16 (R u14 Z667 14) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z4938 u15 15) u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5659,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3075 u64 64),Z6622,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z1010 68),Z4242,(R Z7790 u64 64),(R u68 Z1010 68)⟩,⟨Z1818,(R (R Z5027 u15 15) u79 79),Z1818,Z1818⟩,⟨Z2660,(R Z5788 u106 106),Z2660,Z2660⟩,⟨Z3304,Z6824,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,Z7109,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z4546,Z1182,Z1182⟩,⟨(R u111 Z2012 111),Z5264,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2786 117),Z6142,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R Z7358 u30 30),(R u1 Z389 1)⟩,⟨Z1349,Z4688,Z1349,Z1349⟩,⟨Z2217,(R Z5458 u91 91),Z2217,Z2217⟩,⟨(R u121 Z2933 121),Z6478,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z885,(R (R Z4112 u15 15) u79 79),(R Z7659 u64 64),Z885⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z4960 u15 15) u79 79) u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2486 111),(R Z5692 u48 48),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3098,(R Z6698 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u117 Z1059 117),Z4291,(R Z7829 u64 64),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R Z5050 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2679,Z5815,Z2679,Z2679⟩,⟨Z3351,Z6852,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,(R Z7135 u30 30),(R u68 Z168 68)⟩,⟨(R Z1230 u96 96),(R Z4578 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2062,Z5309,Z2062,Z2062⟩,⟨(R u117 Z2833 117),(R Z6230 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3879,Z7495,(R Z487 u78 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z4727,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z5493 u48 48) u91 91),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u57 Z2953 57),Z6526,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z922,(R Z4149 u106 106),(R (R Z7696 u30 30) u64 64),Z922⟩,⟨(R u65 Z1700 65),(R (R Z4978 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z5722,Z2560,Z2560⟩,⟨(R (R Z3184 u30 30) u64 64),Z6746,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1103,(R Z4345 u91 91),Z1103,Z1103⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5092 u91 91) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2709,Z5860,Z2709,Z2709⟩,⟨Z3428,Z6910,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R Z7033 u64 64),(R u65 Z22 65)⟩,⟨Z1127,Z4472,Z1127,Z1127⟩,⟨Z1954,Z5159,Z1954,Z1954⟩,⟨(R u117 Z2737 117),Z5998,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3763,Z7184,(R u65 Z218 65)⟩,⟨Z1291,(R Z4649 u48 48),Z1291,Z1291⟩,⟨(R Z2105 u45 45),(R Z5379 u106 106),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z2895,Z6366,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z607 14),(R (R (R Z4064 u15 15) u79 79) u91 91),Z7576,(R u14 Z607 14)⟩,⟨Z1490,(R (R Z4923 u15 15) u79 79),Z1490,Z1490⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5568 u48 48),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u57 Z3014 57),Z6570,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4198,(R (R Z7740 u30 30) u64 64),(R u4 Z980 4)⟩,⟨Z1787,(R (R (R (R Z5014 u15 15) u48 48) u79 79) u106 106),Z1787,Z1787⟩,⟨Z2634,(R Z5774 u106 106),Z2634,Z2634⟩,⟨(R u111 Z3247 111),Z6802,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,Z7084,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1163,Z4508,Z1163,Z1163⟩,⟨Z1976,(R Z5201 u48 48),Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z6094,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3806,Z7321,(R Z328 u79 79)⟩,⟨Z1331,(R Z4672 u48 48),Z1331,Z1331⟩,⟨Z2157,Z5411,Z2157,Z2157⟩,⟨(R u57 Z2916 57),Z6426,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4098 u15 15) u79 79),(R Z7642 u64 64),(R u1 Z817 1)⟩,⟨Z1553,(R (R (R Z4945 u15 15) u48 48) u79 79),Z1553,Z1553⟩,⟨(R u111 Z2432 111),(R Z5666 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3085,Z6638,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4254 u91 91),Z7799,(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5038 u15 15) u48 48) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z5801 u48 48),Z2665,Z2665⟩,⟨(R Z3313 u96 96),(R Z6829 u30 30),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3633,Z7116,(R u4 Z151 4)⟩,⟨(R u32 Z1191 32),(R Z4554 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2021 111),(R Z5276 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2805,Z6162,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z418 65),Z3860,Z7366,(R u65 Z418 65)⟩,⟨Z1366,Z4694,Z1366,Z1366⟩,⟨Z2223,(R (R Z5470 u91 91) u106 106),Z2223,Z2223⟩,⟨(R u121 Z2938 121),(R Z6493 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z894,(R (R Z4116 u15 15) u79 79),Z7669,Z894⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z4964 u15 15) u79 79) u91 91),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2494,Z5697,Z2494,Z2494⟩,⟨Z3102,Z6732,Z3102,Z3102⟩⟩,⟨⟨(R u117 Z1067 117),Z4303,(R Z7836 u64 64),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R Z5054 u15 15) u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2689,(R Z5841 u48 48),Z2689,Z2689⟩,⟨Z3357,Z6865,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3707,(R Z7144 u64 64),(R u68 Z172 68)⟩,⟨(R Z1234 u96 96),(R Z4585 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2068,(R (R Z5320 u48 48) u91 91),Z2068,Z2068⟩,⟨(R u117 Z2843 117),Z6250,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3883,(R Z7502 u30 30),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1445 u91 91) u96 96),Z4732,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2276,(R Z5502 u91 91),Z2276,Z2276⟩,⟨(R u121 Z2973 121),(R Z6533 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z935,(R Z4161 u48 48),Z7706,Z935⟩,⟨Z1720,(R (R (R Z4995 u15 15) u48 48) u79 79),Z1720,Z1720⟩,⟨Z2581,(R Z5733 u48 48),Z2581,Z2581⟩,⟨Z3199,Z6760,Z3199,Z3199⟩⟩,⟨⟨Z1108,(R Z4358 u91 91),Z1108,Z1108⟩,⟨Z1924,(R Z5108 u48 48),Z1924,Z1924⟩,⟨Z2715,Z5865,Z2715,Z2715⟩,⟨Z3458,(R Z6958 u64 64),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,Z6980,(R u1 Z7 1)⟩,⟨Z1116,(R Z4368 u91 91),Z1116,Z1116⟩,⟨Z1935,Z5137,Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z5871,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3716,Z7154,(R u1 Z180 1)⟩,⟨(R u57 Z1250 57),(R Z4595 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2076,Z5339,Z2076,Z2076⟩,⟨Z2857,Z6266,Z2857,Z2857⟩⟩,⟨⟨(R Z543 u91 91),Z3919,Z7510,(R Z543 u91 91)⟩,⟨(R Z1470 u30 30),(R (R Z4909 u15 15) u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2290 u106 106),Z5529,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2981 121),(R Z6542 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z950,Z4170,(R Z7717 u64 64),Z950⟩,⟨Z1741,(R (R Z5000 u15 15) u79 79),Z1741,Z1741⟩,⟨Z2600,Z5750,Z2600,Z2600⟩,⟨(R Z3208 u125 125),(R Z6769 u30 30),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,Z7056,(R u65 Z27 65)⟩,⟨Z1134,(R Z4486 u48 48),Z1134,Z1134⟩,⟨Z1963,(R Z5175 u48 48),Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6022,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z258,Z3782,(R Z7237 u64 64),Z258⟩,⟨(R Z1313 u30 30),(R Z4654 u48 48),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5389,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2902,Z6386,Z2902,Z2902⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z4079 u15 15) u79 79),Z7606,(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1499 u125 125),(R (R (R Z4930 u15 15) u48 48) u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u14 Z2366 14),Z5582,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u121 Z3036 121),Z6594,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z989 4),Z4218,(R (R Z7762 u30 30) u64 64),(R u4 Z989 4)⟩,⟨Z1803,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1803,Z1803⟩,⟨Z2645,(R Z5779 u106 106),Z2645,Z2645⟩,⟨Z3292,Z6814,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,Z7093,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1173,(R Z4513 u106 106),Z1173,Z1173⟩,⟨Z2000,(R Z5221 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2763 53),Z6118,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3827,Z7339,(R u68 Z366 68)⟩,⟨Z1338,Z4679,Z1338,Z1338⟩,⟨Z2162,(R (R Z5424 u48 48) u91 91),Z2162,Z2162⟩,⟨(R u57 Z2922 57),Z6450,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4104 u15 15) u79 79),(R Z7648 u30 30),(R u65 Z845 65)⟩,⟨(R u32 Z1560 32),(R (R Z4951 u15 15) u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z5673 u48 48),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3091,Z6666,Z3091,Z3091⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4274 u106 106),Z7810,(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),(R (R Z5043 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,Z5806,Z2670,Z2670⟩,⟨Z3319,(R Z6839 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7122,(R u68 Z161 68)⟩,⟨Z1211,(R Z4567 u106 106),Z1211,Z1211⟩,⟨Z2036,(R Z5294 u48 48),Z2036,Z2036⟩,⟨(R u53 Z2810 53),(R Z6194 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R Z7387 u64 64),(R u65 Z428 65)⟩,⟨(R u32 Z1399 32),Z4706,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2233 111),(R Z5479 u91 91),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z2946,Z6506,Z2946,Z2946⟩⟩,⟨⟨Z908,Z4124,(R Z7684 u64 64),Z908⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z4970 u15 15) u79 79),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5702,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6738 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z1082,(R Z4322 u91 91),(R Z7845 u64 64),Z1082⟩,⟨(R u53 Z1881 53),Z5071,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2694,(R Z5849 u48 48),Z2694,Z2694⟩,⟨Z3386,(R Z6877 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R (R Z7000 u30 30) u64 64),(R u1 Z14 1)⟩,⟨Z1120,Z4398,Z1120,Z1120⟩,⟨Z1945,(R Z5151 u106 106),Z1945,Z1945⟩,⟨(R u53 Z2726 53),Z5974,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3725,Z7163,(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z4604,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2080,(R Z5366 u48 48),Z2080,Z2080⟩,⟨(R Z2881 u64 64),Z6286,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4050 u15 15) u79 79),Z7518,(R u68 Z580 68)⟩,⟨Z1476,(R (R (R Z4914 u15 15) u48 48) u79 79),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5548 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u57 Z3001 57),(R Z6550 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z967 u91 91),Z4181,(R Z7726 u64 64),(R Z967 u91 91)⟩,⟨Z1761,(R (R (R Z5005 u15 15) u48 48) u79 79),Z1761,Z1761⟩,⟨Z2608,(R Z5755 u106 106),Z2608,Z2608⟩,⟨(R Z3233 u64 64),Z6774,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7061,(R u65 Z31 65)⟩,⟨Z1151,Z4494,Z1151,Z1151⟩,⟨Z1969,Z5186,Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z6061 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z7264 u64 64),(R Z276 u78 78)⟩,⟨Z1319,(R Z4662 u48 48),Z1319,Z1319⟩,⟨Z2141,(R Z5400 u48 48),Z2141,Z2141⟩,⟨Z2906,Z6406,Z2906,Z2906⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4086 u15 15) u79 79),(R Z7633 u30 30),(R u14 Z659 14)⟩,⟨Z1544,(R (R Z4935 u15 15) u79 79),Z1544,Z1544⟩,⟨(R u109 Z2377 109),(R Z5653 u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3072,Z6606,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z1004 68),Z4234,Z7783,(R u68 Z1004 68)⟩,⟨Z1815,(R (R Z5024 u15 15) u79 79),Z1815,Z1815⟩,⟨Z2649,(R Z5785 u106 106),Z2649,Z2649⟩,⟨Z3298,Z6820,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3614,(R Z7106 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1179,Z4530,Z1179,Z1179⟩,⟨(R u111 Z2008 111),(R Z5251 u48 48),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2783 117),(R Z6130 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R Z7352 u64 64),(R u68 Z379 68)⟩,⟨Z1344,Z4684,Z1344,Z1344⟩,⟨(R Z2210 u47 47),(R (R Z5447 u48 48) u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2929 57),Z6462,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z864,(R (R Z4109 u15 15) u79 79),Z7654,Z864⟩,⟨Z1568,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1568,Z1568⟩,⟨(R u111 Z2482 111),(R Z5688 u48 48),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3095,(R Z6686 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u117 Z1053 117),(R Z4287 u48 48),Z7821,(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2675,Z5810,Z2675,Z2675⟩,⟨Z3333,(R Z6844 u30 30),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R Z7127 u64 64),(R u68 Z165 68)⟩,⟨Z1221,(R Z4573 u106 106),Z1221,Z1221⟩,⟨(R (R Z2056 u8 8) u48 48),Z5302,(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,⟨(R u53 Z2820 53),Z6210,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z440,Z3876,(R Z7394 u64 64),Z440⟩,⟨(R Z1418 u12 12),Z4722,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2242,(R (R Z5490 u48 48) u91 91),Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z6515,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z915,Z4141,(R Z7691 u30 30),Z915⟩,⟨(R u65 Z1692 65),(R (R Z4975 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5707,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6742,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z1100 u30 30),(R Z4334 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5081 u48 48),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2703,Z5855,Z2703,Z2703⟩,⟨Z3424,Z6885,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R Z7021 u64 64),(R u1 Z18 1)⟩,⟨Z1124,Z4414,Z1124,Z1124⟩,⟨Z1950,(R Z5155 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2734 53),Z5986,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3730,(R Z7172 u64 64),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),Z4614,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2086 57),(R Z5376 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2892,Z6358,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4058 u15 15) u79 79),Z7540,(R u68 Z592 68)⟩,⟨Z1484,(R (R Z4919 u15 15) u79 79),Z1484,Z1484⟩,⟨(R u109 Z2330 109),Z5558,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 Z3011 57),(R Z6562 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4188,(R Z7735 u30 30),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5010 u15 15) u79 79),Z1765,Z1765⟩,⟨Z2613,(R (R Z5768 u48 48) u106 106),Z2613,Z2613⟩,⟨(R u111 Z3243 111),Z6794,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z7066,Z35⟩,⟨Z1158,Z4502,Z1158,Z1158⟩,⟨Z1973,Z5192,Z1973,Z1973⟩,⟨(R u53 Z2755 53),Z6077,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z281,Z3800,Z7309,Z281⟩,⟨Z1328,(R Z4669 u48 48),Z1328,Z1328⟩,⟨Z2149,Z5405,Z2149,Z2149⟩,⟨Z2910,Z6418,Z2910,Z2910⟩⟩,⟨⟨(R u14 Z670 14),(R (R (R Z4095 u15 15) u48 48) u79 79),Z7638,(R u14 Z670 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4940 u15 15) u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5660,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R Z3078 u64 64),(R Z6626 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z1012 68),Z4246,(R Z7793 u64 64),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R Z5028 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z5796 u48 48),Z2661,Z2661⟩,⟨Z3307,Z6825,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3619,Z7110,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1184 32),Z4551,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2014 111),Z5265,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2787 117),Z6146,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3854,(R (R Z7361 u30 30) u64 64),(R u1 Z398 1)⟩,⟨Z1358,Z4690,Z1358,Z1358⟩,⟨(R u111 Z2220 111),(R Z5462 u91 91),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2934 121),Z6486,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z887,(R (R Z4113 u15 15) u79 79),Z7661,Z887⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z4961 u15 15) u79 79) u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2488 111),Z5693,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3099,(R Z6710 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u117 Z1062 117),Z4294,(R Z7832 u64 64),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R Z5051 u15 15) u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,Z5816,Z2680,Z2680⟩,⟨Z3352,(R Z6855 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3694,(R (R Z7136 u30 30) u64 64),(R u68 Z169 68)⟩,⟨Z1231,(R Z4579 u106 106),Z1231,Z1231⟩,⟨Z2064,Z5311,Z2064,Z2064⟩,⟨(R u117 Z2834 117),Z6238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3880,Z7499,(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1442 u91 91) u96 96),Z4729,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5498 u91 91),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u57 Z2954 57),(R Z6529 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z924,(R Z4150 u106 106),Z7701,Z924⟩,⟨Z1706,(R (R Z4991 u15 15) u79 79),Z1706,Z1706⟩,⟨Z2575,Z5723,Z2575,Z2575⟩,⟨Z3195,(R Z6747 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z1104,(R Z4346 u91 91),Z1104,Z1104⟩,⟨(R u117 Z1913 117),(R (R Z5095 u48 48) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2710,Z5861,Z2710,Z2710⟩,⟨Z3430,Z6913,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,(R Z7036 u64 64),(R u65 Z23 65)⟩,⟨Z1128,(R Z4473 u106 106),Z1128,Z1128⟩,⟨Z1957,Z5161,Z1957,Z1957⟩,⟨(R u117 Z2738 117),Z6002,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3775,(R Z7187 u64 64),(R u65 Z219 65)⟩,⟨Z1296,(R Z4650 u48 48),Z1296,Z1296⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5381 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2897,Z6370,Z2897,Z2897⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4066 u15 15) u79 79),Z7579,(R (R Z625 u15 15) u45 45)⟩,⟨(R Z1495 u125 125),(R (R Z4925 u15 15) u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2339 109),(R Z5570 u48 48),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u57 Z3015 57),Z6574,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z982 4),Z4206,(R (R Z7747 u30 30) u64 64),(R u4 Z982 4)⟩,⟨Z1788,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1788,Z1788⟩,⟨Z2635,(R Z5775 u106 106),Z2635,Z2635⟩,⟨(R u111 Z3256 111),(R Z6805 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R Z7085 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1164,Z4509,Z1164,Z1164⟩,⟨Z1977,Z5204,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z6098 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3808,Z7323,(R Z329 u79 79)⟩,⟨Z1333,Z4674,Z1333,Z1333⟩,⟨Z2158,Z5414,Z2158,Z2158⟩,⟨(R u57 Z2917 57),Z6430,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4099 u15 15) u79 79),(R Z7643 u30 30),(R u1 Z819 1)⟩,⟨(R u32 Z1554 32),(R (R Z4946 u15 15) u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2433 111),(R Z5667 u106 106),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3086,Z6646,Z3086,Z3086⟩⟩,⟨⟨Z1023,Z4258,Z7803,Z1023⟩,⟨(R u4 Z1831 4),(R (R (R Z5039 u15 15) u48 48) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z5802,Z2666,Z2666⟩,⟨(R Z3314 u96 96),Z6831,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,(R Z7117 u64 64),(R u4 Z157 4)⟩,⟨(R u32 Z1193 32),(R Z4556 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u111 Z2023 111),(R Z5278 u48 48),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2806,(R Z6166 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R Z7369 u64 64),(R u65 Z421 65)⟩,⟨Z1367,Z4696,Z1367,Z1367⟩,⟨Z2224,(R (R Z5472 u91 91) u106 106),Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R Z6494 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z895,(R (R Z4117 u15 15) u79 79),(R Z7672 u64 64),Z895⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z4965 u15 15) u79 79) u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2497,Z5698,Z2497,Z2497⟩,⟨Z3103,Z6734,Z3103,Z3103⟩⟩,⟨⟨(R u117 Z1069 117),Z4305,Z7838,(R u117 Z1069 117)⟩,⟨Z1865,(R (R Z5055 u15 15) u79 79),Z1865,Z1865⟩,⟨Z2690,(R Z5842 u48 48),Z2690,Z2690⟩,⟨Z3359,(R Z6868 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3708,Z7146,(R u68 Z173 68)⟩,⟨Z1235,(R Z4586 u106 106),Z1235,Z1235⟩,⟨Z2070,(R Z5323 u91 91),Z2070,Z2070⟩,⟨(R u117 Z2844 117),(R Z6253 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z3884,Z7503,(R (R Z514 u12 12) u15 15)⟩,⟨(R Z1446 u96 96),(R (R Z4904 u15 15) u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2278,(R Z5505 u91 91),Z2278,Z2278⟩,⟨(R u121 Z2974 121),(R Z6534 u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z938,(R Z4162 u48 48),Z7707,Z938⟩,⟨Z1726,(R (R Z4996 u15 15) u79 79),Z1726,Z1726⟩,⟨Z2582,(R Z5737 u48 48),Z2582,Z2582⟩,⟨Z3200,(R Z6763 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z1110,(R Z4361 u91 91),Z1110,Z1110⟩,⟨Z1925,Z5114,Z1925,Z1925⟩,⟨Z2716,Z5866,Z2716,Z2716⟩,⟨Z3488,Z6965,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40249 ok40249)
