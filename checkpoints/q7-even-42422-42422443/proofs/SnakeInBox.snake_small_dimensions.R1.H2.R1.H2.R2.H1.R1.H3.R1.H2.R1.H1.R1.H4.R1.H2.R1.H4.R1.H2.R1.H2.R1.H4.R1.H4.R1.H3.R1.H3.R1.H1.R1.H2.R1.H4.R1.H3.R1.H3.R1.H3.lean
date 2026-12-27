import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s21453 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 123154228576340) (lf 286727) (lf 286727)) (node (lf 26941189316623) (lf 1080981565829988436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1126021967331868826) (lf 693632412101591054) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 16712130793)) (node (node (lf 1155085) (lf 1144052852877934716) (lf 1155085) (lf 1155085)) (node (lf 1532085) (lf 9372026976508780085344) (lf 1532085) (lf 1532085)) (node (lf 123709958062288) (lf 999880487445446676) (lf 123709958062288) (lf 123709958062288)) (lf 3490079)) (node (node (lf 5972893717) (lf 9298239972726016966702) (lf 5972893717) (lf 5972893717)) (node (lf 5302214723) (lf 124804904910874) (lf 5302214723) (lf 5302214723)) (node (lf 811051) (lf 118753161773088) (lf 811051) (lf 811051)) (lf 3359079)) (node (node (lf 55528894341157) (lf 1144039658134208566) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (lf 974965) (lf 1135002772669693998))) (node (node (node (lf 7158066364012550996100) (lf 1080981567373705302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914660876304) (lf 1144037459110920276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332690034767) (lf 78069084061710) (lf 53332690034767) (lf 53332690034767)) (lf 1711436586065756268)) (node (node (lf 2214731791) (lf 1026915279752036396) (lf 2214731791) (lf 2214731791)) (node (lf 8523341883) (lf 9298276037806919712880) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 972859988789952534) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337)) (node (node (lf 119857170497674) (lf 9298122882434240004148) (lf 119857170497674) (lf 119857170497674)) (node (lf 14027366541) (lf 16844718112) (lf 14027366541) (lf 14027366541)) (node (lf 7584194661) (lf 1044943972181000224) (lf 7584194661) (lf 7584194661)) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 1116994970223018042) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48934106488855) (lf 693631310576697356) (lf 48934106488855) (lf 48934106488855)) (lf 2023603) (lf 1116991672695062580))) (node (node (node (lf 1630343) (lf 1117015860944044039) (lf 1630343) (lf 1630343)) (node (lf 11363716797751741530148) (lf 9298140915524447191126) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376054863) (lf 675621311724306452) (lf 6376054863) (lf 6376054863)) (lf 2089209)) (node (node (lf 10134659219) (lf 9372062976718496792620) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 124804099473422) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 8191246163922941165590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 4228128795) (lf 981886979388424246) (lf 4228128795) (lf 4228128795)) (node (lf 114912858267791) (lf 1022431475628900388) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 936839987327336486) (lf 8523751535) (lf 8523751535)) (lf 3408255)) (node (node (lf 15637749927) (lf 9371972912422530613306) (lf 15637749927) (lf 15637749927)) (node (lf 135804653068487) (lf 738667307924226060) (lf 135804653068487) (lf 135804653068487)) (lf 7852433461) (lf 136348368306230))) (node (node (node (lf 1384593) (lf 1080990363466727526) (lf 1384593) (lf 1384593)) (node (lf 31339772813353) (lf 9298167939321234718810) (lf 31339772813353) (lf 31339772813353)) (node (lf 1144037465621446862) (lf 891794094777696276) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3383707)) (node (node (lf 98966046916740) (lf 8265069182209072152622) (lf 98966046916740) (lf 98966046916740)) (node (lf 5436416069) (lf 1044959918052671508) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 972862187813453850) (lf 128108608659625) (lf 128108608659625)) (lf 3424599)) (node (node (lf 6375858199) (lf 1026938369496236086) (lf 6375858199) (lf 6375858199)) (node (lf 12396644407632502259728) (lf 138003608223806) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718383) (lf 999913472794427454) (lf 17114718383) (lf 17114718383)) (lf 1135001673023848492)) (node (node (lf 12550758539) (lf 9298140911126400680014) (lf 12550758539) (lf 12550758539)) (node (lf 123709622509769) (lf 7969660050658608447502) (lf 123709622509769) (lf 123709622509769)) (lf 7986798647) (lf 1116994971229945914)))) (node (node (node (node (lf 1204357) (lf 126452763508820) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 1008926169741606996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510305365) (lf 747675606019473422) (lf 6510305365) (lf 6510305365)) (lf 16712114393)) (node (node (lf 774698310208405636) (lf 810742496564248620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16980074677) (lf 9298194966416557129828) (lf 16980074677) (lf 16980074677)) (node (lf 1892579) (lf 693636808134836246) (lf 1892579) (lf 1892579)) (lf 3227941)) (node (node (lf 10268893333) (lf 9372080992216517935150) (lf 10268893333) (lf 10268893333)) (node (lf 1663171) (lf 137999044558874) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 118753161838624) (lf 1941731) (lf 1941731)) (lf 3457387)) (node (node (lf 6641602578041397330052) (lf 1135043453861691446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933972369429) (lf 666609713886167052) (lf 48933972369429) (lf 48933972369429)) (lf 974899) (lf 98964972421172))) (node (node (node (lf 565253) (lf 1144031962157006934) (lf 565253) (lf 565253)) (node (lf 3959873587) (lf 1135032458745249876) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701911) (lf 78069486780430) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902529118)) (node (node (lf 3288473613) (lf 1144008871808499756) (lf 3288473613) (lf 3288473613)) (node (lf 8523341871) (lf 1022399588180606988) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 7674593214670058078230) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 2214813717) (lf 9150593965840568942644) (lf 2214813717) (lf 2214813717)) (node (lf 114362766885004) (lf 124807723647008) (lf 114362766885004) (lf 114362766885004)) (node (lf 7315693613) (lf 1044953867785797664) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 1384489) (lf 8265105217603160948794) (lf 1384489) (lf 1384489)) (node (lf 103367511432038939215052822) (lf 693631312589963276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1728691) (lf 1144013269854748679))) (node (node (node (lf 598041) (lf 1144037459580928096) (lf 598041) (lf 598041)) (node (lf 12148170901) (lf 9150593984532266614870) (lf 12148170901) (lf 12148170901)) (node (lf 123710025195727) (lf 693635708623208468) (lf 123710025195727) (lf 123710025195727)) (lf 16980582625)) (node (node (lf 10403111059) (lf 9371756733043346669614) (lf 10403111059) (lf 10403111059)) (node (lf 127008023044291) (lf 1022399588717477908) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 84665616826394) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 6375612439) (lf 1135009369000722486) (lf 6375612439) (lf 6375612439)) (node (lf 122609439694991) (lf 124805710331942) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927759) (lf 7969930279830390702118) (lf 7449927759) (lf 7449927759)) (lf 3539327)) (node (node (lf 3959791659) (lf 9298276008120105762874) (lf 3959791659) (lf 3959791659)) (node (lf 9076798002144061571222) (lf 936825693676109836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980549861) (lf 138547525812278))) (node (node (node (lf 1646761) (lf 1144040758250029158) (lf 1646761) (lf 1646761)) (node (lf 11511308765289750265880) (lf 9298276025712291807322) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338129) (lf 1044916484389994516) (lf 6510338129) (lf 6510338129)) (lf 3260681)) (node (node (lf 118207768879251) (lf 1116988373153251374) (lf 118207768879251) (lf 118207768879251)) (node (lf 7047094345) (lf 1022407285433204758) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 891802890870751264) (lf 136905372803301) (lf 136905372803301)) (lf 3227993)) (node (node (lf 10551960982613844508686) (lf 1026940568519524406) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14027448465) (lf 1022439174492110918) (lf 14027448465) (lf 14027448465)) (node (lf 62129856716849) (lf 8191327255104513048646) (lf 62129856716849) (lf 62129856716849)) (lf 95666437537838)) (node (node (lf 11068532859376786292772) (lf 9298167932724164952142) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136903762043033) (lf 6124994650483552600078) (lf 136903762043033) (lf 136903762043033)) (lf 16712130775) (lf 113258758045774)))) (node (node (node (node (lf 1335431) (lf 136348368306260) (lf 1335431) (lf 1335431)) (node (lf 130853629149350) (lf 1117012562409111636) (lf 130853629149350) (lf 130853629149350)) (node (lf 745557) (lf 891790796242812942) (lf 745557) (lf 745557)) (lf 1040507)) (node (node (lf 113811198713999) (lf 1008900880973873196) (lf 113811198713999) (lf 113811198713999)) (node (lf 2072749) (lf 9298276031209849946212) (lf 2072749) (lf 2072749)) (node (lf 57731139018789) (lf 7674539171474529533974) (lf 57731139018789) (lf 57731139018789)) (lf 3260711)) (node (node (lf 1269787) (lf 8264979113515059462196) (lf 1269787) (lf 1269787)) (node (lf 14698537163) (lf 1022435873004388378) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 108856349278240) (lf 1958091) (lf 1958091)) (lf 3441009)) (node (node (lf 8412526040113757855876) (lf 8043708259921224646714) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973385237) (lf 7674512144379207122956) (lf 5973385237) (lf 5973385237)) (lf 2023669) (lf 98965106884660))) (node (node (node (lf 1613957) (lf 1080983766396960858) (lf 1613957) (lf 1613957)) (node (lf 12148170915) (lf 1144040757645852756) (lf 12148170915) (lf 12148170915)) (node (lf 8523620447) (lf 999877188910563342) (lf 8523620447) (lf 8523620447)) (lf 115457101795695841518534718)) (node (node (lf 5436219409) (lf 9150593961442522431532) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 137998104789004) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 82467533291542) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473719)) (node (node (lf 221205) (lf 9298194940028278063156) (lf 221205) (lf 221205)) (node (lf 129756332327052) (lf 124809065988128) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177901) (lf 1044925280483147812) (lf 16175177901) (lf 16175177901)) (lf 3375485)) (node (node (lf 7046766631) (lf 9298140900131284402234) (lf 7046766631) (lf 7046766631)) (node (lf 122610110881991) (lf 76969035431948) (lf 122610110881991) (lf 122610110881991)) (lf 8121131109) (lf 8926167094))) (node (node (node (lf 1253511) (lf 1080989263820882020) (lf 1253511) (lf 1253511)) (node (lf 34638441930775) (lf 9298194958719975735382) (lf 34638441930775) (lf 34638441930775)) (node (lf 140202833862863) (lf 7305604288900155785236) (lf 140202833862863) (lf 140202833862863)) (lf 16712081633)) (node (node (lf 14161240211) (lf 1116988373153005614) (lf 14161240211) (lf 14161240211)) (node (lf 8486466154191170060422) (lf 1130493676355878932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 936833390257373210) (lf 57731273498697) (lf 57731273498697)) (lf 3342661)) (node (node (lf 1812127759) (lf 119852807913526) (lf 1812127759) (lf 1812127759)) (node (lf 8781587041621250719886) (lf 15234220080) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449731119) (lf 122052099424304) (lf 7449731119) (lf 7449731119)) (lf 837764097616855084)) (node (node (lf 11745468587) (lf 1008919572671791182) (lf 11745468587) (lf 11745468587)) (node (lf 1777753) (lf 8191327223218675843084) (lf 1777753) (lf 1777753)) (lf 8523817079) (lf 927843786880041018))) (node (node (node (lf 10403029131) (lf 1144046255808168048) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751532957909018) (lf 9150612004428334268512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 7969732111551181389844) (lf 53332689952801) (lf 53332689952801)) (lf 3211535)) (node (node (lf 117657878806662) (lf 9150566940944269787182) (lf 117657878806662) (lf 117657878806662)) (node (lf 14564270279) (lf 124804636590102) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 1044925280483049504) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490139)) (node (node (lf 2617548835) (lf 1144034160575987766) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353737) (lf 1022439175700070488) (lf 132506252353737) (lf 132506252353737)) (lf 13577312605488510795824) (lf 963865986695086126)) (node (node (lf 11611234445) (lf 9372026966613175435342) (lf 11611234445) (lf 11611234445)) (node (lf 1117012018962432152) (lf 7305586271203111387150) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1144050661371723990) (lf 1117005966346223694)))) (node (node (node (node (lf 1597579) (lf 139647037456468) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 1035951066443415636) (lf 62125695688749) (lf 62125695688749)) (node (lf 1024097) (lf 1044913185855111182) (lf 1024097) (lf 1024097)) (lf 2089211)) (node (node (lf 927837190414786694) (lf 9297996777246626889772) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228341815) (lf 9372026979807314968678) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644037) (lf 82466593570838) (lf 134705812644037) (lf 134705812644037)) (lf 3522861)) (node (node (lf 6107389979) (lf 1008905279020630068) (lf 6107389979) (lf 6107389979)) (node (lf 14027415749) (lf 1044959918455324698) (lf 14027415749) (lf 14027415749)) (node (lf 2056363) (lf 127550328651808) (lf 2056363) (lf 2056363)) (lf 3391859)) (node (node (lf 88859811084653856798556166) (lf 1008908577555513402) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761367) (lf 5682272791614206427148) (lf 1761367) (lf 1761367)) (lf 2007219) (lf 1026919680013271092))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 837768498751226002) (lf 1135043453861691476) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825364451407) (lf 7969930266636251168782) (lf 69825364451407) (lf 69825364451407)) (lf 17114833145)) (node (node (lf 1204243) (lf 9371981911925203976236) (lf 1204243) (lf 1204243)) (node (lf 11953868501719538221060) (lf 1044959917515800588) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288199) (lf 936831191234363414) (lf 135805324288199) (lf 135805324288199)) (lf 3227961)) (node (node (lf 270349) (lf 9298276004821570879540) (lf 270349) (lf 270349)) (node (lf 100949364644900102929432590) (lf 127558583386144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072813) (lf 8560172045895129923620) (lf 2072813) (lf 2072813)) (lf 3473789)) (node (node (lf 3825606697) (lf 9150593969139103825978) (lf 3825606697) (lf 3825606697)) (node (lf 119311441649815) (lf 936825693675978764) (lf 119311441649815) (lf 119311441649815)) (lf 8389566549) (lf 123154228576310))) (node (node (node (lf 1253509) (lf 1135032459483644004) (lf 1253509) (lf 1253509)) (node (lf 93696104730989123407855654) (lf 9372062999808240975958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140202699579599) (lf 738671705165398036) (lf 140202699579599) (lf 140202699579599)) (lf 1144052860462170336)) (node (node (lf 83418980840614172431630340) (lf 8264979110216524578862) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4899528773) (lf 1022424877485293588) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 84666556481562) (lf 66528037642341) (lf 66528037642341)) (lf 3342673)) (node (node (lf 6375563279) (lf 136347495596086) (lf 6375563279) (lf 6375563279)) (node (lf 1712209) (lf 107758783856696) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 127550328651832) (lf 17114718439) (lf 17114718439)) (lf 1008900883591462956)) (node (node (lf 11745452195) (lf 8265105228598277226574) (lf 11745452195) (lf 11745452195)) (node (lf 66526963769429) (lf 6124985643284297842702) (lf 66526963769429) (lf 66526963769429)) (lf 8523800679) (lf 1008908580172857402))) (node (node (node (lf 11476787339) (lf 1135043454599921784) (lf 11476787339) (lf 11476787339)) (node (lf 12550824107) (lf 9298194964217533874272) (lf 12550824107) (lf 12550824107)) (node (lf 53332287299617) (lf 81368021598228) (lf 53332287299617) (lf 53332287299617)) (lf 3293463)) (node (node (lf 3825410071) (lf 9298167915131978907694) (lf 3825410071) (lf 3825410071)) (node (lf 15638012101) (lf 1044959918186889238) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 972868784883023904) (lf 892971) (lf 892971)) (lf 3375461)) (node (node (lf 11476983971) (lf 1135030259721961526) (lf 11476983971) (lf 11476983971)) (node (lf 6107603027) (lf 6124958620587021942796) (lf 6107603027) (lf 6107603027)) (lf 16175177961) (lf 1035923580733145134)) (node (node (lf 1062944631225090188) (lf 981902372551442516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 104576584825607806998102042) (lf 8559964868217642598414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 13872496543863466164312) (lf 117656804573268))))) (node (node (node (node (node (lf 286739) (lf 123151745449991) (lf 286739) (lf 286739)) (node (lf 34637904994319) (lf 1117010363385823316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1126021967331803290) (lf 7969687072256372719630) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 16712130777)) (node (node (lf 9887652990688889487364) (lf 9297942734051098345516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1532077) (lf 9298276029010826690656) (lf 1532077) (lf 1532077)) (node (lf 827491) (lf 8191246162823429537812) (lf 827491) (lf 827491)) (lf 3522847)) (node (node (lf 3825475609) (lf 9372026949020989390894) (lf 3825475609) (lf 3825475609)) (node (lf 6107553867) (lf 137999044444186) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 122052099309600) (lf 614443) (lf 614443)) (lf 3408231)) (node (node (lf 88253503491431971867082756) (lf 1144040757645852726) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698569923) (lf 666609712812425228) (lf 14698569923) (lf 14698569923)) (lf 958515) (lf 1144009971319816197))) (node (node (node (lf 106501) (lf 1135024762163740677) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 1035953265466703956) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 78069486714894) (lf 69825498701915) (lf 69825498701915)) (lf 2072821)) (node (node (lf 3288473615) (lf 1080958476085788716) (lf 3288473615) (lf 3288473615)) (node (lf 4228309039) (lf 9372081028500401651824) (lf 4228309039) (lf 4228309039)) (node (lf 8707908163813707907236) (lf 999881586956828694) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873)) (node (node (lf 119859250946194) (lf 9298140896832749518900) (lf 119859250946194) (lf 119859250946194)) (node (lf 15906513037) (lf 15234170912) (lf 15906513037) (lf 15906513037)) (node (lf 8389533805) (lf 972891874627551264) (lf 8389533805) (lf 8389533805)) (lf 3375481)) (node (node (lf 1035920284480454790) (lf 1135009369000935482) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232641372183) (lf 6051225687487578062860) (lf 52232641372183) (lf 52232641372183)) (lf 2056403) (lf 1135006071070359604))) (node (node (node (lf 204817) (lf 1117015861950873696) (lf 204817) (lf 204817)) (node (lf 11363716797751741530132) (lf 9371927891819419615318) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8523604055) (lf 675621312126959636) (lf 8523604055) (lf 8523604055)) (lf 2089201)) (node (node (lf 10403094675) (lf 9372080991117006307372) (lf 10403094675) (lf 10403094675)) (node (lf 47834057990211) (lf 137998239006734) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266394278) (lf 8191291199919214952470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955)) (node (node (lf 6375612443) (lf 1008908577555300406) (lf 6375612443) (lf 6375612443)) (node (lf 131406606508239) (lf 1044959919126413348) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211023) (lf 972868784883171366) (lf 7584211023) (lf 7584211023)) (lf 3441023)) (node (node (lf 15637749925) (lf 9298194943326812946490) (lf 15637749925) (lf 15637749925)) (node (lf 122609976533143) (lf 738667308863750156) (lf 122609976533143) (lf 122609976533143)) (lf 16980582645) (lf 138546787041285))) (node (node (node (lf 1646737) (lf 1117019160485757030) (lf 1646737) (lf 1646737)) (node (lf 66524279136309) (lf 9371954915616207143002) (lf 66524279136309) (lf 66524279136309)) (node (lf 1144036915530088654) (lf 936830091722489876) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178761)) (node (node (lf 98966248267908) (lf 981880382318870574) (lf 98966248267908) (lf 98966248267908)) (node (lf 5973286981) (lf 1130488178931875862) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 999883785980330010) (lf 136905372803303) (lf 136905372803303)) (lf 3473751)) (node (node (lf 6375858191) (lf 1035945568885194806) (lf 6375858191) (lf 6375858191)) (node (lf 14027448521) (lf 127558583386174) (lf 14027448521) (lf 14027448521)) (node (lf 16040714415) (lf 999917870841004094) (lf 16040714415) (lf 16040714415)) (lf 1135001673158066220)) (node (node (lf 6862972516324592599178) (lf 9371927887421373104206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 136904298930391) (lf 8191020979543525720078) (lf 136904298930391) (lf 136904298930391)) (lf 7986667575) (lf 1135009369605242938)))) (node (node (node (node (lf 1335429) (lf 126452897726548) (lf 1335429) (lf 1335429)) (node (lf 91277957943849737030778894) (lf 1026940568519524436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8389402715) (lf 78068547059726) (lf 8389402715) (lf 8389402715)) (lf 16712016089)) (node (node (lf 1171471) (lf 8264952087519248678956) (lf 1171471) (lf 1171471)) (node (lf 16980074669) (lf 9371981942711529554020) (lf 16980074669) (lf 16980074669)) (node (lf 1859779) (lf 693636809208578070) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 14563877015) (lf 1026919677798301748) (lf 14563877015) (lf 14563877015)) (node (lf 1794251) (lf 1022424877887946778) (lf 1794251) (lf 1794251)) (node (lf 1941707) (lf 122052099375136) (lf 1941707) (lf 1941707)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 1144050653250650166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5704933445) (lf 666609714423037964) (lf 5704933445) (lf 5704933445)) (lf 811059) (lf 837768495663366196))) (node (node (node (lf 1155205) (lf 1008926172224684122) (lf 1155205) (lf 1155205)) (node (lf 3959840803) (lf 1144039658134208596) (lf 3959840803) (lf 3959840803)) (node (lf 6510338135) (lf 891790796243009550) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902529086)) (node (node (lf 5435957261) (lf 9298122878036193493036) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 1022401787203895308) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 82467130572822) (lf 57731273252903) (lf 57731273252903)) (lf 3522869)) (node (node (lf 2214813709) (lf 9298167918430513791028) (lf 2214813709) (lf 2214813709)) (node (lf 1062963874826322060) (lf 124807857881120) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389500973) (lf 1044957166320730144) (lf 8389500973) (lf 8389500973)) (lf 3539321)) (node (node (lf 2751782949) (lf 8265123232001670463546) (lf 2751782949) (lf 2751782949)) (node (lf 103367511432038389123694614) (lf 7969687071156861091852) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9224480056518695862450) (lf 1144013270459334708))) (node (node (node (lf 598057) (lf 1144037459715145824) (lf 598057) (lf 598057)) (node (lf 12148056213) (lf 9298167937122211463254) (lf 12148056213) (lf 12148056213)) (node (lf 140202833862875) (lf 693635709696950292) (lf 140202833862875) (lf 140202833862875)) (lf 2072825)) (node (node (lf 12013723795) (lf 837765192095285294) (lf 12013723795) (lf 12013723795)) (node (lf 127008023109831) (lf 1022401787740766228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 84666153697306) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 4228128783) (lf 1144016568389681206) (lf 4228128783) (lf 4228128783)) (node (lf 122609439662223) (lf 1022435873809694758) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927727) (lf 4161208368) (lf 7449927727) (lf 7449927727)) (lf 783720902088310828)) (node (node (lf 3154468899) (lf 9372062984415078187066) (lf 3154468899) (lf 3154468899)) (node (lf 9076770979996205891734) (lf 972854491232059404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980549813) (lf 139646432886789))) (node (node (node (lf 7379454317793767374980) (lf 1135039056419192944) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11511308765289616048152) (lf 9372063002007264231514) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338081) (lf 738671705970737172) (lf 6510338081) (lf 6510338081)) (lf 3293449)) (node (node (lf 83573018345606) (lf 1135002771931168814) (lf 83573018345606) (lf 83573018345606)) (node (lf 7047159881) (lf 1022408384944848918) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 936838887815544864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277145)) (node (node (lf 10551960982613441822734) (lf 1035947767908483126) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 16174948553) (lf 1044959921408114758) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 8560262136579375169606) (lf 62129454063665) (lf 62129454063665)) (lf 837765197128482862)) (node (node (lf 11068532859376786292748) (lf 9371954909019137376334) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1117015867454570696) (lf 675618012652552206) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 17114783975) (lf 963883579015348302)))) (node (node (node (node (lf 1597575) (lf 138547391594580) (lf 1597575) (lf 1597575)) (node (lf 1071952929991475342) (lf 1135026961187029076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1024091) (lf 936826793187606542) (lf 1024091) (lf 1024091)) (lf 1007707)) (node (node (lf 783705509597364358) (lf 1135001672419295276) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16980025517) (lf 9372063007504822370404) (lf 16980025517) (lf 16980025517)) (node (lf 107598678076773038304280644) (lf 8191048005539336503318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 483355) (lf 9371783757939645825076) (lf 483355) (lf 483355)) (node (lf 13893197963) (lf 1130522264061280282) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 114354578505760) (lf 1958059) (lf 1958059)) (lf 3457393)) (node (node (lf 1368103) (lf 8265069188806141919290) (lf 1368103) (lf 1368103)) (node (lf 48933972254741) (lf 7969660049559096819724) (lf 48933972254741) (lf 48933972254741)) (lf 2056437) (lf 981883683739484212))) (node (node (node (lf 122887) (lf 1135026961791287386) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 1117024657037197396) (lf 12148170899) (lf 12148170899)) (node (lf 52232909938767) (lf 1044913185855356942) (lf 52232909938767) (lf 52232909938767)) (lf 17114783967)) (node (node (lf 9731956877) (lf 9298167914032467279916) (lf 9731956877) (lf 9731956877)) (node (lf 8338874188302428700867) (lf 124803965386764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 936831191234314262) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522871)) (node (node (lf 221197) (lf 9371981916323250487348) (lf 221197) (lf 221197)) (node (lf 1695823) (lf 138003205521440) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 90164114685988) (lf 16980484325) (lf 16980484325)) (lf 3391869)) (node (node (lf 3288670245) (lf 8412724206189379584058) (lf 3288670245) (lf 3288670245)) (node (lf 135804653084887) (lf 76969572302860) (lf 135804653084887) (lf 135804653084887)) (lf 8121131093) (lf 9060384822))) (node (node (node (lf 1384583) (lf 1080989263955099748) (lf 1384583) (lf 1384583)) (node (lf 65425170178103) (lf 9298239994716249522262) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610245099727) (lf 7674539170375017906196) (lf 122610245099727) (lf 122610245099727)) (lf 2040049)) (node (node (lf 7748434236364146507923) (lf 1135002771930923054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489772093574) (lf 1022408384810631188) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 972862187813208090) (lf 57731273498665) (lf 57731273498665)) (lf 3457359)) (node (node (lf 4228079639) (lf 123151745450038) (lf 4228079639) (lf 4228079639)) (node (lf 8781650092566125297806) (lf 124808529051696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 972885277557686320) (lf 16175194343) (lf 16175194343)) (lf 94566926155820)) (node (node (lf 11611234467) (lf 1117005965339295822) (lf 11611234467) (lf 11611234467)) (node (lf 53332287348821) (lf 5534689832924518449166) (lf 53332287348821) (lf 53332287348821)) (lf 8121147495) (lf 102263507550266))) (node (node (node (lf 11476770955) (lf 1135043453861691397) (lf 11476770955) (lf 11476770955)) (node (lf 11585104751532957843482) (lf 9298185957018279116896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510288977) (lf 8191093040436098662420) (lf 6510288977) (lf 6510288977)) (lf 3195157)) (node (node (lf 1253401) (lf 9298140893534214635566) (lf 1253401) (lf 1253401)) (node (lf 15638012103) (lf 1022425977131155478) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 91263223513120) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539291)) (node (node (lf 11208532131) (lf 1026943867054456886) (lf 11208532131) (lf 11208532131)) (node (lf 132506252353681) (lf 1044959922616074328) (lf 132506252353681) (lf 132506252353681)) (lf 16175194345) (lf 1008901982968873006)) (node (node (lf 11611185293) (lf 9298276019115222040654) (lf 11611185293) (lf 11611185293)) (node (lf 9150593986187843141784) (lf 7674521152677973508110) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2039929) (lf 1135020364721520718)))) (node (node (node (node (lf 1335443) (lf 1008923973201428566) (lf 1335443) (lf 1335443)) (node (lf 62125695688745) (lf 1080987063388209236) (lf 62125695688745) (lf 62125695688745)) (node (lf 1024085) (lf 738668407435853838) (lf 1024085) (lf 1024085)) (lf 2056411)) (node (node (lf 927837190347636870) (lf 9371783753541599313964) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 69823216705591) (lf 9298276032309361573990) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705812644005) (lf 82467130441750) (lf 134705812644005) (lf 134705812644005)) (lf 3359023)) (node (node (lf 120409073868947) (lf 1080962874132299828) (lf 120409073868947) (lf 120409073868947)) (node (lf 14027415693) (lf 124805575901216) (lf 14027415693) (lf 14027415693)) (node (lf 1663147) (lf 936857579513495584) (lf 1663147) (lf 1663147)) (lf 3424627)) (node (node (lf 88859811120682653817520134) (lf 1026922976333430842) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106587159) (lf 675616912067182604) (lf 48934106587159) (lf 48934106587159)) (lf 2056439) (lf 1035926879268028468))) (node (node (node (lf 1171591) (lf 1080987064797626464) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 1144050653250650196) (lf 1482805) (lf 1482805)) (node (lf 6376087631) (lf 8191291195521168441358) (lf 6376087631) (lf 6376087631)) (lf 2089213)) (node (node (lf 1543675923) (lf 9298239971626505338924) (lf 1543675923) (lf 1543675923)) (node (lf 15369543875) (lf 1022399588314824718) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 972859988790198294) (lf 135805324288167) (lf 135805324288167)) (lf 3277113)) (node (node (lf 172045) (lf 9372062981116543303732) (lf 172045) (lf 172045)) (node (lf 100949364644899552838074382) (lf 1022408385884373028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941677) (lf 91263223595046) (lf 1941677) (lf 1941677)) (lf 3539325)) (node (node (lf 7046832169) (lf 9298167921729048674362) (lf 7046832169) (lf 7046832169)) (node (lf 135804250415255) (lf 972854491231813644) (lf 135804250415255) (lf 135804250415255)) (lf 8389566517) (lf 125353251864630))) (node (node (node (lf 1384581) (lf 1144039658604183652) (lf 1384581) (lf 1384581)) (node (lf 93696104730989123407855638) (lf 9372081014206750490710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008928926708973774) (lf 81367081943060) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162371)) (node (node (lf 810731505810817156) (lf 9150422825756193669166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5436416071) (lf 1022425976996937748) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 999883785980215322) (lf 62129454227497) (lf 62129454227497)) (lf 3424597)) (node (node (lf 6375858203) (lf 138546787287094) (lf 6375858203) (lf 6375858203)) (node (lf 62127843434569) (lf 124808529051704) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 936857579513495608) (lf 16040911055) (lf 16040911055)) (lf 1026915281966759980)) (node (node (lf 12550791339) (lf 8855401038958056620110) (lf 12550791339) (lf 12550791339)) (node (lf 103971162662587912732344344) (lf 666610813397794830) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 8523800663) (lf 1026922978548154426))) (node (node (node (lf 13624270987) (lf 1144050653720461432) (lf 13624270987) (lf 13624270987)) (node (lf 12550824091) (lf 9371981940512506298464) (lf 12550824091) (lf 12550824091)) (node (lf 15101321433) (lf 972858889278455828) (lf 15101321433) (lf 15101321433)) (lf 3359007)) (node (node (lf 5972893719) (lf 9371954891426951331886) (lf 5972893719) (lf 5972893719)) (node (lf 14564335817) (lf 124804904779802) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 3758489632) (lf 909411) (lf 909411)) (lf 3391845)) (node (node (lf 12013887651) (lf 1144037459110920246) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 639588116121894924) (lf 6107619411) (lf 6107619411)) (lf 16175177937) (lf 1080959577006932014)) (node (node (lf 1433647) (lf 1008923970718318676) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 693632410088325134) (lf 122610245066907) (lf 122610245066907)) (lf 13872496543863466164280) (lf 119855693643860))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 1135024762163740756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1126020317460381850) (lf 8191048001141289992206) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 136905775456473)) (node (node (lf 11610988683) (lf 9371729710346070769708) (lf 11610988683) (lf 11610988683)) (node (lf 2072763) (lf 9372063005305799114848) (lf 2072763) (lf 2072763)) (node (lf 843875) (lf 8191291198819703324692) (lf 843875) (lf 843875)) (lf 3178789)) (node (node (lf 5972959257) (lf 9298276001523035996206) (lf 5972959257) (lf 5972959257)) (node (lf 5302214667) (lf 124804904976410) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 4161208352) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615)) (node (node (lf 88255274414891845003001860) (lf 1135039055815114806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698569875) (lf 6051198665889813790732) (lf 14698569875) (lf 14698569875)) (lf 974947) (lf 1144009971790233646))) (node (node (node (lf 172037) (lf 1135024762768031830) (lf 172037) (lf 172037)) (node (lf 3691421747) (lf 1080989262411497556) (lf 3691421747) (lf 3691421747)) (node (lf 6510338139) (lf 936826793187737614) (lf 6510338139) (lf 6510338139)) (lf 2072813)) (node (node (lf 5435957263) (lf 1116987273641623596) (lf 5435957263) (lf 5435957263)) (node (lf 69823216672815) (lf 9372081032898448162936) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003056068993060733092) (lf 1044917583901622294) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375413)) (node (node (lf 119859250946186) (lf 9371927873127721943092) (lf 119859250946186) (lf 119859250946186)) (node (lf 15906414733) (lf 15234220064) (lf 15906414733) (lf 15906414733)) (node (lf 7584194605) (lf 999913472794427424) (lf 7584194605) (lf 7584194605)) (lf 3408249)) (node (node (lf 1035923583082487942) (lf 1144016568389894202) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 103367511432038939215151174) (lf 693631311650439180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1859795) (lf 1135006071204577332))) (node (node (node (lf 335889) (lf 1135030260326170720) (lf 335889) (lf 335889)) (node (lf 11363716796102272647188) (lf 8486511197877514797142) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8523604047) (lf 7969669061156398088212) (lf 8523604047) (lf 8523604047)) (lf 2089185)) (node (node (lf 12013707411) (lf 810743594062610478) (lf 12013707411) (lf 12013707411)) (node (lf 56630687948871) (lf 124804099604494) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 8191327228716233981974) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473723)) (node (node (lf 2214780943) (lf 1026922976333217846) (lf 2214780943) (lf 2214780943)) (node (lf 122609573945487) (lf 124805710217254) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584210991) (lf 1044926379994841126) (lf 7584210991) (lf 7584210991)) (lf 3473791)) (node (node (lf 1400875) (lf 9298239979323086733370) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571270) (lf 747674508118507532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712114405) (lf 138547391594550))) (node (node (node (lf 1384601) (lf 1135033558861054054) (lf 1384601) (lf 1384601)) (node (lf 11511025036863824265240) (lf 9298194960918998990938) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 972858889278324756) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 5838921751) (lf 1008901980485746734) (lf 5838921751) (lf 5838921751)) (node (lf 7047028805) (lf 124804636344342) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 90163174998048) (lf 132506789404841) (lf 132506789404841)) (lf 3490135)) (node (node (lf 10551960966120767406094) (lf 1144031961552699446) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 15101206735) (lf 1044959921273897028) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762097385646) (lf 7969930297422576746566) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1144008872278605868)) (node (node (lf 1417261) (lf 8855446074954330406990) (lf 1417261) (lf 1417261)) (node (lf 123709622509721) (lf 5682272792713718054926) (lf 123709622509721) (lf 123709622509721)) (lf 17114800375) (lf 1135009369739460666)))) (node (node (node (node (lf 1138823) (lf 131950321729620) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 1035947767908483156) (lf 96218744414351) (lf 96218744414351)) (node (lf 794715) (lf 78069083930638) (lf 794715) (lf 794715)) (lf 1121531563521933528)) (node (node (lf 5301985295) (lf 9371756731943835041836) (lf 5301985295) (lf 5301985295)) (node (lf 1482925) (lf 9298240002412830916708) (lf 1482925) (lf 1482925)) (node (lf 1859747) (lf 693636809745448982) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 14563877013) (lf 1135006070465806388) (lf 14563877013) (lf 14563877013)) (node (lf 1663115) (lf 1022431474957811738) (lf 1663115) (lf 1663115)) (node (lf 1941675) (lf 127550328602656) (lf 1941675) (lf 1941675)) (lf 3375473)) (node (node (lf 8412526037914533249156) (lf 1144052852273938486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734814781461) (lf 666609714825691148) (lf 46734814781461) (lf 46734814781461)) (lf 679987) (lf 927840488345157684))) (node (node (node (lf 1220741) (lf 1008926172358901850) (lf 1220741) (lf 1220741)) (node (lf 3959840787) (lf 1080990361923141716) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701903) (lf 936826793187852302) (lf 69825498701903) (lf 69825498701903)) (lf 14093884496544902398014)) (node (node (lf 3288604689) (lf 8265123224305089069100) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 1130488178260787212) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 82467533226006) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408183)) (node (node (lf 270363) (lf 9371954894725486215220) (lf 270363) (lf 270363)) (node (lf 129756332376204) (lf 124808529051680) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177957) (lf 90163711967268) (lf 16175177957) (lf 16175177957)) (lf 3187075)) (node (node (lf 3288670247) (lf 8855419042361449857082) (lf 3288670247) (lf 3288670247)) (node (lf 122610110882003) (lf 8191048000041778364428) (lf 122610110882003) (lf 122610110882003)) (lf 2007157) (lf 102263507337270))) (node (node (node (lf 79791760605869320014184452) (lf 1035953267547095140) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1098977826827436180) (lf 9371954913417183887446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162959) (lf 693635710233821204) (lf 123710025162959) (lf 123710025162959)) (lf 2072817)) (node (node (lf 14161207443) (lf 1008901980485500974) (lf 14161207443) (lf 14161207443)) (node (lf 7896134315035445444742) (lf 124804502126612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 84666556350490) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 6375612431) (lf 981897974504865846) (lf 6375612431) (lf 6375612431)) (node (lf 8781650092566125297862) (lf 1044959919260631078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 127550328602672) (lf 8523735119) (lf 8523735119)) (lf 810742499852582956)) (node (node (lf 3959808043) (lf 9372080998813587701818) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061472918) (lf 999876089398935564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443547829) (lf 139646903238710))) (node (node (node (lf 1006739467) (lf 1135039056553410672) (lf 1006739467) (lf 1006739467)) (node (lf 1531963) (lf 9372081016405773746266) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 738671706910261268) (lf 53332690018385) (lf 53332690018385)) (lf 3326217)) (node (node (lf 963853893275631750) (lf 1144009971320127534) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512069) (lf 137998776008726) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 972867685371379744) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293529)) (node (node (lf 270361) (lf 1117012562409111606) (lf 270361) (lf 270361)) (node (lf 16175079633) (lf 1022435876628267088) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 8191327260602071187536) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 927837189676056622)) (node (node (lf 11068532857727317475340) (lf 9371981930616901648462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008925627905540248) (lf 675618013189423118) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17114783959) (lf 981897977524863054)))) (node (node (node (node (lf 1204363) (lf 138547525812308) (lf 1204363) (lf 1204363)) (node (lf 130853629149326) (lf 1144034160575987796) (lf 130853629149326) (lf 130853629149326)) (node (lf 8389402709) (lf 972855590743441422) (lf 8389402709) (lf 8389402709)) (lf 1007675)) (node (node (lf 927820697673220230) (lf 1144008871808253996) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 138550948823212) (lf 9372081021903331885156) (lf 138550948823212) (lf 138550948823212)) (node (lf 107598678076773038304280612) (lf 738672804677025814) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391789)) (node (node (lf 745499) (lf 9298086853637220974644) (lf 745499) (lf 745499)) (node (lf 14698504387) (lf 1022439171539320858) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 118753161887776) (lf 1859787) (lf 1859787)) (lf 3482023)) (node (node (lf 56628540203047) (lf 963872580610719802) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704818709) (lf 8191020978444014092300) (lf 5704818709) (lf 5704818709)) (lf 2007267) (lf 1008905281503756340))) (node (node (node (lf 188423) (lf 1135026961925505114) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 1135039055815114836) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 8191246159524894654478) (lf 69825364451415) (lf 69825364451415)) (lf 17114718431)) (node (node (lf 14026940559) (lf 9371954890327439704108) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 124803965452300) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 972859988790149142) (lf 131407277777095) (lf 131407277777095)) (lf 3178809)) (node (node (lf 2214764557) (lf 9298239976024551850036) (lf 2214764557) (lf 2214764557)) (node (lf 44535523106831) (lf 124809468690464) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941733) (lf 1044925280483213348) (lf 1941733) (lf 1941733)) (lf 3416479)) (node (node (lf 3825541157) (lf 8486511182484352008250) (lf 3825541157) (lf 3825541157)) (node (lf 122610110881943) (lf 76969974956044) (lf 122610110881943) (lf 122610110881943)) (lf 8121131061) (lf 117656670355510))) (node (node (node (lf 1646727) (lf 1117018060839911524) (lf 1646727) (lf 1646727)) (node (lf 31339772698647) (lf 9372026971011221946454) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612375) (lf 8191048004439824875540) (lf 140202699612375) (lf 140202699612375)) (lf 2040033)) (node (node (lf 1220629) (lf 1144009971319881774) (lf 1220629) (lf 1220629)) (node (lf 8486466157489704943750) (lf 124804502257684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 999883785980084250) (lf 66528037642343) (lf 66528037642343)) (lf 3244369)) (node (node (lf 6375563287) (lf 125351037141046) (lf 6375563287) (lf 6375563287)) (node (lf 8781650092566125265038) (lf 127558583386160) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194319) (lf 972891874627551280) (lf 16175194319) (lf 16175194319)) (lf 981879285692973100)) (node (node (lf 12550774955) (lf 1135020364117213262) (lf 12550774955) (lf 12550774955)) (node (lf 66526426882133) (lf 5682263785514463297550) (lf 66526426882133) (lf 66526426882133)) (lf 8121147479) (lf 981886982274367546))) (node (node (node (lf 13624254603) (lf 1135043454465704056) (lf 13624254603) (lf 13624254603)) (node (lf 11585104749883086422042) (lf 9371972933313251541088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288929) (lf 8560027921910960783380) (lf 6510288929) (lf 6510288929)) (lf 3277077)) (node (node (lf 1677910037) (lf 9371927869829187059758) (lf 1677910037) (lf 1677910037)) (node (lf 14027399365) (lf 1022435872735952918) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 91263626166304) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3318163)) (node (node (lf 11476967587) (lf 1080987063388209206) (lf 11476967587) (lf 11476967587)) (node (lf 8855446076609906933904) (lf 5460875833932270125068) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074449) (lf 1008901983103090734)) (node (node (lf 15906218149) (lf 9372062995410194464846) (lf 15906218149) (lf 15906218149)) (node (lf 1117015867454455960) (lf 7969669057857863204878) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 66528305946681) (lf 1135020364855738446)))) (node (node (node (node (lf 1597587) (lf 1008923973335646294) (lf 1597587) (lf 1597587)) (node (lf 11215841098488869093392) (lf 1117015860944044116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 738668408375377934) (lf 1826911) (lf 1826911)) (lf 2056379)) (node (node (lf 1187857) (lf 981879282807242796) (lf 1187857) (lf 1187857)) (node (lf 4228341807) (lf 9372063008604333998182) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 82467533094934) (lf 128108474179749) (lf 128108474179749)) (lf 3440943)) (node (node (lf 120409073868939) (lf 1116991671688134708) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624713357) (lf 124805710135328) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023323630321834) (lf 972886377069330464) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506547)) (node (node (lf 127005338427555) (lf 1035930175722389562) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232775721031) (lf 675616913677795340) (lf 52232775721031) (lf 52232775721031)) (lf 2023651) (lf 1080962875541815348))) (node (node (node (lf 1237127) (lf 1117015860944044037) (lf 1237127) (lf 1237127)) (node (lf 31339638579221) (lf 1144052852273938516) (lf 31339638579221) (lf 31339638579221)) (node (lf 8523604059) (lf 8191327224318187470862) (lf 8523604059) (lf 8523604059)) (lf 17114800369)) (node (node (lf 3422724115) (lf 9372026947921477763116) (lf 3422724115) (lf 3422724115)) (node (lf 15369576645) (lf 1130485979371716622) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 999881586957074454) (lf 128108608413863) (lf 128108608413863)) (lf 3309881)) (node (node (lf 2214813719) (lf 9372080995515052818484) (lf 2214813719) (lf 2214813719)) (node (lf 114912858300559) (lf 124805576065060) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1044926379994775590) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 7046897705) (lf 9371954898024021098554) (lf 7046897705) (lf 7046897705)) (node (lf 122609976631495) (lf 999876089398689804) (lf 122609976631495) (lf 122609976631495)) (lf 7852564565) (lf 126452763508790))) (node (node (node (lf 1646725) (lf 1144039658738401380) (lf 1646725) (lf 1646725)) (node (lf 93696104703966975552176150) (lf 8855446081551400173658) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1144037465621479638) (lf 81367618813972) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3416479)) (node (node (lf 83572884127876) (lf 9297996778346138517550) (lf 83572884127876) (lf 83572884127876)) (node (lf 5973286983) (lf 1022431474555158548) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 84666556547098) (lf 132506789404901) (lf 132506789404901)) (lf 3359063)) (node (node (lf 4228046863) (lf 139646433132598) (lf 4228046863) (lf 4228046863)) (node (lf 62128917192783) (lf 127558583386168) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 999907975236206654) (lf 16040911023) (lf 16040911023)) (lf 1080958477495304236)) (node (node (lf 11745452171) (lf 9371909873022863589454) (lf 11745452171) (lf 11745452171)) (node (lf 103972048137830297584074776) (lf 666610814337318926) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523800631) (lf 1080966174076698682))) (node (node (node (lf 11476885643) (lf 1144050653854679160) (lf 11476885643) (lf 11476885643)) (node (lf 12550758555) (lf 9150666047623862812768) (lf 12550758555) (lf 12550758555)) (node (lf 15101321425) (lf 81368021663764) (lf 15101321425) (lf 15101321425)) (lf 3408159)) (node (node (lf 2214797333) (lf 9371972905825460846638) (lf 2214797333) (lf 2214797333)) (node (lf 15638077641) (lf 137999044313114) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 4161142816) (lf 909387) (lf 909387)) (lf 3424613)) (node (node (lf 8338730055520019054755) (lf 1080989262411497526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698602707) (lf 639588117061419020) (lf 14698602707) (lf 14698602707)) (lf 16175145169) (lf 1116988374025961518)) (node (node (lf 26941189349391) (lf 1026938369496236116) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610245001371) (lf 693632411162066958) (lf 122610245001371) (lf 122610245001371)) (lf 13872496543863466033208) (lf 119855827861588))))) (node (node (node (node (node (lf 1138821) (lf 125353251864660) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 1144031961552699476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956382669815962) (lf 738668406630514702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16712114409)) (node (node (lf 11611021453) (lf 7600869300864496861228) (lf 11611021453) (lf 11611021453)) (node (lf 12550840493) (lf 9372081019704308629600) (lf 12550840493) (lf 12550840493)) (node (lf 1876195) (lf 8191327227616722354196) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 5973155865) (lf 9372062977818008420398) (lf 5973155865) (lf 5973155865)) (node (lf 1695947) (lf 124804905025562) (lf 1695947) (lf 1695947)) (node (lf 1958125) (lf 114354578456608) (lf 1958125) (lf 1958125)) (lf 3457383)) (node (node (lf 125906229502117) (lf 1144046255204073526) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933972369477) (lf 6124985642184786214924) (lf 48933972369477) (lf 48933972369477)) (lf 974931) (lf 1144009971319816199))) (node (node (node (lf 303109) (lf 1135024762902249558) (lf 303109) (lf 303109)) (node (lf 3959857203) (lf 1117018059967332436) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001999) (lf 999877188910448654) (lf 53332690001999) (lf 53332690001999)) (lf 2089087)) (node (node (lf 2214731789) (lf 1135001672419541036) (lf 2214731789) (lf 2214731789)) (node (lf 8523341879) (lf 1022398488668962828) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 738672806421889046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797)) (node (node (lf 981886983751221386) (lf 8855446060660679245876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 129756332376260) (lf 16844832800) (lf 129756332376260) (lf 129756332376260)) (node (lf 8389501029) (lf 999917870841004064) (lf 8389501029) (lf 8389501029)) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 8043744288718243676218) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151126) (lf 693631312187310092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1859763) (lf 1144013270325116980))) (node (node (node (lf 598033) (lf 1135030260460388448) (lf 598033) (lf 598033)) (node (lf 12148170917) (lf 8855446079352376918102) (lf 12148170917) (lf 12148170917)) (node (lf 123710025195735) (lf 8191029990041315360788) (lf 123710025195735) (lf 123710025195735)) (lf 16980582641)) (node (node (lf 14161191059) (lf 6862999539014284247086) (lf 14161191059) (lf 14161191059)) (node (lf 127007486173379) (lf 1130525561790906382) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076843046387410583718) (lf 738675003700281370) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 4228128791) (lf 1116994970222805046) (lf 4228128791) (lf 4228128791)) (node (lf 122609439695047) (lf 124805710282790) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 936839987327385638) (lf 8523735143) (lf 8523735143)) (lf 3506559)) (node (node (lf 3154485291) (lf 9372026955618059157562) (lf 3154485291) (lf 3154485291)) (node (lf 8191327264458147414166) (lf 76969975087116) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712114357) (lf 138546787041287))) (node (node (node (lf 1646745) (lf 1135033558995271782) (lf 1646745) (lf 1646745)) (node (lf 94300641405253634983526424) (lf 9298239996915272777818) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510338137) (lf 999880487445200916) (lf 6510338137) (lf 6510338137)) (lf 3227913)) (node (node (lf 84023517546404981246148614) (lf 1026916379263664174) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973352521) (lf 137998775877654) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 90164114522144) (lf 136904835915945) (lf 136904835915945)) (lf 3539287)) (node (node (lf 10551960982613844508694) (lf 1008926169741606966) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 16174948559) (lf 1022435875957178438) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 8560226107782356140102) (lf 1974385) (lf 1974385)) (lf 810743599364210734)) (node (node (lf 26941055082509) (lf 9150593980134220103758) (lf 26941055082509) (lf 26941055082509)) (node (lf 136903762043081) (lf 675618011578810382) (lf 136903762043081) (lf 136903762043081)) (lf 16712130791) (lf 1144016568860000314)))) (node (node (node (node (lf 1204359) (lf 131950455947348) (lf 1204359) (lf 1204359)) (node (lf 96218677297294) (lf 1080983764853276756) (lf 96218677297294) (lf 96218677297294)) (node (lf 8389353557) (lf 78069486583822) (lf 8389353557) (lf 8389353557)) (lf 1024123)) (node (node (lf 81605370723237347941498886) (lf 94563637575724) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2072757) (lf 9372026978707803340900) (lf 2072757) (lf 2072757)) (node (lf 1876069) (lf 693636810148102166) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 118757524684948) (lf 1144013269854765108) (lf 118757524684948) (lf 118757524684948)) (node (lf 13893198019) (lf 1130517866014703642) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 107756703432736) (lf 1958115) (lf 1958115)) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 927843783457488954) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973385285) (lf 7305577262904345001996) (lf 5973385285) (lf 5973385285)) (lf 111830139851395718072385586) (lf 98964972666932))) (node (node (node (lf 1351813) (lf 1080983766262743130) (lf 1351813) (lf 1351813)) (node (lf 12550840499) (lf 1117019159478976596) (lf 12550840499) (lf 12550840499)) (node (lf 6510338127) (lf 972855590743687182) (lf 6510338127) (lf 6510338127)) (lf 14093884496544365527102)) (node (node (lf 5436088337) (lf 9298140892434703007788) (lf 5436088337) (lf 5436088337)) (node (lf 14161584323) (lf 124803965255692) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 999881586956959766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567)) (node (node (lf 1812111373) (lf 9371972909123995729972) (lf 1812111373) (lf 1812111373)) (node (lf 129755929673868) (lf 138002668584992) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974509) (lf 90164114620452) (lf 1974509) (lf 1974509)) (lf 3219847)) (node (node (lf 3825541159) (lf 9150566947541339553850) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748167) (lf 738667307118886924) (lf 119311441748167) (lf 119311441748167)) (lf 8389599349) (lf 113258757996598))) (node (node (node (lf 1187975) (lf 1035953267681312868) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 9298185951520720978006) (lf 34638441930791) (lf 34638441930791)) (node (lf 140202833862871) (lf 693635710636474388) (lf 140202833862871) (lf 140202833862871)) (lf 2072801)) (node (node (lf 12013756563) (lf 1035923578652377134) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 1022407285298987028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 891797393312579610) (lf 66527500755045) (lf 66527500755045)) (lf 3178821)) (node (node (lf 6375858209) (lf 1026933971449659446) (lf 6375858209) (lf 6375858209)) (node (lf 8191291231262545068174) (lf 15234170928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735087) (lf 118753161887792) (lf 8523735087) (lf 8523735087)) (lf 94566925910060)) (node (node (lf 3154468875) (lf 981897974504915022) (lf 3154468875) (lf 3154468875)) (node (lf 9076798001593970114710) (lf 8191291194421656813580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135043461982748852) (lf 139646432886791))) (node (node (node (lf 9597722763) (lf 1144046255673950320) (lf 9597722763) (lf 9597722763)) (node (lf 11585104751532957909034) (lf 8486529217773582450784) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 7231862348601457147924) (lf 53332690018337) (lf 53332690018337)) (lf 3195149)) (node (node (lf 117657945956486) (lf 9371909855430677545006) (lf 117657945956486) (lf 117657945956486)) (node (lf 14027399367) (lf 124804636540950) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 999889283538255904) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391835)) (node (node (lf 794657) (lf 1135026961187029046) (lf 794657) (lf 794657)) (node (lf 15101206673) (lf 1044959922079203408) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992432) (lf 8560262142076933308496) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666437783598)) (node (node (lf 11611234469) (lf 9298239990318203011150) (lf 11611234469) (lf 11611234469)) (node (lf 1117015867454570648) (lf 675618013592076302) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16577781975) (lf 1008919575289135182)))) (node (node (node (node (lf 1335435) (lf 139646903238740) (lf 1335435) (lf 1335435)) (node (lf 130853629116558) (lf 1026943867054456916) (lf 130853629116558) (lf 130853629116558)) (node (lf 794709) (lf 999877188910317582) (lf 794709) (lf 794709)) (lf 2072827)) (node (node (lf 7600842263877932630150) (lf 837764094328520748) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638576148527) (lf 9298240003512342544486) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 747680004065984534) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457325)) (node (node (lf 6107389979) (lf 981883680853753908) (lf 6107389979) (lf 6107389979)) (node (lf 14698504331) (lf 1130525562596212762) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 122052099424288) (lf 1859755) (lf 1859755)) (lf 3359091)) (node (node (lf 88858040197222780681601030) (lf 981886979388637242) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974708232082422267924) (lf 8559955859918876213260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007251) (lf 1008905281637974068))) (node (node (node (lf 319495) (lf 1144034161180262490) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 1144046255204073556) (lf 12550824083) (lf 12550824083)) (node (lf 6376087639) (lf 8560181040999756775438) (lf 6376087639) (lf 6376087639)) (lf 1148555360443678942)) (node (node (lf 14026940557) (lf 9371972904725949218860) (lf 14026940557) (lf 14026940557)) (node (lf 55531042054213) (lf 1022424876948422668) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 1044917583901818902) (lf 131407277777063) (lf 131407277777063)) (lf 3211577)) (node (node (lf 270357) (lf 9372026952319524274228) (lf 270357) (lf 270357)) (node (lf 100949364644900102929465358) (lf 138003608223776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 972867685371592740) (lf 15906676909) (lf 15906676909)) (lf 3441021)) (node (node (lf 7046766629) (lf 8855446063959214129210) (lf 7046766629) (lf 7046766629)) (node (lf 135804250415303) (lf 891789696731185164) (lf 135804250415303) (lf 135804250415303)) (lf 8389566565) (lf 119855693643830))) (node (node (node (lf 1187973) (lf 1135032459349426276) (lf 1187973) (lf 1187973)) (node (lf 34638307581975) (lf 9298276023513268551766) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612367) (lf 8559982885914686996500) (lf 140202699612367) (lf 140202699612367)) (lf 1974497)) (node (node (lf 5704687637) (lf 837765193840148526) (lf 5704687637) (lf 5704687637)) (node (lf 1646665) (lf 124804502372372) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 1044919782924877850) (lf 66527500755017) (lf 66527500755017)) (lf 3293521)) (node (node (lf 4228079631) (lf 131948912214070) (lf 4228079631) (lf 4228079631)) (node (lf 8781650092016033906830) (lf 15234220088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 114354578505784) (lf 16175194287) (lf 16175194287)) (lf 1008900883457245228)) (node (node (lf 11611234443) (lf 8043744299713359953998) (lf 11611234443) (lf 11611234443)) (node (lf 66526963769431) (lf 666610812324053006) (lf 66526963769431) (lf 66526963769431)) (lf 8121147447) (lf 1008908580038639674))) (node (node (node (lf 10403045515) (lf 1135043453861691399) (lf 10403045515) (lf 10403045515)) (node (lf 94905178124557991190806554) (lf 9150621011627589025888) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510223393) (lf 747678906165018644) (lf 6510223393) (lf 6510223393)) (lf 3162391)) (node (node (lf 2214797335) (lf 9150593962542034059310) (lf 2214797335) (lf 2214797335)) (node (lf 14564270277) (lf 1022439171270885398) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 936839987327189024) (lf 909421) (lf 909421)) (lf 3514795)) (node (node (lf 12013838499) (lf 1117015860944044086) (lf 12013838499) (lf 12013838499)) (node (lf 5839167571) (lf 639588115048153100) (lf 5839167571) (lf 5839167571)) (lf 16175194321) (lf 1026916381478387758)) (node (node (lf 15906218125) (lf 9372081009808703979598) (lf 15906218125) (lf 15906218125)) (node (lf 1794139) (lf 8191029986742780477454) (lf 1794139) (lf 1794139)) (lf 66527500640313) (lf 1144027564110495822)))) (node (node (node (node (lf 1597603) (lf 1080981567239487574) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795094032) (lf 1135030259721961556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690034775) (lf 7305649321597894688782) (lf 53332690034775) (lf 53332690034775)) (lf 2072701)) (node (node (lf 1140973581) (lf 1008900880974118956) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705583) (lf 9372081023002843512934) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 936831191234117654) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327)) (node (node (lf 102264984453258) (lf 1135006070466052148) (lf 102264984453258) (lf 102264984453258)) (node (lf 15906513093) (lf 15234105376) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 999907975236206624) (lf 1941613) (lf 1941613)) (lf 3539315)) (node (node (lf 783718705347707014) (lf 1080966172667183162) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232775720983) (lf 675616914080448524) (lf 52232775720983) (lf 52232775720983)) (lf 2023635) (lf 1116991672560844852))) (node (node (node (lf 1368199) (lf 1117015861816655968) (lf 1368199) (lf 1368199)) (node (lf 31339638464533) (lf 8265123247394833252438) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825364418639) (lf 675621310113693716) (lf 69825364418639) (lf 69825364418639)) (lf 17114800353)) (node (node (lf 1812127763) (lf 9298276000423524368428) (lf 1812127763) (lf 1812127763)) (node (lf 1026930679425286276) (lf 1130488178395004942) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 1044917583901868054) (lf 135805189808295) (lf 135805189808295)) (lf 3359035)) (node (node (lf 2214813711) (lf 102260219002934) (lf 2214813711) (lf 2214813711)) (node (lf 122609573945543) (lf 124805576114212) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 91263626313766) (lf 7584211047) (lf 7584211047)) (lf 3383707)) (node (node (lf 11342766245) (lf 9298185936127558189114) (lf 11342766245) (lf 11342766245)) (node (lf 122609976631447) (lf 1044912086343483404) (lf 122609976631447) (lf 122609976631447)) (lf 7852564533) (lf 131950321729590))) (node (node (node (lf 1253521) (lf 1080990363332509798) (lf 1253521) (lf 1253521)) (node (lf 93696104730988573316399126) (lf 9150593986731289870426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1144037465621479630) (lf 81368021467156) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3514795)) (node (node (lf 810731505810817156) (lf 9371783754641110941742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7047028807) (lf 1022435872601735188) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 936833390257618970) (lf 136904835916005) (lf 136904835916005)) (lf 3408215)) (node (node (lf 6375530511) (lf 981902372551442486) (lf 6375530511) (lf 6375530511)) (node (lf 62128917192777) (lf 118753900298302) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 972891874627551294) (lf 17114718415) (lf 17114718415)) (lf 1116987274514333740)) (node (node (lf 12550758563) (lf 8265123242996786741326) (lf 12550758563) (lf 12550758563)) (node (lf 103972048137830297449857048) (lf 7305577264003856629774) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 7986798679) (lf 1116994971095728186))) (node (node (node (lf 13624369291) (lf 1144052852743716988) (lf 13624369291) (lf 13624369291)) (node (lf 1126002723126591642) (lf 9298240000213807661152) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272273) (lf 972858889278521364) (lf 15101272273) (lf 15101272273)) (lf 3440927)) (node (node (lf 3825410069) (lf 9371981913024715604014) (lf 3825410069) (lf 3825410069)) (node (lf 15638143177) (lf 1022407285701640218) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 114354578391072) (lf 909355) (lf 909355)) (lf 3457381)) (node (node (lf 1351717) (lf 1135032458745249846) (lf 1351717) (lf 1351717)) (node (lf 14430134467) (lf 7969633027961332547596) (lf 14430134467) (lf 14430134467)) (lf 1085498367919587536) (lf 1135002772535476270)) (node (node (lf 34637904994343) (lf 1035945568885194836) (lf 34637904994343) (lf 34637904994343)) (node (lf 1126021967331868874) (lf 693632411698937870) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 113643491687329514818043960) (lf 123151745449989))))))
set_option maxRecDepth 524288 in
private def p21453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69601f81a4831700bc0c544038c36100a13fc61d04fd101e30d840687ff186c1ff44058c3610120bec48d02f90ace24582b281c300b407040dd805a037204bc03b012d026e01d809a899312242644d97805a365a076c03d01d903c601e80f081df00f4077409980760262049c03b0125025601d809481bf00b406f40eb807a03aa071c02d01c5128624384a0894b121c25244c78912131a262c4890989130e24484c2898312242604189805e06220c8c02f03210636017818c831f00bc0c742bf80620afa6bfc60f1afd128e24384a2894f121c253433d80760cf224fc52d093d1bc630d8e028cb700fc37840058cb6001203dc09300f201ec28e437f86fe0e040104e358a8e12ba19ec0b5067a38ce03d80949c6300ec01f82129b7b153c222808d1b3236f410541e98a5206040f44e2f886210f45304d0b8aaa0c1c1a94b95826e04e45ca4cef99de319c11f8d0a9c5b318c5eb833518c138ae5da8e298276317a641cc8517c60cd46414e279a22303c19a8d129c4b003400781208cc3183c3304e238836205a710cd710df1387e6cf82109b7f0a7c14b87cc9aef1d3c3a582970ea12b9e242854b0bc22b9a5e1c41b0f612b8e14f8ae295cf06542574ae38a9e1b4e30786d28d3b1a741024ac78b6e149c310c60f0c412b0e0ea81f88d2f1c5434b4abf805600c41b68330957b10643dc49d7839a35da39ec02d005600bc4eb46d38c4236fc39e46bf8e2a1b4a330c6610d7d278e016802f0499277e30a81cd052e09ba4ebcc6d19ce04d45e1472f8d3e1b12390cc0d047e2f5a34dc73f0d351c660d58b4c89d3154c261449f890e1714274849e8dff1c5437f44ad8a8e12b2333c7210cce0132332c04d0cca060a37ec5b70a4e120c126817f092a188437e87290e6d19de33b8ac7157e0f0c09e8abc8cef051409f8ae307862c5a339cb3715fa2b0c1e1815115cd10d6396867688671cd438c858e88470e843f544218e5e19ca20fc433083e108421189dc886710d44f58433149910d621a843913b110fe4ef843f147d109e521842713c510a6214842d13ad387608580ea9c371ae4350437386e601aa709c2a511b925264a48e1313191abe39486ae9c3316fc38dc7290e36163a353c7350d4d385e14b898c8cdf1cbc3374e158536384e14f88d28ccb1a1c33246e99af61ab21efc3df0cd3013433486ea8dab1ba439086d48d131c84344412590b621740354123824a00540914e118aae0852364c2730d920fe2707c61b0abe0c4431b859f07fd1b2636486cd0de5383630a829b1bd138062f18e008dc31ca43704e0b8d9a1b22383c7150e0d0cde30a829b066d382630a8229053209ba39ec73d0d7e18ae308862b0b1209ba703cd910e61376630e85610a3a0ff418b83151bb209fa6e3c4851b8d38162ec85470c51376611a8dd89c0714542d284049c03039412f4dff858a12b26fec12d026e313a6fdc36706a137e618383269bef0be403544ed8cd201320f0c61d0a36077c0f084ec8d731c8435c46bd8dea1af26fac37b074d1c262a086288a0b1c242824df38a620c4e18883129bb718742d48235046e376c2034df187060082200c61d080216a413f47338b72247232ec65d0e65198633087310c4137be0ed851c8c5f18443174ded8a9a18ba6f5c08d186137a62ee862c9bcf032409043ef819203c21f5c3eb00ce0fba1e6c61d0c6d0f1e1e6859f078d37962a786110bba0a9431543138aaa1472187c313061e00826e0c3111b81378e30885d90a8e18aa259c485096537860e081bf09411bc6244848d0341197e32f86f09bbf1cd43774ddd862e376e18a802086130c3418480209bb308dc01049399252193c49c4dd7899a12ba6eac48b091a00826e9c5db087e18a2699c1bd036e34ca6d7c53b1b5d37462a08dcf8c2218aa6e6c5350a39372e24385c90a6612826e4c1db04291c166df873c8d3b1a7439487049b8f0b142594dc58e0e1c543714337845209ba0fec4f90a0615c40fe83369b8707341148276874b0ddc1d24dc186fa0ffa314c6110c5136fe39f87308d3f1c5434f4dbd8d3e1c543a24dbb833e15740d14db9807e067c2ae8da09b6f09a402686bb0cd31c2c3344d1d855a0b3a063c02f037e05cc0c640c5818e03142d543ad875a0ecc2d54d1b9a36347416d8d229a370b741738d1a9b6b05cc0c542b180820ac418382cc9b67344416f8d189b6314d429784ee85ab0b541a382d305a20cfc1568326868f0bb4177832685ab0d1c16a4daf8c3a075428e4dad8ab60c1c28e40db8186036a6d5c3fd0a3936a60e8853b1b4f0c2c28e43c180c6018402781a3003e0b421dec3c1077a16aa6d2c04105e601aa6d1c1f3011300ac04446878e5e1a1a6cfc03f1b3d36860df803f02e6068a6cfc1a3001601aa6cec27702d61b0636087350cf9366e14e808d02d1366630885dd054e18c26cbc0c101c1360e30d84491b05365630882a11b1235f43184d9380be0fb26c8c73f0d7d363e30882290bba09dc6be862a9b1b121c24f4d8b8c360c2c2024d898c220a8408981c904e5361e08c82769b0b03940b34d798c3635e26c1c31107fd360630d837d08a60c442034d7f8b7614ac3104d7d8e8235ee39a86c09af30df4188845307fd35de113826e9aeb0be42794d73845209d26b8c73f0e7913b62028383070a008216ac2b105a913ae275806909d9) (ReplayFast.packedGroup 6 0xd94247849d09320b341678ce7095217bc25e8cf502e2083462f8109018a3274682825503361a3c343818504760382106c0491a2a0b8c68782e71a260c8409d8bb48093012c16b810b021a32746828c5f009208342ba8d1305b60b841748d111a1e346456182c7097a12a467a8255057e123c24e8ce7047e05c40c2819b0d1a1a122bac47f021a15d4024860b07d519c61568ac309be0afa2bacd1905ca05ec68744e38cde19c2106c04905ae083468985751a1e0b9416c8d191a220b4c02f84e308fe0dd2271c36d09c60faa2bac049041a344c086817a841b0b5c16d82e11a22394c6874049821a3b3c68780491a2605ee1908e2a809301241838ecf1a1e0fa40858c9d00a2016403282d7164a2c9c16d82e91a2234641d783b707620ab41658d171d9636c427985ab0aaa342c28e807902f60084067817982aa3332024cecf1a1e0e640858c9d021a317c05d8d050092012c16b81791a260b6c1748d111a320ab468e82bf097a123c24e8cf519ce09540b8823f01ce0614345867882f33b3c68783e50216017c03282d706320dd42be8db3076e0ec41568d1d0aea154c26181791a2e32740cf820d1da3057c6074ecf87ca0fa402f806505ae0b9416c82e11a3234446898ecf0afa0dd2767c2cb06ce13ca047c06d011d3b3668982e11a1d15d616b8b25164e0dd4297851d0aea154c1678db29d97126415f4ec982662ed2763c06f01660252315cd711b2218aa2c2c5850b163b166e78ec39afa09ba6fbc0311bed2b46012802715a13b0633687229d7f028c0508cfe9d7b02bc0528c0a98df0094014802718dd2dbe1738b6e96972d9c5a584ab16e53aee54284cf14e93ae629585b90c413ade1bf83c895870bb45614eb582e2060a759c03100560caa396c1950e593ac608680e29d5f156c28e4ead80e20482755c07702413aa60a88c0e9d4f035c1214ea586ee39ea751c1db04fd3a862e8862c9d3f0f5c1e98a329d23032407646f3844a096a32fc6f30cbe382c3a38e909d3b156c2f782cb09813a6e0c085bf09293a6615387009d2f089438d4e958a0609da749c2a90c593a46150862f0c5a13fc2c482768e4f0a740e687269d1f074410a4e8d83a21472745c3bd06a13a2613d85aa9bd738fc6f54e87832a3802187c30f0a391b5e35186d69d0b17bc2d54e5d8ab63972741c5cd1b1939562e28e549d0301bc0104e7f8ac218da73cc5471cf21d0c6cc4e7d8a9a366273dc0e507aa0e9a103c2a3040d061e0c384a09cf312142f0871a9cef132c2614207811a15441034e7584523802739c06900ca0fd26fac0e50bc637d2738c10b01dd39be183845a9cdb132c2504e6b822609c2734c47f1cd233166628145187939a623f8d2683eb07d428e4e6780be0fd2732c535057d395e732864f1cae2612732c975082e255a117c22f0b55398e03c809a9cc301cc0444e5f86160ffa72ac5e71ca93976165834c9cab137c26084c70a0e15746f08e55033d396e38286209cb31574260417782ee062272bc41b12ad39560b984a09ca70ab41664e518c42381c1384e4f8dca1c5a726c5590bd6132426081c109e9392e0e0819e8d970ae4365804c8dbb1b743914e358a6638d2724c0770125391e32e87249c8b085410b81d90345390e351866a9c83333c1d08cd2847308e400b811e9c7f01dc04d4e3d818a037a71dc0ad1c7319ac351821e9c6b17246c64dff80ee02526f6c0c9023d37a61b283070699376606480ea9b8716cc1ec85f89b7b19ac35182209b3b0f1c1e2838101d5363e223837d07fd361e1eb85f89ae7073413b434f8a220d3a561c2ad05a1275e0818db68cc70014331473f87aa17e237ec60f0df91cd60ed8dd88d93185436441fd8aa207f233bc6151b3901ee01d807a8ce719dc339472d854636f2394c5df1bfd0b5602082d48e4f18546c3471f8536363a38ec4851c691c5630a89d6895b121425647138a622b0a385c2971b851c063088de88963121425842738c2a09ca249c4830925061601381848307009c0c142b980520ae2041c0230105039e01a80e681b3009406c408f8066023a0ccc0370331066e01b819a832f00dc0cb46fb8c2a35ca316c6110c5912be24284ae8d2b1cd434a46f78e6a1bea336c73f0cd91b7639f87008d9b1cfc36e467b8e7e19ea348c70b0d211ace36686b28d571b3435546998d9a1a62341c6cd0d051b9637b86e48d031bdc34045058e2a141237ac7150e251b6e39487268d531ca435446d18e521b6a365c6cb0da11b6636586d88d471bd435146938dea1a4a345c6f50d15001639680048d1b1cb4346458f8e3e163a38bc71d0b1d19b638b858e809b19b4026466b8cd60132331c6630099375e29f84851bad1bbe21e82a1023209c42c6861104e6140c2c484ff0c261d0439a86ef07f118c63088dec84df185413742778c2a09da138c61504e109d630a82748c27184431843f98c260fe224ac4830929125e24184969c6700ec7194e1d807a387271bc5c713c513a624484e89a170d9c6854abf8a5e2afa6e0c61b1b81383e0e88e109c07115c7074db9837e36e26ddc03f1b7537862438de09a3b010468e43ef807a0fba6e9c54d1ba536d60df8db481b700b406d4da380e2368a0cfc03f033d068601f81a0834700fc0d141a7807e069a168c04105a10b3e02082ce859b010416642d380820b4a31bc6190c6d)) (q (ReplayFast.packedGroup 6 0x13d2791c4bd03453c8617c82be9e3f17b422c8f109e3b0024007806a9e37001c006806a9e33031406e4f1588661c0c25946cb80720aac365407380e601d428e4eb7876a3c520dfc1bf1d6d3c5e03280ee9e2b042c7484f1381660222788c55f0c6d3c3e2d786209dfb06bc77e418585f2061224dc49b018d3c3633586bd04c903361df80cd01d90d261a48e329b27018c6c94f0b88ba118418884049e130dd4297832e9e0f0e8457c4f0580ee3752781c56b1659288e26a8a229dfb093c13247199dfa1c645a14f01820a03f456f4eff816601bc04941098212030406e4efd836e06c459d466582e2199277dc06f012d3be677c8b55035a2d3277cc1bb03622d12564cadb07422b2258ac12d162928be51384cd145d3bde06180e09deb036c0288ed69de736443524ef189222ca2777c039006a2bca776c487091227fc26789fc9dd716742d2848909160f2c1e4833f059d3b8e7748ee316613ba623b847516d90636243848d03860632773cb2907262cc2772c25515c93b8e2398b2c9daf00b476b4ee196862b8411f8b5c9dbf1d046bd82709dbb121c244805500a613ba76dcb39025a04dc76c8b1915c2014406d4aa7826e04e45534e8d9db62abc096813715563a345534edb827204cc09d8afb1d1a2b3276cc12d1db1390e721821c96e3031c10849d9888a276221fc627083e10fa5b4cb23163608fc5664af796d22dc41d08af69db32c6409b813915c22ae476bc0c300e2375276ac4870912019c03284ee9da715042e88dce830f17340c346698cd20f6a768c5070a1a0852767c0c71d6e14dc6c64ecd855a0afa765c0c1021203b275bc1730311392e2648e4b09813abe25381c31b193a3608680da89cf16c42734e5d8616100a6c2c5a91b0938a62ee8dce9bef0c1c1b38e5c9bb7396c3144729890a1ca26e0c5a907f6078413f4db385963a7468783cf099238740e08db18036067a6d6c4550c6d36960728ca2879b157c1e64d85880e0c5c6ed4d1186fa0f12687c2cb0bde0f12685c4d90bf123862448dac91670ad424948ad9c161d246e74725888e397a37bc4e50bf11a9e35387248d1f373c27f826e87131aa436d871b04860e242fe468d8db61c42345c5ef098108f611e866c8ce30724137466f86ca37e2331c2a71b09181620c85230836239431085af0caa23a2271c4e30e8915d626c849509ca17ea273c4d90925139637b872489c71bd42b744e18b7618820c3c537030d127624e84e1113a102c45344e188121054457449d913e22b420788b281d3006c00a80e91d6d0ee611f8182876f0b4416682b11d5d0ebe06680cb0b550da603780b301123b1c04981cf860e158c0e743318aba0842194c3310a160ca21aac68d032e07ec049434f8a1a146c19643238b9a129a18fc34f06a90c662ac8636841b02dc1ba42098a0e144419641cf8a763a320e5c06900c20dd20bcc0c91c39023e174856b040a08240e581cf014a198a041c31b06461472025c1b5004e00d407c84ec8093012468882db1a26020c5da82d9063101260258d15076e0ee41d783b106d20b5c0248083176a0c7c1068b25164e023c68982e11a1e0ab47658d1d0b56370424e8c9d02f2345a24ec0cf00e209ec093408f8092012c68a82d7011e020c5da831f0096182c68a43b781062ed418f804b1a2a012416b860b07e10da60418bb5063e00ac0258d1500920b5c1b483f10ce2139c6878da505c202dc689436981062ed41b4831f05ae01240258d1500560ec41dc82c9076e369427082bf1a1e0b8423f8d12876f327468b80b31da10da618f802b0096345402482d707ea0fb426f84e70592369415f80b71d990c7e68c82e905ca344c18cc3211a1d0b1e06785aa841b18141db83f0833706fc0cf4185893a13d2047c47f07e9020e714804901ba030c0998ccc80db030c06e404b85ce344c02580b7176a02d46078cfd00c20b8c68782dd1a220ab41758d1905ae2c945938319063e0da416784a9096a12f428e8cf500da08340b88ce7093a0afa036c1e503ce339c24e81750315012e0418c9d05c6343c16e8d11055a01041738d1305d6346402482d7164a2c9c6fb81c1038633d46738d0519fa05c412a832106320c7c5da81e70096303c1a082cf096a0b1c28e404b808e012c100806d0336065a041c2dd1a2201041718d0f05ce344c1758d190092011c16b81851a3a0ccc1a08c0f06420da45da8df700da07040e18cf519ce33f410081e7011e138c041418585ce344c16e8d1105d6346425484b5097a33d40c2836506de0b7468882e31a1e01041738d1305d634640248b25164e37dc0e1832106320c7c6738cfd176a14740b881e7041a303c163c07901290836023804b040201b40cc819b810619bc347418585ba34441758d1905ae0b9c68982e31a1e0ab40c28d1708ce0104024819b041a37dc27082be841b0b9c1b48d1283370b7468882eb1a3212e425a82d705ce344c1718d0f055a061431b84bd19ea345c0208049033602d4607821719fa0804470844511f5066e6fb84e506e9061619f83c3059905ee0af8c9c809305ec64e8185009234541718d0f05ba344415682e71a260bac68c805f05ae0afc0cd833f06823b4468b419b859e13741ba417b809234541718d0f05ce344c084817a830b012468a82e31a1e0b7468882ad05ce344c1758d1900960b5c5928b27057e) (q (ReplayFast.packedGroup 6 0x3fbe22b8f109b5b17b46d6422d99fa32b40a28c228457153c1b94005845a08ac0028685030528fe2218a3e9fdb0de42c7c6110b1d3fae2a78dce9e131bc478484049d773aec53d4fcf86ce3f3c7cf49d9888627627f4c5410a460dca7dcc4d909ce0e3c2fc468f8c36155c6d445858d8616122c7c5010b1e1c6c70585858e861a3a280c5010b09197e08c865f1f7137be2ab8dee8b0f155c2c34a619e6629827f3c6190ac237ba7f2c11d023637527f1cf4f1f653f8630c85611b513a5e4888e9712853f7e13e851c9f6b13742bf4f0987060e147da851c9d670174018802b00ae3c247594f9f8a5e0d9c7cf4fdd86ce0c1c1954e6d82fe17247364fdb83263f026aac4771aa93f662ac84c09faf1754760873e9fab00c401784a69fa714bc7e8c30b06593f3e76683509bbb377428a85aa9bbb08c46ee4fcd81ae1e9a6c6c4cb056a36327e5c8b7099a22e27e4c5510a090e1e2fc838709cd3f1e01f804109913f162f6844f1cfd3f0e2eb822507113f0629f84d50ba612ba7dfc53709453ef626a85d30bf53eee29a84a29f73046421d4fb7818a03827dac1dd03b200827d9c2c7023d3ec62d986a90db6090c1c885fc9f5f0df42d5473f8b661cfa7c6c5b31f193eb600a80dc8e7f175439f4fab80ce019427a4e778d3e1bd4102856f032639da7d4c5590bd6130a7d3c50104ed0e262d9838888a311447884f91860e3e427d2c19d02f93e8e00c801d023d3e860a68c229f3f0c1c1964da78a5e369a74bc5d71d2d3e761ea8a5a9f37340c664815519313e66650815f18293e5e61f8c6702be2f5a7cac13d196110ee1bc843b06060fe27c9c14d17d53e461b28352864b136454d431d863a0c9428e45758a4215d27c7c5070a220c9a625cc4b026e3e3a36cc4df0bce130a026c04d0db20d82797c5c509be3cba7c7cc4b02623322715ce2b026e04e45c64c4b989604b462d4f8d8baa0f542fe4f8b821a037a164c041059200827c4c0b71e713e1e2668a9e9f0b084410785631bfd100e26a8a8a8803100428d84029f0716a413d84049be3187413f85ab058e04746f844a1837e12ec2504f819c3a0f3a34cc2350d3209fa757c4f3094101a6757806905f206242504f158a4a07aa6f0cde10e2f12846ba84a68dcb178c24282c51e2a1c5c12b86e507553abe2538eaf031112ce38384b29eff065412c82051efb1a7c3584f7b899615ba7bcc5270b6e12526eec5a9046637742034f7787060c541ff4daf861636ba7bac6211c0e38227b7cd7b04ed1a760ca869d1edd138e2a085211da6136427146c9899e2b9a2c3c1d10a62147227ec43d023218bc31684ff09fa161c3644f7385e60b32382c6210e0a3a627b8c5bf09b23daa0b4c54f088a02340b486128e4b0df43924699802e006c09044e58a5216fc26c8f6b09ca3a6a0f4c1c7043235fc0f486990e750dce72d8dce86e30dc41b9471589c2381c38a4f6f899a2b9a7b6c2271cd519c61138670944713645114f6b84c6175c2fd4f15890a3c5227cc52309f11b2e16c86ca9cf7178c73d4e6988fa39a273cc6111cf122b62ee88ac9bb717446ed4d9988863662331c4430cc503a602c80e88b0b13ec2c24ea58bc63a927b2c2291ed53d7e2ac8f649c5315047144f5b8bda3d7a05fc0fb017d0ee60da83b89e470434036418583860612789c1c11e453ad60d58eb489cf148427347298a921ca275fc0a51d7d3af60588ebc9cfb111473e471d8bb21c72256c5d909591c2e30a870a9df702cc7ad4ecd80de3c4a176c2ed1d99394e0598efa863317ac18c4db985da394a0b9c1731b7134761768d1c9b6b00bc6da48ad853622b419b4f6b83920a6c1374f658bd6392a7a5c2331e9513e672d8e28830f061c44f852b0a4a13e20c3c291143e148c50d8f670522287c2918a1b030e0a0c4cc8f651ed613dc2ee89529ed70a7c4728f698aae07441084f658452254a27cca1b0c9a287a0c3cf69144213e450f864b143a254c7b281869ed313e431d8a1e89f3148c50d84f91ecf190c51044f99ece254a27bc4f709f23b127b3c52314363d940c386531439061e4a985dd09ee373c0c989530e8a1d0c38386af030e2464112826304b1061e0c984f7051e287c29185270a56286c50b889f030e132c26e84af14313d9614d89990506227c142852b143d3d8e04685510552111430987450d3e1afc105850306753d8617f83f49ebf156418c83c309913d76185859f08090cfe79782be85a70bbc19f82d2817f0e8405f80e69eb701bc7638f598ac6024a741c1891d06062a7abc0b5068a37fa7aac56306a13d4e298857e9ea317a41e74f4f80fe01f428e4f4d9bc2068a7a5c2310041066e0b9819a9e93155418386e98a5e147212fc22904be1ba4137422f8c3a08ba10bc2ef059d083e10b8513041d3d1e201840506fa11827a2c2a9011a2f726ccc6630d061d246cc4f359e6a0c9a7a1c38507fd3996732832c9e77122c24382be82d33cec0b44f418916121c03382be9e7f033474884049e7b0df422a83fe9e771a043a34f3980e20222799c40d1e653cde5048a61883629826edc5af1bb535a60e6871e987b30f46b683351ad13cd629d808906513cce2098411143d1bae27686eb07b93cc618f8ac30562156c1a942c781a20b1a797c53509413cb60b881969e570d1405a80949e53182430183ae9e4f00540444f258c9a) (ReplayFast.packedGroup 6 0x664353893c9c1b106c20b8eb314b518562088a4083db106c0f6838b8c8a14020f6c28f14f216cc0cc85d70452185452d837703da107414c81131d4a1b7c6bd8e0c83db0a3c0cc86150452175c53c8a5b07aa105c0ee865715460e2c54a85350b9a363414688c30a4a07b26c6c41114d907b60e48e5f1cba16a408882750d8a1b0c34b8d8d01aa04ec0f6824c9ed7195c0ee4f458a663f52735c64503b929e653c8e6a9ccf13742514a79882e29e2346c0631ccd13f629084d909fa1a3476f4e6b8a0219140cc84110836105c7598a6c915708a414c8e6a8d4f16cc2eb826311561a9c2fe4edf8a860d742b64ec1852e2322759c64f03b93a5668a8145185d0e2e2d9838b1d291b762eb84d520021b746e149df8452277a74ac4831d8213f2727c1cd04dd38367d384329a1728241eb89f887f335ec6ef83f894c30d742b848b3882e284a453c40d14cd22862a98fb491130c9c26588b2861f155418743f99d2a0fe224bc2b5092d1bbe288832e8ddb16d47b5458f9da616163a08d7b1ed913f62d88d0a8333066414d84311c9e383227bc5631d1d0cde3778d7d09f9096e2218a408333096c27b8199066e287c32b8a350a8222b40e4828d114d0cde2eb83368333096c27b85d70332247c19bc5af066d06662da819884b713dc148828f04b616d42c2425b851e0a4427b825b0b0b22240e488ad0a82193448d439b8222362a12dc291053608a42eb85850db61aa427b82631ed60904265817f0c9a372c14d825b11423dc4451425b9326060451241998bae0a6c114858f0b0a1b6c35786a91d8a13dc1318f6b048609042fe825b04b206c407a82eb073605c41ed86ed0d2606642a38ede9353155429783670afd13de27b8501882e077227bc5b313520a6c2eb822909ee193c32b8501051a3fb44578a6703923aca280c64f09ee16cc14d85d704523fb42d989a90a02248a4d4c5d7066d22ae2d98229135113de2d9829b0bae08a432b864f0b1e14041bb83370e4a294c4908541051a22b40e488aa866f08a414d84f70c420cdc5304eb38a8222b274bc5ef0aba130a742c553098935a66bc89ee9123153c6b44309854e224215dc53506120aec0104e098b2e397a53cc72503b90aee15d83268de7098c3794a6189ee0dca19bc73109fe364419b49b7822639424d9c41114b9249e24489268d17157434549a984c63a9a4bac22904ed24462d98fb891b3032c07848919d2e110c3708ff68e57150427c46f78d520902355c52f006200ac7ee8eb283bb0774355841b050a25e2355c6f70c7629840ee86f70c76106c4488a79050224ac13185b3044a035c12186ab0e563ef43218a7e9123077414086f70c76106c49582630b66089406b82430d561cac18c8455112122d62b08214840f071c10c82068def07741428a610be619640ee8911201622d437b44a18b221282448cf8d14951bde2eb85b311221bdc3a1841b1256098c11288d8925b106c42349118502077245ac52f061618740ed85571c6208446f7848d0912169c0d1827f00b63f92448c41b11f11bde1528fea83bb1bdc44881dd0c7625ea0eec6f70c761bdc44881dd0452175c148828f116a24b40e482631f621b0c70448919fae077437b891112ea0a447ff889093273f24769492786fa3a12488c91103ba1406131829b0452174430a85850a023f0a488c1dd05363f5c37b8911124e3b4c3a08d7b1eca0a444454911851e1bda46cc6a91d4d162e0e488ac870f006c08f41dd8dee18ec4a189bd054e26f44a186f70b663f5c4db8ed30e861b6c0ee89b509aa3dac147891083bb077420889aa83bb122476987430dc218444a185d70dee16cc74b89a906fa17bc6c081dd0b1623641c389b30a6617244c98617061610141ff8111200e0b1c147816901c204dc7a24e9788863a920eec55d09121d0c30885b306fa17bc2c58387136614cc2e486170616147420281dd1f65162e30b858d0b16088c74b85cb0b553f5e32686f69b030df422990051b011bde37b8fd720111b962a486e4a017106c54341ed82fe07b27ebc41b053225e27e0c7390e6e1c1c36d8fc08dc70ebc07844b389661b8a7e0cfbd049e3f026fbc55714891bde8048a611bee402c3218eaf0dee403430a8229083629fc5258a7909aa3f5a805d00b201b106c4bc500b9bee106c5438a791bc6393e3a08d7b045239aa6fbc6150be637dc18c841d08aa0fac20d89791c9e292a6fbc5b30be6196420d8979150e175c1148df714960ddc2c74df792f2154c244861b1b4e0714089871f0a9a27a42298df6a013106c4dd472d838e1cb2803cec716bf3d5c1964a459b42084237bc5f307d612145af83d514890e2e1c586f69d73072475c8e0704dd1bde26c86f709cd40162f782cb1a1e400e0bc83cea00306547e04e4f84520f541bb85d70b660a6473d8b5f1c9d1c262e887089faf16cc1bb8fd69fff0a846c48d7d1da53bce11381c9030209d477982449b1b0f541bb85b30da21b6c6c683969d8b0a7c2a781cd1d8936366c6873e9ffb3d3c08f4edf82260a8476f8dce8daf06e410e86d706c10e1e26c84830ba218442d987450e861bfc36d83870e353fee6c886f89f931d046bd867086070c0c7e44ae3839214ac5714a6f89b229ba757c30b1e7901a60c480691d5d3fe614e87149fef1d0c3804ff58bda16aa7f9c37d08aa101a7f8c5611b59)))) (q (q (ReplayFast.packedGroup 6 0x7744d3899106e23ed46f189110a51151e473852707c20e9c20e808f0ba216b40cc84310886111415081dd12be25341b983710a8e25aa382c41b07c10f966b88de487c307f404783a707c2066421e895087c307f41d38281087a265a1c5c9990332254a0fec1fd074d0dc62b185cd0b8e165c2c88fc71a1e0b2c74e83e107ca13241c581c100123c7427a837101220c7a368c55506991a3e14f84e28cbf06644a845939e6628222c4c9b1033225ba263c52f0aa615fa1ecc3d903b912ce4e2819913090e9e259841111ce023c259865f0b120e9c0ee85cb098e164a32fc9110e11164e72b8a6706121c945294589883612ca294c657135913a6140894089b7030c08f44c7811e12cc1d38f6a896712cc4738527050216b42638705127d131e04784b311ce174456387311ae20a8431644b38b96023c14089a3092706644ad43a78502105c04783a70332172c20c89a2874f106420b85cb12b505a62a9855d1201023e0b48419011d09ce14e8272872f37944bb41cf91a20a6c46d408f82d2171c4748657011d05a604785cb0b8e05a43218aa482d3171c2e581cf120a05a4152898886cf177430941698b96171c1d385cb0b8e073c48286111472239c24185ad02d2295c2ed837708863a4c3a18a2f0e3505a62e585c7072e073c4828a390226104453487251af22a0c4f9843102de05a46cd85891ede19f20e7c5c70b96073c4f9844505022724150808f1472165432f8a690d1e22fc6c48e0b0e9218c20e7c5c70b96164c2ca81cf117e0a044e48d890b8e172c047836711ce164c2ca81cf117e14a4183852f050227242d685910d8a1bfc4448e0b0e921b0c35782a10926378c54d44939d3a13a44c48a57032639d21cbc5cb0b8e0e5c4788a68872f171c2e58397074f0a044e443978b96171c0478595039a0724482868f117d0e2e2cb85911f020f12181c4b30755023e1c583030b8e023c51985cb147216b4395895887170c0c2e3808f12b20a6c1c542c38e0e375a047c41b011d07f620e8e08817b0a6c4bb408f811e107439385c70b96165c72f8a68811f0c0c31385c70b9619642e587270b8e023c20d8a68811f106c18189bf13a6239c2e385cb0b2e1ca454d872514ae176c6e983770e861b846c58a2b0222171c2e58dd30e861b841bb85db011e0e3c51483a6811f0b0c1608dd30e8e1a043a186e10da21d1437a86bf0d3e1bfc2d688e70906176c30883770e36171c2e5887710e6150429085910926132c26d84c1098e289c2ae8193072e0e9c48280bd01ea0aa4046808f03fa082a394c4cd1c0a1d1438387290e4a295a515c3ab145303944c44a278bb61304263855d032624147b182a9011a0e840b549d38b2e360c2e385cb083627ca4dfc5c70b96106c550496d8b961962478c41114711c9e2e385cb08221c9a32fc4390cbd1c9e2098a388c5f150431743038b8e0c0c47889bf0e4e19144f348f18e4e3fb42e388f11456103e2078a1c91e31c9c4df85c7144d1c9e1818fed0b8e1c9c20a89d28e4f3fb44df85c70b221c9c7f7840b142123a620d8a1c86070c0c4df85c711d20a0432289b891d3171c181838b0e4f10547f6438b85022682181cfed0e4e103c39383031fda26fc2e38597082a23c44748299045228a42cb859507163f8475c88b091d325dc1c5896c8e4f0c0c4738fed0a4e26fc2e385ad0b2a23a44ac85610e4e28446d488a503923dd2393c5c71f850c0e4738fed0a4e183c4df84830b8e165c0e68fff0832256450e82290716284418186c50e4d3ffe20d8fec91e323dc1c588f09fdb26fc2e385cb1fda29a42e385cb0b2e0e2c5418417147119de07286769fdb172c2e38a390c8a10245414fc38816191450e4a2b8c8a26fa513ca271453191452f4a27937e28962cb8fc2937f171c2e58aa51337106c51d48e791ce17342e38a29144d239e4df8a290b9a266c51589551fda239c152854f0bae16b47ff8a1706e6148c32b8a249fff10644df499b8502266a505c4131415266e51485cd1fda239c4cd81cd12aa190c51289bf0a4616b47ba4ff78aae369a7f6c5cd145225547f68a290b9a25542c88ff71416171c1408e7f0c8a266c22a8a1707d627f414c80e507ae32ec1f7811319c13fb67f68a2a9fef104c4df4fed83320a044cd4fe58622101a6d9c55b1b652a4620a81dc9453106c4dfc5cd0b8e172c5488a29050225fc0f689be9fbb10444b749118e8a1d0c37f86db122128be1148988945b289451984cf1459288e5118a2e9fb313542668a90922317444884fd780ee37b27e4c5410886176c31442f185e20b427e1c31108ae0ffa7dcc077023d270e71c81b9037617ea4dac4450c6126764e189b5082e26724e1c9c31f6b106c4ce4fb38ba218a27d8c2250b8210ca4dac64f13693e9e1be8d8286771afc19d46658356199233ac67501b13e365d9813b18b91aae18586aa9ee30c1c1b383269d6717bc7db4ea5802a017c06f46f78dee1cda74dcec703f10cde15083369bdf18746f74da98c3636a234cc1df0d31369e30d8da681d3014407448a18a5a2282355cabf0d55249e30d89269cdb14bc7ee4e0d8a523a6a047c545011d2e5603084f494f3133c54745ff8d521b6c1208e6d0bfd1c2e5ca8c6702762ef2360c5eb1fb11a9e0b78113085e1c2c3608d9a8717112c72f41ed871614040cc8a791c1a0f54327841b03da) (ReplayFast.packedGroup 6 0x1b961b2831e8da70df472f467b8bda0df433d425d862209722afc55f060e0d5a35fc555008200ec1838dfa8cef15347d946138ab217ac7e344c78c26131c33b86d30d7e110c52946bf8c9e1afa369c67715462954215864f150119de3698aa30c9e19da369cd790da610c422289e48da711143278d688cf700f402083ce898f19ec3098725098d1b2611282630711131e2638431088a35e44f246bf888610c4523467b8c26131c221841b140119de540842f1af227c2332c53b0cdd11b62368d128c273abc309842f0882191452346138c26380c21589da8c27191470189e48c1f0c1c19082ad06a1173615382a911a1172e212843114d5103e20784171465164e7008f7d041515b67f985111b5915261148676840b152c102440f881e05921cbc54f072d103e3278aa1083628ca203c2991ce90d6e09f8c3084bb157c1ab416591d22a0c05e863b150902f60b289b9017a23a4541835b081e297c2038a8502ca26e47b68d7d04b9101e47484068a0b0bbc16844fd8bb6110c309416d8bbe05b2238c0050c360df422a85ed1bba3fca203c63b150509ce0e6827287bf122424384f084bb05944dc82a104ba111422189e71af229221cbc6d3072e160c76143979b9e160436942b3853638a2145c5230c41081614b89df032a1cbc102423583a211c20e1c1c30315077e11a81df04fd05961408929050a2a0c14588b11afe1cc46b887390d2e0acc0b2840711ee0f7c53e8643072e2a121efc1c704323c541ef8cd8880f0acc0ed827f044625dc1408929050a2a0c14588b11afe1cdc3578165080e19642b08211032638042098a491b5a297a203c2b303b609fc1408929050a2a0c14588b11afe1cc46b88165108620fc3218a8504ba10746c2840687bf04ac67e435b851e24a2159c977050a2a0c1598a85081e297c185828b116220fc421811b023a37540b2861d04fa0a0449485bb0e5629f42978da71e9237bc2a989e711ee1cb453b4339850a1962159c6430566103c7578a5e856725dc14588b1056629f447b821902ca29241f782c381ca32b2159c281081e297c7f8856103b60a2c10a82111d9a06fc5248165051622c44bb83ef01ca2e7c65681e7194d09860c08b3e84bb1c044bb416d8a92371a0b2c165050224a20b2c4fd12ee05944f3850515060a8c47b8f1f1492190c53e85e30abe0c1c0b68457080d05b60ed828b11620c6473f8a770b3a3f9c6bf82110a6a1ce40c982c314e10596321856d12ee0a8c47b8561042214145418a7d12ee0a8c47b819302ca168473f816d08aa101a0b6c28b116216846bf87370dc21ce438386ff1cfe10742d385430666210c41f8a4908b6178c0728dc70e6a29dc0b682c10d82132c706853514e105b60b683aa82cb1414541856d12ee0a8c47b82250b76183c0b285ed0bd6292453b84410dca05b61bb8a1c82cb09fc088823b051606fc0c9856114fa25dc1128543066622c430e8843107e210441e8e7f083a35fc10a87390e6e1cc40458dff00ee1afc38386af0dc219ec031809d0826297c08d8ff107fa0fec6ea8a490b56178c072816504ba05b41308dc714ee3e94010833905821b04726849905650ce62a1833907560ea41ad837707bd15b60ed88f7054625da282c63b09fb2a141538976851723a41458a8288e31584108442780e20082207c4111439101e2078a5e86b3186c7d7435387b22a141e98a58869b00144f14305883e109a0fec4711abd023e60a815d19410016047800503fa39ac20b8004860300dc332400589fa1064002421b8c86283a002c1fd0d9200143218a1a800b0d4c36485cb0b260a043648999000a13f4473852703fa16b42ca8fe1113e07247ba8952800b13f436480050832104c504400589fa023c47384d90d92149c307848304760d341ac8543080e1ce439886ff0dea36442738f791dbe15bc014880311ca086410d81cd0a0a0c0418280050a51101e27e8ac711cd0d66364835906a627421acca2503f90d4e20c84fc869b13f404788e709b21b24293828103fa17342d685971332235c2a287051dbe15bc2b6898f04320d642af84570622225c1a9834d080e14ec72482ed010e0caa382c4d90e221b6c2e38eaf13291b367038ac68d9319140fe44fd83fa191427e81fd0b22172c3648f1113a91b2627e85cb0502268c0fe85910d9239fc47546c9943e1a9c4ad44fd8b96287c0fe808f11ce1b34509845708aa275450285d507ae13f436446cd8b96103450f46c98c8628d21b8c419143507f647381fd0b960dc451e8ac70e6236444ae8281115626922e3c5d51b0d14062a98e4a85e70bcc16744e9861613a4197836f1e710dc60fe841b0b9636341b885010b8e25b21b8c5cb03fa106c1b8808f0b2e1c9472f8a5b083a0ddc39f87230d9a39ec4c6454782ea078a294c11304e9140604786570a0113a6185832687c303941d44371811e239c0fe84cf07c20dc451844c7883628da1f0c08f11ce13640fe83e1146e0dc620d837087c3132c263837103fa0db41f0841914410f86548808e86e3023c0fe85cb147a0dc428043a7939a07b44c643718b96023c47384d903fa195c55141fd83fa0e9c21e8371074e107404788e70b96165c2c8870512de23cc22184451bca29044f087451b661c1c3648a6486e3023c2e582810b120a041f083a7083a023c473854709d210c42218445054e)) (q (ReplayFast.packedGroup 6 0x68c243818f056e05fc265866109621d1c464426189a205fc15b82a30a2e169c13f82830346143c243848909d2094437e82610f5623243938af90e7e085237ec2b702fe094426882a30a2e169c13f848d0346121c141818f04c621ec43e890711820604574873f110913a624681a3090e063c2448b3d16ba1c9c0c0888889a305fc15b84d104a2051c59144d182fe0adc15185170b4e09fc0d184d1119219842748653108624da330c50f0a2e1982268c17f056e0a8c24681a3090e169c28b8283031e09fc28784d109621d1c2748661934a0842274c59d0b2a18340bc8af889a312340d184870b4e145c141818f04fe16742ca84cb0c1a194c0bc870303022ba20d1c489091a19840d381a3056e05fc24387a909d2093c5a287cb11fe1e0c47e8787121206e42d3859504962b4c37e8b1d01fe13442668e3a8f970adc151817e89d31984243848902fe0a0415b848d034e2d1c4bb88fd11fe1f2c274899112051f2e24687a9090e0a340e147a982fe12242468661034e169c15b8595049a1ea45a3825702122bba3d4c17f056e16542d3824d0912123433081a704a2093c0848aea8cc3143c28b85a7091216547188211042a36844d2824d051a223476687cb0ca619843d488888f97198438187a991d204b446b4703905622f2330cb19157204ac59c45d396ba3b84128896c8a7f226c24389c1091a063c45c891283470a3c0d144e996ba093c5a644b1967a2d0c12789a51675068e2468487056e05fc244864d0c9613ac4b58b5d049e2d340d1805b1db50ade330848913061f2c3e7848713021234274898d0b6e0adc4c386531316133c2e98b5d16aa1c0c0c981a703f62b1c59c87390e6e040c05687070db6270c25882dd0bf10ade274898d0cc212244c187cb0f9e121c4c0859d0b2a13345ae8b5503721c0c29f85d313162ce430680ad13ae0bdc4ae82b716c91c0e3308b5502fe143c28b8211169a07fc46a453f8912260c29f8487130213340c984af11e21c0a274c6610a1e145c24482910c9a192c44a898712d62d5410c88d5042236842748b428cc3121c2448661131a193432584ea8cc31ea424384890caa195c275417f82fe198432a897b11e610644c64661890e05fc479898d0912262c33084eb0cae1ea620c897a8cc312240bf8983090e26042678b6289d3121c4c08291051e22540c0890e880723dc5914261869a1e9a0bfc5170a1e05fc10a84e902fe098447a8b5716a2198459f8d33004e2c9408180ad0f520a0414684028f53121c2448933125e1ea44ca44038a2e143c0bf8e310806169c2ca82951d9a093408488b10226226c474813d02562aa247ac50f0a2e122452248ef95ca054456048b1960e2236016848d091601dc0618020910b143c28b82148cc3143c28b8211134a2d8a274c23b02fe143c28b8489091a084459281a31b42019445880db1b2e2c1c09e8af0892f195432b896a82ff100c130848711fa24242db852702fe0a3414188c911be19847b6417f84c2100c484817f083223ea0bfc17f04c2121c24b88c90e8e2cfa24bc17f04c2100c48485150b4e1654126841311ea363c08488ef01ca2bc20bfc261110a100c484848711fa149c2db8509091a05fc0c7828111be08a40e4826f0832104c36288fb11ea1bfc378849709d1100e14784028e8f23f40c0888488072d5c130840311920a444468285122608a40e4826f0d8a1c1c24489330a1e145c326864b042224dc7ed893a880712341488487031e2cfc4588d9715e209545a489a50c9a2d8c3a3864b08052696244848d0382068a4cac84309a238e247bcee5163922e60c08b3c84c3122424681fb034e265413048739dae013c79c426190e612244ce8489090e2a2c2468281050624cc45c818f04c123ce24484870c9a192c4b584eb16c521ce43989a511ee0a4414788f2934b122424681fb034e26560ca8b4891ef08a4244848715162a7c3668e4e91e7121c2448a8b117223dc499487383f61224479864b0caa194c4398995032a106453d4995891212340d38b4891e7122424681fb034e25ac32b864d11e62d24244819508322a7a4c8c653099e241a4c7c4cd1396194c4e34977852e26740ca88de874f0e9c51e487390e62a8a481c487091223fc48184cd11f925b66cb8af892b32564595496b8806121c244840f14f22a624afc95f05d60ba45b6495f96de2dca4accb1d09562ce2168c48909160b4422982ce929b25348058a20929b106420b8a3c90e7121c244887292833b9c566492990ee2ce23a3ca8f0e8e24da488cec1122523de7068ffb0ce122de78d80889113121c2448889116d23ce24384891d7523c632e8ac691d32abc58f81e71635239e1008b1c91b707040d048d795fe2c040f38aaa85ff0bfc1ef48b3969e2cf40f38ab491632cfc5ab823f15ad22ae2ce85950afa183244bc5150a120c9a444c8c1099e22e243bcef1163521ce7c38a949087121c244892f099a24ca420c53f0a8627b241ec4870912018c03084ee85e7122424582f288071224201482b890e12247e542f785ee3cea201c40309b2133454e4403890e12242018a928e932ce47818b1e8e8f060445e473f81923c1239ac68d0e5f0bec1ba47238e460592394c93b01ae28ea393c93b125e133c499472383ba2882388c4191e6622ca05ec1dd01791c160ee88008e033ccc41984191055) (q (ReplayFast.packedGroup 6 0xaac27282910ebd1396155812705221d4c33c85b10ea90aae093802b005e1d84134c1d10df9049e093887510461e8c40982b9005600bc01886850fc618740ed85b30e8621741e782690aae39b44598da7055509a602d805d0f8a0ae443584e510ae121c13485350aba238428e830b055516ce093887510461e8c2d982250f8916ce093881310ea208c3d186a90b660f3c753468584da1a1242ec02b00621c2433b886b1cda1fca33cc539005600c4185832e824f049c130885504c2201c14286788b63193c2048704824f049c142828f10e60ae40c085b0824f0a1414788730572049c2d8c78b03321e22093c28510e6098402d805d024e1f4c06b8f25005a00bc3268c7509b21f72093c2850b6200ac0048007005e00c429c885d065e0c2c09d8131024e2e8a42ec02d005600bc42e4873805a00ac01788110b7a0a3c3cf8181050a1f7c06b885d9de604cc5c2484d842a36ec107482390460ae2419c85709b221aa411c7c503320a043f14817885a19da3f3c4d510990d561aa832e8f9b120c70c47ab8c8621aa3d4ce4d1c8905460ac815119451e1e60b815517cd1c066668ea919390ae615c86410e011c462158da48e030ae41d188170c92105c4244117822e3bca37ec53b03f10e8e711887e86ab0c1c1ba42b986aa0e8c15c46cf820631fa349c87b102e016402e864f10920fd41ec8fcd005a00ac0178c7b18e22e4c0f384150eca0a4443f43a387461a4c322883f0c76105443a43a5858a0e92349c3a31cd60d541d184150c761a163e281ed0fc519e621c81ed0ba71f6c13087e288731eec13087c48747191431d88010832204a1aac3a306a9100e293852b0eb50e8e201863b0ac2076c10a83a30c8a1c021d1c057000e0e8a201c56103b6016402b805b00ba0c6470f43cf8f8a1e8c13188748747115c04a4355902e0a1420d887e85731f3440b887b03da1f9a155c7f3087220ca134c02f006214d47ea84a30b8a13ca130c5c91e89065e22184450fd5063e21e84450fd905c66dd8e8f033d034e75880051e31010e130804315c902fe32580478e223ccc79b40458a12145415b82b5064d010e15b82b50a2a1424193826107461e1c39f8043008e011404e82b7031e00540448b1f01462b0437e8b2b055607cc58d83cf134a2c740b88b23080602fc1aa81fb0d6a1b3c729826905720d9454840bf84c21cfc3c383a315f6063c2d285a701a6027400a8089163e028c56081f316360f3c4d28b1d02e21bf459581e5008a2c8c201819706aa1a4c34286791d6a02fc11d8eb116610f3e13082b7056a24a42d28515080a121c20d8a0a831f098457d873f0ba6063a1d1c73f04c2208c13087ab056e09843d48b2d01862b341ca85a50f0e167428a86fd1eae2cac59a83ff079e0e8c20989f88f5309843d447878e7e02743c38f390522098415b85a70b2a21740618acd072a07cc1268b69123d217613088238ba61eae56080a3163d1e1e39f82610f0e174c0c78afa8f0f1e1c130873f013a16942d3801501a6022414887ab051a3ac23d5c2b716621d1c1c78497140a0e84595478784c21ea459645d38056123424585d28e8f16742d283cb05de3baa39fc2b7056a12c237ec341042f1224245821684c302b442e826100761a4609b812d15aa3b5c58044d3890e12242be8746856f0adc17b84d289d3121c24484e889df121c24484ef07bd134e15b86fd09a513be45584ee89a71a443c382b70642134c05780ad16a5134e15b87ab1e76018c02a848705da1cfc190878700623b64269812d026e2b2a269c88d1e0216944af8ee90b3a121c24484271e720f2c7778291112a21cc20d8a4f14a2208c26984cf0dd5225644681371591223609b8ade90e7121c24489ff13fa3bb450189fb099a194450047ab90e601b43d54889890e122426c84d5109d1eae39f82b70642143c284857f0f0e04b42ce873f0b2a183415b832116322c343d5840f0ad62c02439cf41056d0f6e17383610daa0f6a42ec0ad014e2aca38cc3a10cd1196e0d4865b0e31210e0128027159d20ae50c84cf142d1f3e0ee89188f972dcc7838b6a8f572c4458c85f71609185620d86148e7f1cfc15b4787856e121c2458f210f0d1ea60588b1e8f0f2c8c59c86fd0b3a165417b8b310c1a17dc28785090e9215fc207443f95f604cc5574429885210fa3c1caf70f060e741cf8af28f072d9c1d18af4884f00f406484268e8f182c275473f890e122c7904727959a04ec557470382120f2a37ec2f51e751a4628a85090659134623f8896856f2ca415b84d08cc316742d2803d00820f2a2e9c03b1d010ade59482b715b204e455b8873051a3bd229fcfad0111141634886ba89d315f427544d1825a2c2a258c5150a120cba24bc48909161412213c48d091600ac213418d890e12340e1828d03190ade09b8b28832f06bc12a819684c302840568ac48347133c266840e831f23bc09e813f157505fe15b817f031e068c14c82a30cc2237a0d1c48702fe0adc0c782610346143c28b850909120a6415188df1226267447a849703f23a3c76385d3135213344e3449782fe068c0c782b705460a6446f88f509122674489848704c2226c29f818104c6263c2584261853227020c7c1a3056e05fc28785170b4e121c246828304fe063c15184d104c2217447e892f0ba6125c53a821502de22345b444d1891a) (ReplayFast.packedGroup 6 0x1a4a0d0c4d9099e217a016c02d052209a401682b9047a0684122802d04d20864325840e848b00b4122826904c2192c3cf426184d200b413082b98c961d7a130c02d04d210e4130864b10a909a60168285005a1744122823d057209a410c82910ea2128c3a642b98ba2068411e87dd09461e72134c02d048a0a4411e82690572129c34787508573016c0d0805d005a09842f984f5047a09a415c85d30f320a7c4c942b9805e13642718d31053e06043c54245851e00b611e8269005a0a043f181cd057100b613487a3048a00b41ea4245805a09a40d0886b047a153c10c876105061f8c14f81cd044e128c31585810d4a0de412242b9871a08f2159c53b065500b613481a110d608f4016802b056608643b082830fc60a7c71542b384d208f41c4887505660ae438642b3856609a40d0886b047a153c2b7839310650ace13481a110d614943b0828305661f8a1c9c56f09960e721c4c269034221ac11e854f0caa0e4c386838910ae17141cbc02f00623f54252851f1ef50e4e13482b904790e262908813108a0164018805d0ade15c426584cd09220d7443287f31d3a20941f683d31aa50de606b881285730f943e241a1847a09a408b802d0056002c02d8379071219341c987a3072e079c0c088570572204c0d080d7170e07fc5c643978c9a09a411e873d054a1f121c4c23d06f2071c2b38269072e193424a838910ae0ae41e788648947089c76243cf84d221d42e887a30a9e1f141e782a5044a3dfa24ac2690c9a0e5c3d18379087306041eac02d005600bc6728c6b026a2f021cbc64d072708f41bc81c7071b153c13482810f8a22b43f1437984d219343b083790ca621d21bcc269005600bc15987130fc50ace2e8823d04d23b14113828d0f4508f613481170efe193411e811704d21dfc3bd854105261d2c14487690b161daa11ec11704d21dfc11e864d0ef508f608b876f022e1d9c08b82690efe08f4148874a847b045c134877f04c21ddc0c0864b022e09a43bf82610eee14842b385bf09061844016802f0062016c02e877d09ea174426c8575092a31d469c86f9071a08f2134c11704d2106c3b74269856609a4291837905561eb21bcc37904d2150415284f886f316b42dc85b7093e201a159c281022e106c3b7878f0b7609a414587311ae237945e142ab853e0e5a134c41b06f209a41c982ab157e1aac25442ab85562afc3558439053e0acc1ea4439822e10e2159c02b005e1c4a155c52f022e00bc01882b30a4e1dbc40384a30556132c4048de30e8a1c1c57387b085670acc55f879508161aac3c942b38b7612b472d82b2895b045c2e885d9102219443b7880110121c5420584890aa61f4c6d787fa8727106c406426986f200bc01883930a5e0c8c13444a98eaa102c3ab4269822e0a04146826908061d2c6bb8397839a0e5a1c9c379051a1d721bcc41b07260de221cc4190ee50f563eb840b0fa90e4e00281170ede127c40385b705022b8c3e9437988362f0c08b878f1afe1cc46b88de50edd0ae629682aa8567045c01580311fd6373c2a68e6d0ed90aae01780311ccd09a614682810ea1049e11287cc822f045c20d82aa822f0aac15c802d005e045c140828307261e8c3b0812710ae060406b8c6d054e1f12093c1270b8a127a08bc2ab0572184408b85d30fc6120c2de8291051e1d443c581810f5a177411280d7048a1a9433c866d06f21f5208bc2690f8a09a4148874f04d20a3c15584390f1216f406b81170cf21eda134c2b3024e09a4254838904c20f52254c2b91eca1b0c11485dd0556049c30884830b7a1c6c1bc84a90ca621aa254c6790c9a20ba134c2b304d21d84326875c856709a409382b30c961d82159c2b905660ae43a08d7b1ec9129e3b082610eb509a6015802f04d1127e01780310a6a129a1eac64d10a10e260188857093e21aa155c2ab024e016402b802f0062016c02e88070b8a3cbc2538d9f0a0e143410842ab85560e241ea8ac710250f5632481268727192c09343899002049c20c864b10250aae15c87311ae20aac3d88e9908622002155c655024f0ae409382ab0b5e16c41c484e50f6206643e982810f1e35fc0c08263044a1bda1c4c2b9024e0aac2d785d10c2200c425487370db612b41c988070f761e6413183890bf90e4e25684a90e6236442d882b905560e4c0cc8789054219c21cec02f00623eea1c9c02f00620e747dd43898d52098c112838904860e4c5ac439d895a12a439b86db0572049c15585af0ba2132c2fc839d07aa1ec4376878e873b12a439b86db024e0aac2d782b90ba2132c2fc83d10bf61cc46b8839d00b2002c2d982630f5a1ef43da81db09ba17bc3df8709066210747898d9c8b6712a415582b9095a1cc46b8839d0f121e6c26e879d054e3b4a256c2ab005e00c414084ad100e1eec0f687da873b049c2d8852b055616bc72d839d095112b629a83228953049c15585af0b6212162958620873b0ae4155805700b6016402e84a91b3e17443088737073a13542428851100e1eec2ab81ed0422076c3ed4485890a00bc01884cb09aa128c252852d000a1efc40686c90f390e7639b86db0e721c1c15c81270556378c702841d00b216bc2e880090bf617e4256871d07a20b041ce824f0f6a03ac1e345b185560ae4272875305061f4c0cc87b089cb106c09342ab824e106c4084127824e))))) (q (q (q (ReplayFast.packedGroup 6 0x13541eb8d6e84b300ec0208013060e0d42092c5070a160d42009c01304b204944404259802610644254125824a013c00685391fa2090614880888447052c0ae8c9e802704941858223009e00340098055057e3cd2111c2410832088a120c24104b20494027800d0a6a3f44143808884b3088c120828f0fea10b409280410fca0a843e481991cfa08a443c87411caa35ec433825906fa0e6c13b81c9051a1d8a12cc7f5008200f4230882701ca0b1466042418482088c12c82610f4a10b4028804f001e003413487e50506022406f87c9054e38aa134c2a10b0a18c2130c223024a0a1413482610c961e82134c64b0fc1098621682a1044e18c43a08d7b04e204441858f4684b31fd432587f08483088c12087f50f1a09641ec87e884b310c43d785b50a66174474c8263044a17fc3a142418446205c3a186db0d5e10b42e88125008200f412087a50b6a09841be8269079617bc3e48867054e098c37682250bfa096425584731ab509a62da83d10bfa098c3e442618be60144020803b00aa118441383f307ae30f2120c223024a205c3a186db0ba209842658dc304821e42130c5330b920044009805300aa38d419f818903e63f42120cdc30dda1eca111c1250fde088c23082411009093614482930fb236543ac424186fa010401e80bd0bd20f2c05e892d0b86013c00980550a720c2c6c58fd10c160c9c6d1833e844711140f48445049a00ec01e8bf7008230d40288055100a02f40c7881d07da0e8461e418f808200f41be8f50824b00ec01e845f024a063c111882d0fde07a412086310e82377c1268bf7027a10ec402424d808200f40a2824599820cd46614241807600f411ec14b028e2fda111c23d031e088c3f6840b0fe908f60c782230fda0a1419b87d0844707a401d803d08ee30ec0a28cc283d3010401d8d25182e0cd468f41a188e63492092c84b022f103441b40d386ca37a418f8efb041101e6002824c80bb0ed4738405b865e0cb417a80b506e9016619e8099012a0dd403c85570dd1015e07f823f04c900c61a08094805f018c03084f2805b16bc2dd8732805700940118b8280170434069400983b60842003c0070012088c1a64009801600ac004841b0fa5002e003828d001200bc122805700b6045c005819f0062002401785b7091e00b402e80590f0a1da43be86430ef613d47d48ac71f821de202cc0091b7e0a5c3228abc80af1b341374031801200b43208e22805f00ac0038005005e127c3ed402f800e0a341208007005a016402b802f0062016c02e823d03420c8c092875b0f76277c3628e0b0dea1cec0f488550c7a21442a2821904c107a678780088343001c00281a1093e1d6a0d0c23d0482073400381a11c6e088c0f48545043209843878d7b0d2a09d409981ea84c3001c002802d00b2015c02d805d072e190409241e980120904134829713be3ae4705873b0c4207a440341a18012090408b800b00b6067c130870f034209a414b89df1c161cec31085af03d22152134c7bb0a5a1efa0d0c007000a00b402c805700b601742b38545043215bc1cb84cb024a21547d481a084c300246bd865d13be18842d787c08483001c0028117093e1dda11ec009000e00bc018851f0646100a0f4c02f0062001c00284a509960c8c29680090b0616bc727840f0d8a137c38387bf15ce217a015c281000d002611e802d10fe001c002849f0f5608f408b877f000e002410c828d0ec1002611e88570ace016c02e800909ea08f408b877f0a8a00b443f80070016016c14087e3033e1f140e682971f521a744324009847a00b4320887e800f015c02e800704d200243228375005600c41944009805a08f41d14007805a045c003878504d221bc0f487650432002415c41e9805a001c11e887f03d2106442441e9805600c41b283070565002611e802d10fe148c08b87850a8a35fc0f4873910b61bd41c94007822e002400386410ef90026003837904c20ae411e82190012190443a40098c82148c0048ff90fbd002632082830ebd001e1bc8261073a001c11e81170efe08641418760800f0e7415c8261022e0164004800705063c7c3a580ed0ee235fc39b86a9057216d408b802b0ed2089413180e50482079c5ce400786f2001c08b805701260e74130821905060ae408b800b00b6067c3a7826307190e7611e81170012001c1ce877f0fc60a7408f8113047a1914422816f19990e761bc8523057216d41308117073a08941e7876b053226da1e7c523073a098c02d81170016067c003805701260e36151838c873b045c3b48ff90f590de61bc82690c82103c08b877b04c20ae402b80070016016c049819f0f7e098c1c6cc29040234fa1bcc2691e3e207c13081170ef607fc320840f05720164005805b00ba19140cf87bf10760fcc1318e9f1a850b0e320840e84c3191416185e506f2380c1c6826085873fbc2288f1f06f20b0c1c6881a8587016400480ed022e0e343b982c30f710e3620a840b0ff50e260a5815d19310de611e826910d608f408b877f00b200241bc8459104a03b43e282c385460b0a1bcc23d022e1dfc320831910ea191443287c5108a1b74409432b847e339215cc02d0f4e19143ca823d0f4610543c74269847a00b432183a284c31c1441f4205839a08120d0c1a10fcd08f631d823c848b045c0e681c90e9508f6016864b051e) (ReplayFast.packedGroup 6 0x1a464738ac08c431a4458f4571826e04b409c8b80815b02b42b845ad8a0e1bba2c1c5ad0b05091e123862118c5091e09b812d18a505de1238176818b08bc06246f59cc2020a376cd13193e054c66846e999fa054c66446dd83ce33aa36cc2f7112d1a1e1948019061a3992043c087027204dc5c445b1989615ac2d84621826233422bac05500a20fb20c1c6450305108601a8574830719041f540d98c42052409e8cda8007108434380d9000602ec0c18c948bb30cac11f85d88d9f04ec5dc46a5826e14ca333c6670d4208740ff8203181116fe09c8b90810f1a9462d4085810a021c79a45b18b6204dc0968c568b6317e40988cd68b2716c42df4325864a10642c946cd8c323f8a365c3fd0d6107d60f781f48d9305bc2c946b18a760cb2355c13702722e5a352c13b17611a7609d8bbe8d2b150442042138ac2084a349c23700410cae62d832b19f519e621c8cef02c61c8460343259fb20c9454440a7814e19e2347c147028a30b22bac0390ae916fe2df8c3f01f23172342c685028204f4656468599b2051c645467b835206940d640a7815a029a33cc0a7016202a45dc4671804a009c0118b848cdb33f468181611931194660c8ca502ba346231ecc3f18be05745eb4631828e32ca12bc2571aae32e412a8d4684af095c659824f1951095e12882571a81142e128825719e5140e2858502806f00d401b462d829a2f92111cbf3044632e22d6c0ad0b59140e380850317f6057464445f98bf2318a315c24f192d160e2c185ac8c43322c0a18cae8bff04f40a3814919c516c607e85b08b0702c42c145fd837606cc0dc85fd1a690b6e16d8d208bfb06a476781ac8bf706d40de8d308bf3316c2b58c688bcb33ec2b58d0c8bb315ac6784037806e00cc5f4435f86be13b22e2c0350b89174e11f8c948b9f30a40a38bec8b8b00cc5f345c389c61b3a2c9c59302c916fe07f80fd01ea326a285c5030a16052c0a38be48b7b0a6446a40a78b7a029c0578bc88b7b2ec40558cfe81430284605809f176116de60982231a2516ce0a28149184d16c608180f7188101ae01d80b300d516b675f8ebd1849164e26a8a6e8aa311d46aa45338aa214cc5e94585981632640af8d028143029c0508b7a895b03e4256410181fa04022c1c0a31825160616d8d6a8aeb00cc5f84571814602a45bb429f806a0a7a2b7c14d028a311a080c10101ea32822adc0f7020a31122a8c1450296310a2a6c14717f115260a2814b197d14de24685090b4e3a0c03c40ed9e5203b2299c14717b9149e0ff820317b10efe2978f708363186430d845c835f00dc0198c08835b06bc0d881bb035a35120d8c1af1a7606c46a641af835e06f40dc8d3c869b0efc1a6428987ae0a22290c5ef0795147e31787090b99142e6478ccd028a3002281c50302ae05040a98be68a071c0409f813d17dd054627c8151027a050c5fb44f989f205443c344f997f632240af8cd48677065422082c5067513be31d804689cf0744272c4870a6e147219dc08d0aa238042c986b10a060cea0bac1750311138e0808105020e317226fc07700fa085226cc55d0db1054609f8150899f3db46be84fc899b313c6668135175112ee6098cf7040233fa256c0ff020630fa255c5dd0bb2176c4b1420584320812097c12f0256317a24ac113022a26aa248c491092a293421b8a6289530c1c253c55b06a112966be862e89470b0472a449f807e0704035449b839225d224ac43d147d123e150848f12f51246218842b084a290a247c2991379120e15382a9118911c614e82a91295116646f82a71195114614c82a711bd10ee217842b13b9107e21889d8860b107c18244399a0a339c11f8c5e8867007c0f1442999260514602430588520c14531442d8bb6110c31644158136026400b8061033d102e206872288133f1c43142af855e0afa14dc91105360a9446340bd882e02f2201c4870b8a16aa176c2ed01a50fce0838f0c87cb12ec6d043d980e2047a1eace07051503160628f8a800f001c238430f800e0c3a15dc00705750f3e0038f088593001c16443a3800e37c21cec0071e950e6e0038eda872f001c76c4393800e37021bfc00706fd078600381e08043001c010406b800e01aa1c6c61d0c36048a14fc0fb0e31073e0e782a5053e251a1c5c6191fe90de624185bf044a10ca1a6c5a50b3e168c2cb86e286470a642a4431f85463a1a180c02706010c162328304857307741c542738aaa09ca159c2fd09dd0a4e2dd828a851310dc6fa4031816a00c20d5c1ab1e59097622b825c845f00141174277800a173a13ac4550cf509ce1838fce84d30f64685424d80521b2a120c1d111690496002849a822f044c13940138026045c120804100760c7c22e831106a214f47aa841d024a1dd4126884708362012126c81d0bb609343cb84a3050a1f62092c419024a105c40a426190ce105440542598e1238842734241802635e4120882d08222012120c0131af20494120840b08122052120c7fd082a20d2092c013060e00ec0208125065a013c0068240822f004c42582591af2045a12cc84b04b21064440425984c20964288803b0082004c09283270ab621a42aa887110960144029805508e611dc325887d1aea0fcc26a8d2884c30964288803b0082004c09283270aaa156c325882910d221c4425805100a6015443e8d7507e6)) (q (ReplayFast.packedGroup 6 0x4dc68247a79f1a04dc09c8b8a8f4704cc5d941eb810207aa3d0c5df0bc6260a093c5e3024d1e7e0968ba68f3b157410a479b94ce106c50741eb8a4a08640e381ea8cbf197c50847999c2a1d3a249c49314711e5e469819912091cae20d8a028557148c6e882ab0c0b1d0432e86048db3106c4d043e78d8a15641f345b98b721b62052c0a50099031630e80c4899b16ec395412f82722ea2094c4cd025e2ed40948b8c8e5f0a4479c462d979e321409a8d248ab718b454344978a4e04d439743578a1e125c1ab41ad8ab606b469a81b31a991e2652e841314fd11de23b87891a2d1e3e0aa8ccd02c23222371c3e9020231920ddc0050dc506b60dd81ac8f170e4c20246ed80ce017c1ba44e78f161bb20e8c4e703a22dc2306c5950b3a18323c3c78f18191dbe3c38d150f0e334c0ab8c1488ef1e2423b449f85f2127a238c2a308e1023e3b7808e8f2b1ecc07287f886b71e540a0835a8f2b338c0a58c048f131e242ff8c93029e323a3c9c50d0a2615fa0aac15502b632723c7cccb02ae34123c6c039006630423c5c78b028204f465c478b99be051c6484789828204f465e47878f0e338409f8c2e8f0f05040a58c028f0b15bc5f1477f9f1212c23b2cc31197a051468b441f883e293422089ea861f05941878765082626ac0cc8966891f123c4de82a712851df632987588ef7287c0c38dda897703ec25d46f5816e1bd225dc107193503de08180f7196911de66a8153194508062a884bb08ee11cc60a820119f11de62b3865888cf158c10a43d388ce0f4a303c5391fa115462a8860719fd1dde20c841711d512ee25d855108ea35241008c3889f3106427c460788e63402300c6070c0216aa3bac06317291dce255862888d311a423984751a251dc616f8d648edf051c0a58bf48b7b0864476446788ce11ac68a44598b7a116214dc4830536243a3b6c0f919411dae0ed8e108a8f1474039854688d3357c23b8d14874f0e9c55243d39a2e11d46b1435386a6281c1eb83d31475068623481a083a7074c010476781863ff20d0c7670342349a3b4c61b1be511a6233846b08d2348a3b3c47508ee35b23b2c41314c51be60b281dd0e46061c4cc86f9143d0c3e18789ba8ec3305c0ae8ca28af715dc2bd41ed833207b451b475f8a2e1424244848d034e368474d88848eb7103420c85888e9f242470b89cc8e331c2c79c87188e9b3b1c02c83288e971064453430f861e2a1a280c5ef0a011cbe39781ff04062de2397c74b16f9149e2938c7704022f7237cc2ab11c9016605a80588af715ec28e458994d2162453642e5856e0b9416c8b6a8387143c2438509091a070c2bf430f833225e213cc23704f20c3a36ec74f19f91b662dd89188c5b26ec47c889112f10e1e329862c802f005c1c3462d8c5a002c20d83708c5b192c0058a7f09f3105c51a44298a460aaa0acc159181d05460a884f90852052431641b7860e38ca0d6c1b7037a06b40638d2c8ca31d3459b8afd02b62c9a318c21911350eb615b82b5041a12c21b9c5af06e50bde0648eac84732ee436e8cfe801708e428a85090016159c17b8f3d0cb20a44318423980160bdc2b38eaf0cb21c4c14782850b86186c36983b3075a0b1c11c46319af2159c39a868d0b863ce47e845c386fa362a17bc4ef05ee002c2b38659051e0a140918eb10b6215c47b087210216140a165c2cb09510bde17d800b0ace0fd439a810d02163c7c32c8291050a048c2818ecd0ae1002e17b86d90015136e07e85c282a304440a8443b886210ea0dac07709b5015e0da80568bf7033c37c455b837217ea1f4c0fd0ab5001e13a800687cf151473b41f983a207e21e7c61b079d0e263188d5685b70ba416d400b8bd20bdc1f4875b0c1202fc30d837d00161c2432885b085ef159c1f383890e5e083417b474d8e9a050c0a78b088e9b2d840a08b1687130e24397cd79017d0e261f385670e5e08340e580bf0da60ec430d85e906fa362c00583e907ce1d6c30487570e9908b6116838917d6051c605474d8c9617a4757874d129909c615082708e9b1d34715875d85520a8422c46518b560b1c37c454d8ca215242a647338eba3542252c0730e6509c625282708ebb3e8467e42f785ee12c23adc60b1ec11d660b282b90e451cbe05a872e8eaf18747444755973604ec61f45d38ba630fa3a9cb7702762f5a3a8cb9b03ce32523a7cbb503ce339a3a6c20f1cb239146dd81730b5a007c19f474b84022f1239ec1ad037e17ea39dcbdb184208fc60d47338dde02222d9c3071e690cc62d9841b0826273a04bc4f509d601840e08331012d073e0e7873313960a5c4c54733839e241a367c1370d9d1c861488ecc8ccb1994766471d9a56340c2b58d248bcb1794683471b8e3604b409c8bac8e3733540998bbc8e331c6466a813118cd1c66096813718a91c561418e6104fd1c4e31186090cb11c3e1cb8b388d9f04e45c745718ae21b3c5d0813b18911b3e0998131170516fe2df86cf18c51c2604387058b0a15ac38285bf826e16fa382c0870b0a15ac36785f88d571bbc7c445b18b62091a349c39d052a077c349469d816a39222d9c9d5082227822c2c6ab0d3a31a2056c5b30b09028605680a08b6716cc7c98cae81b303647cd470185060a3411c433b85460cea37cc07104f6047a219c31d08660afa37bc30b1cdd1bbe29d81f10a39) (q (ReplayFast.packedGroup 6 0x14f42a9868d034a073c100c2010eed073e0b281dd0ef61c8a01bc0370b4e073c000851704fd00de16b8255039e000430e828505b618cc01b8ea30b323eda01bc2d71b2e073c281803705bf115c02342db8672000216bc1cf0ae10956321825485a311741898460857f0afc0a9814719950afe64d81411919095e34286e9193109567cf846108be0df40e78d8a8443054c72041f580fe0ff409041cf839e3bdc0e8caa70e4d073e0e78001050a011a0e7c1cf00020a141fd83fd0cb218cc31a875705c214d413b41cf800209f430e81cf0c863d2422f41cf800209f430e83fd035f15ec7e9417f82ee38ac0a5815d0ea905de3de875282e3341412a8cf4827730cc2a48d1880d314d4726403781363a9404c4001806e05fc00084550de218ec3198635052a0d5422a85710dee1bc430d84050b2e3eda01bc17f07fa000422b861b00d204ec30b83d91d8e003c064859302e218ec31a829503ca07cc0f886ef09ca165424482b70c42210c3af84eb056a17f401b839b04ae1b243a441718192164c0078ec7041a3e2419082d705de0bf40f2829103e63efc6378421035a1b0413b8633058e1884021839b064a36f209dc0010c7604ec0bf83fd09dd04ee034801702fe0ff4000845708aa186c0e586ed01b63a4409d863b052904ee04387a70372164c39f8f5701420794120853b065e0bd46dc8421027618d471581f50ce205c47af84f30b0a0b7c7218497035d01a63218000807314842538460800305fc03481770cb2181c0bf803900d205dc32c829100023d5c1a1873f0cb23e8c31186250622186c7fe8f4f0a3a0b1c00d81e3041e07441b1832f057e12846f0413b8d9e318409d8bb682ef01a47cf800080d305fc01c8fa30002186c1ec801b039e05dc79c8f891d9a018c0308189052a14e46fc8f3b057e17246e58069058e12e4254417782fe00040bb81cf839e193414a41cf83361554188861b0ddd066e15b82b5077d00e636a857102fe000401c8311080a0e14766845301e2140a01cc03902ef0a4432c4039800215540bf83110c9a186c37886ef052900060bf846106fa186c01c83fd000219640cd82910c4a188c196873503961bb47ab873f065e0bd40bb8dd9039d05de0df820f02ed073e7d182bf0e2e0cfc29085ef096a3f8a0bbc61b02ea05dc49385648337000432c817f00720ff4230819b05223e220cdc3d9019e006c32c8fa3052218943118f39064e249c031806100d20afa000c17f00720ff423086d50c36159c326819b010e1e9c14a81b91c5607941108e3f0df213bc050857d0aee16142fb82d1076a0ecc1d88e8d0b2613040fa8671039e0a6c00084d704c611c446742d18772080c3bb42218a62155c7b481d103f1066e2b3817f00720ff423086d50c363b1c1ec800f0192164c0cd857d0aee0c847c4836b03ca07cc18d8e8f18de010c31082d105ca196c000419b87b203240678ec70c9a3e8c30d819b052a1d64116816f0b6e383c0f281f703e6160c2c98567064e0b3c15a82b70dde15cc33d822105b60002110c0250a6612da0cdc8a10dc500e6390817e800308846de86a10d1200e401980010d56066c5ef47218b8611822c0c2e905ce160207bc10301ee1db468446e384ee249a36ac7b102fd185e06183d88307002c0c145b38b662eac09c8cd28b6704b40998bba859f0d1c167417582ea37340c844ef8d620a520bfc17f09de11721aac1b10dee1bba0e8c1d1037d05fe091804702fe15c431d845f0c9a185c14886250c46038407186e3003a006c00a806700ca017c0c4833f06aa16ca271c345069d05fe02387210c76193409187bf052218940bf83b50a0505fe09187ad189606e43908617073203fc22f86d5016e0d0c73086f511c2121c0bf84e9073602f451184e28dab091c2c1876f08e61b523eac1230a051efe02382910f7d1eee10181ff0f751f4e64081351a2d1f460ea8e608c6318c446f46918d222c7a098c13117f51f3e0988cce8f9b04d45e847c59796353c0f38d368f8331e46a5823f1a5d12f625e88da8f7f038c070805f1e4d1ef609c813716e91eee24b8c088f2f2f1c09c8cfc8eb71e5c48440e98bd203a2187c75b061d199e2bb86f487d3195c02342e18c3a3f7a12bc043056e08846de86a105c21ae412b8add16b6015c5a0410187d20402332c135188506be0d786668b230ca47c786651f210f262c8859707911ee63dc89510826256a3dcc41b1fb91ede32a80468f13106c2098a23141d1b8e071806500ce13cc76a8eb28dab05940ee87ff100619a2271c4e3082e103450744e39366286a26dcccd0262317a25dc137025a314225bc025004e3162080c1010dc603ec61f43dd896e00ba07fc4db09c603fa081c105097503fe68480ff020631921dccb7f0f1230520cdc3b9183d05ce0cd81731b910d8617383610daa0f723c4c13517c118ae3158c9a8bef17dc0e7474b8e961e223dac7cf02c91aae01c8033185519a6173866881d3038c0708eb101d10f7617383dc86370c6c35543a58bbe0e923d9cbbb027631923d8cef701c20e146c544938926268a102c9c9117e103c4828989040a2a6a2dec5bd11511e5e3cb88dc861b3b2466642b19b720c9c18682b100c602223d1c7a3027204b45d247a3999204cc5d8479f8f4604e43cf47a38f46332a3d6c7ad026e04b462647ad999604c462e47ab98fa) (ReplayFast.packedGroup 6 0x5d420b803903521934014802f0912121c01c81751dc606a415b82b5077e12c428a85a5008e1bc41ff84270e8e01d2022c02f000d00e6387802f056e0ad42748896805300e4022847f08ca0db4017807b008200fc01e82b70b3a143c0d18ef9005206a4444838f16961022014c2e500860adc0148b7315f2069c5b540398c9e066c32b804500720d9410b4039808a11f401c859d0b4a0f1428a83ff005e122424384eb02121e0c30a8a050f121c3a01cc02f0912121c275803900b606a409b8ae083471984017807b008200f424384891042214c43081a30f9500e601c8b39035300bc2438489144600bc24384891459069e1c7829e80b7016c15b419b856e0ad4268406987c60e1a02dc38f072a2b7a01cc2b7056a2502017c039005e043402282fb0caa0e1c1f6402f808a00e432a85150b4a0e1c0e880b7005e0ffc02d82910c723b3438c83570609016e28a85a5005e0ffc3db402f80721954022838703a2169401782910c723e24785402f8072195402282fb070e169c0e880b700d2368c03c802f03ca15d47ab82b70912122c178808505b20fb40858eef008603cc01484870c1606b402d81a6810b2cac09b8ada807318340428039018603743298ed4807300e430680850caa1bc402382910c8e20f476a853e820325243cc8e12810b195428a85a5010a066c1ff81d1005e0a4402340858c1a07440cd8427091202143a382d31dde3d5c01781e50202010c15b818d05c600a42be82b31dba06a40e081a78cd61a8c0e88621043a1a4409b8526810b07440cd802f056e0ad428a8084833719543258068831b22345984039807210fa0c2c0c907b105d60b281dd105501ce0078072819b008c5d7407b80aa014c1ef405b891212343af81a7068a13da01cc12d02722aaa003c001051e00e432c807b000e05d402d407b800e0114003807b00020a34243803903961bb424484eb056e0ad429b8185019a1d1a0c2c45b00da1bc2066c2fb075901ee1a2803900020a04147865908ae1f5201cc00700020a342d38039019a070c08480788073001c01c807b00020a342d380cd038601e42ce850f0b4a14242bf82f3079604347b040cd800e190c01c845f0de2001c000828d056e0ad43bf407b807201d6321846080e7014406e405b9d960a3415b82b50b4e14242468079031a3c5c74140398336001e003861b0c320004140828f061d001e039800100b6092c1248039051e01d432c86350c66000400285ab0212140c16f80070002001437b851d0a6a116c1c18f1900ce3eac19f874c80eb190c7a4817c80e7016c000828104920014091838d07f616ac319805b018607d41c680010502048c30b8039051e06bc32c405b80e60004147807500b6001e003804680b7033402d8ecd00e6000430c80750c6606ec281407580e6186402d8001050200141ec8633058d01ce000828f0cb2033402d8ecd00721074039817d1e9209cc33981b080e7000414786590072033402d8ecd1c220a0479c8f8907b201846d8868d04021d6202dc03900020a0414780cd000a15c4091838d00b619643198455058e0fbc08f807702fd016e2b887a700b6048c1fe838d1f460004002823b0c8615ec053801300e601dc08f839d058e01e403a8453124e37dc71f407585a211842f885070a5a15e41a58db5098901ce2b380871c5638440bb820308a2087a02dc4ad1d6e03fa01cc5130a32000414080cd000a016c76686f51cc2017c01c82490c2e146403980750c663c6203ac51b0a2614640be8e8b08b901ce28d851900ea101201cc0cd00020a3c28c85130a1a016c0398e6100721bd428d8327050201ec321804f00c2018c7668185046208cc34981e305760ab43d441858a26146437a850d0a360c9c730804f00f2151c0c283cf04ed01ee28685130a321bd428d83271cc2013c0318ecd00e60004002817d06a2183c1ce83bd08ba2b0c1e784331142196201cc0cd00b6398403085130a32143437a8ecd00e600041408005002e047c09183fb03c60324163868d0c66146c289820f1c8a12fc01c405b80020a0412a807b0c8609e428d850d09c6016a13cc1090a06099628985190a1a1d9a12ac001050201ec289850d000200142b886330d99087e0dc821f1c3609920e7c01501e101ee0008281051e00140e7830f0a3215c4084851b0a261434202859f1e32014402f83cf00f6140a0e7c51b0a261464286800105023d3c08f80c901862d7c0bf40cd851a000203ac59f1e3100de30d8daa805f0adc15a80cc800300bc15b82b50a2e169c01b800100ea09fc066cf89112d01d6141800080d31bc4023402f80d2007e00f8037000218741b48283039e077c32186350dea372412a8d9700ea018402f80cd1b16067c0778f5b005e09de2d8874a80eb000401b801f0506022438a80751f06011a12ac61d06d2140a0e7c0010506007c01b861d06d2196433381df002614bc0be8df90aaa26a41398f49060e09e425282f903c2018422e82cb077a1264278417d8e42117a00fc01f00d30a14000401f806e000430e8369039e1964319863505063ce46e4806300c2007c034817588aa011a034c61d04fa09ec79c804f00c21bdc17081750a6a05f402382770745007e0cf81a5003e006c34c81f508ae3cf417082cd00d1073e00080370c3a0da43b58643083a09f41418f391f123d24030845f1b4e)))) (q (q (ReplayFast.packedGroup 6 0x140a039c3430105014e327803f001a013c007818f02ea054408f81e90bb6195420e805100a601540398197116e072c143853d0c521d0432e827505fa0a4c20d879084eb21e440a83090f9109160908502831f063c440818f083620620f4c1510c9e00fc7128447104e106c3fc4197807600f40bf418f807e112c0bac00d001e04840a8c03b007a140a01fc175001a013c020803f04f200fc020803d031e0f1c16d8151088610ac4254151903a10c4414403f808200f40c783c70022013c01d805504ea0dd40a88e2503d2065c122881d02de00fa122c44108561fba0f4c04f00aa004413a8375008200f40c783c703d205bc40e87ef031e010401d803d187a09141d08c3502ba0bd213ac2fb02eb01cc020803d031e0f1c01d8175033604dc1c8827485f7010401e818f078e19140cb42758ff2347c1d08ca2831f013c020800d05f6063c13c8274831f014402a83f5031e0fb213ac27505f61c940cb82fb0e4a015402883f10c920bfc18187f508361fa2181c05500a20bec39283f10c92003c0068e5d023e01cc020803b007a320c12282810f2a035c20d87a485ff0f4401d803d1cd10bf6008880f083621b213ac2fb00a2015413a83f10c7e15d217dc00f001a00ec01e812102a1065e0cb87f7088220a20f4c041007a347c6518d2703d2108a008c65700220be620c82ca85e7349c3e68c8685cb0524607403f808200ec12e83f7007a0b943d787110fd5004632682f90506190c440803b05f21dac3c082a90a9e1d8c020803f00220bec74282f30a02132c42c882709fa1d1437f8e0d05021e9217dc7c90ec61e04433872d0d7e1fd217cc6530c9a190c44087c90fca066443c42f5808200f46ae8cbd0742358a179c041007e137474242e58c26010401d842f05e630d461d835d0c860b94162886085e700ec020803d048a05140f442f18a6a3f42172c82104ea20c2171c54314c10b861be861b0bd2100a16fc005073a068a16dc03b0082157a16cc42b1a4d0b5e48e841b082e24e2111c5b70d1e088a169c5631b910b460b7811319a9056e089827082b3056c0ac42cf99fa308c09f8cd8818b031438141bb83760eec73842cb8836061a163c2e7020e19aa05dc2490345012e05d804b047e19d2122c24517ed0ade2f584c885670fe436f429f81ca09ca0ddc1bb1c3909560b281a983ba061e0c382b31441061e16782cb143e0a7c4cc8187143606a447282a9056e1d0432e8293050224620c3c64d143e06a447282a90a9e061c32981650ba20dca0d4c2cf0596287c16382b31442246414f899903b6095450d82930e6235c40d48952859f011c165c29f050a2662159c2c70c8218ec50f864314360acc4a942c7853e0a044cc429f853e24641638a1b12a60b2c51085410b160a3444f42cb8596227c14f828d12310b2e320816512a6061c0e4863b143e16bc7ba42c79ece189c136877c853f0a7c50f863b0c961934510816514360a842c7429f858e061c27087311ae20a7c51082a1056d0a7e0c384e10e62364439b86af1ff2239416382cb053e227a165cff113f608d40c9840712a50b1e113823b030e282408c82c7143e16e4728829912a50b1e504863b066e2882100c5e904010ade6f189b5143227446c0842d13f50ace3da81650b5e187c1598e4705250ace0b281dd0f6a007c13183191f7a2862156c61f008d0a962d785d11fd10a7e11381c90a5108ae15285dd04550a4636f83aa84fb1c6c06d870a83af18140d441d383ae074a13cc6e51eb237a213bcdc507490566238845880eb11dc0ac807483a3074419e8e0e84e7175c37942658cbe265a0c5c18b081d02d65d48147173100de05a8dfe805300a401b401f8052007a130c02904c9096e0148e3c818b00a4062425580523fda126c0290c0108ce014857a846300a43b4422f80523ff2076c02901d9087e014831c80b300a402c421780520e2a100c02906b107b60148fb683c700a46d341d18052161a0e5c0291b5d070e014822e838300a416341bd80523c620ddc029075d06be0148368835b00a41db40838052020a0d1c0290b5506360c681a283530a9c71440438b1a010a0d3c14b1961068e52d843714d9066e3c28f96831b10f412d418b92ae07b44cf40e18212038c0708ef700be00541c28fe5012a05420bac1751f3205340a48bf482eb3314693415b8c4e1d7203ac47700ea1e3c2ff8c8e82b3053c3c74143828605640ad814f02c62fea0acc14306b633540ab8c16828705d40a181591999050e0a1814d180105d61ad8d1682ab2a947ce8a3c821b1f4c5e640f386ca164205bc78b08010216232835280f7033c38040758286055202dc1b90e7901162ed87a08087177c181403985ba0a7a017c2a1099d00a601782b7056a121c244848d005200e4029803f008201ec0218959167220e4427887703160a441304043807201cc01c805100aa00a401783f500b6063423a880480730adc15a889700720bec014802f021a0adc022819b167200e415a889705f600a401785150a1212242458acd07ea0e54079810b03522c8c02183bf037a09341678084808b00bc15b82b5112e00a42448075090e05d423584b1016e068c023872f008a2c520d1c02f0a2a169400383fe80eb00e40148074821b04341fa419b856e0ad444b84d3007101d60178e73072e00bc17f4039805200bc24384890072) (q (ReplayFast.packedGroup 6 0x9a406a8ec70ae23b1c06e806700be1a1c04a426981aa11f4226844704cb02141348503021204c4132833084d30f0c2814267962604b4599425b961e04b45974243825a099a115cc8902662e6a06ac085089a111c1988447032e0214227844704b629b4091841d0caa0a0453489230cee16d43a186a912de08ac112826901aa090a12dc085088e048c20886550502096c51c8ef7123e1ee4134c2a704c61eaa0cbc413032d099e09c8aac84cb022c123833509761f3c716425b810a113c51e413184b604dc098412b8c3a3b1c04c8e3f1cc615c402f812b04fd096e5eb812d17a9094e3d9813702722e4a127c0851126106c4474227810a089c543842b14b5089e04284310886292a0ecc08501ca2632042c64f0109074e5d081e70496331a0cfc2b11c4d05ee0bd8c0e833b10ec20f416d84ee05b2069c0d3193630340ae8d04803b3a5c345819d0591006e07780f100ca007400d819f035506b62598aa282930524332411787aa045a09fc78703a6337409f8c28828f17940d683890ad635640a38cb6835b32ac0a38d4a834f0afc66e8f951a0905060a5814117f90456399811502c6053c6054115984e052c68140d38b9e05140d340bd810a196205dc00501750216147864b00020a1404280d3057202f436983eb035a07641e940bd81a6021414282b908620a3c3258001024602f40ec801f022a338a0ecc2a7054224fa076c00b07d5021631d864f010a192c2054085835a034c32580ed0c9e001c12a816f0da60fac04282d9140d06b6325864f082e0952069c64b01a60a3c16b40d38c96193c0b281ad081a034a0d6c2850c9e192c0b2863b035a05bc0ec89cb086208ec0008ef71342035c63341d98c96193c0b2864d0c7606b40b7811104760004207822703b209c477b872918cd07660b28431085610bc52c8d7913e906b6327864b0476000472e40d38c9e192c11d800102ca18ec14281230b960b443258285135d00be069802f0c9a25f2017c02f130218ec4bf81ad083225ca0d6c02f0c8a2602017c1d9121606b44a282270a8200bc0898271066e2584218844512d225cc7d3894e83b30a3c06941ad835a25cc20c828512fd06b648581ad0e821974327829312fd06b60d6864f12fd06b67e4896108261c944b440d392fe106c4aa40319eae01dc01883c680831c9422483110c3614d472e8e5f0cde034c1b2832d1eee01c406882bd035a010479881d91dfd08be05181b9045d09162b386ec83ab11cc0ea422f8406390a108c20f1df6084210fc21f124908ae491896f04c629a210fc97104c629aa0cdcf970ade2f4c0a4819a8437124c1d3400f801e34542368d16842f34a46908039194907f674a8cba83d32df45cf81451769078601e81c283bb1b7423a87c4807700ec1e541ab89923dcc2614129891e04a20cbc41b003d027e0e5809e820304043a7404584a601142558964815f11e4057404b81f2012a097c38d045d04ae2cc81e881bf0b7406f411f854e0a64489410585520a8c4c540cb81d603bc1c080cb042d02be08280af07b607741b040ab849e3bf428281aa813f04a404f80ab02562ed2055c1290212027c09781450156030c30b811f00ee2df2097cb9f0257185c055c2811ded02a605480ab029205345cf81af17dd02ae3b281af179902a668b8c9d176a057c0d78c0e813f04e4094809f021204ac01a80230be6345c0248d051e4603e40fe8d15073e1bac054866c813f04a4084812b006a008c2f981390092341407c8f231a2a027c0fe86eb09da039435d8ef70476099a04fc09f0156303c7ab8d12825704e464e4129825204ac08480f2825733340cb8503035e04ba094c1e1025204240958ec883fb06e467e412b827a04ac5cf41e98b42092412d41e1832e06bc07981090a05065e30e861b032d07561c8818683a71e1c0a0814b17fd072e0e582a7054623ea0e5c8cd055225ea0cbc4951611063e320825480870cec0728441058a010a0bac385002505c63028fc882b738ac0bb81630e150546113815a81e737f426d40ed8c7605d450a401f803e05c40a8401f81da007c07981718c762854325817082eb17cc0b8c265003f007c4718171142a0a1414082831426245c44e85bb0a5608ac4a841718c8a0a140a8410b8d5e19fa00fc285142605c450a801f0506227410d8171142a19045088281122e16ec6bf87370dc21b6c322810a803f0a040b88a150bda3f1473f8641003d05c64a88171141e0a9c14282811426133448b4171850a0fa20a8c2ad1425042e0c389f904d2175421585c70996135450686c112a20b041f040f38f6e0992076c6451429037e17382eb1acd02de034810b01d9015617680f280a708a4137400d801a0b7a028c00d03a5013e00680b68083003415d403f801a0e7201ec00d072500ee006837e804300340f04013801a0082008c0110a1605c2008c62b1939003e0078d6308f23582007c46f03f90036008804f0082003c006803b007a01540298013007e0dd412e8244807f05440098051009e00fc007800d007600f40ba80890a0638941fd819701be18cc0e1417582a20754009861d00a2013c01f800f001a00ec01e8503050207d406f81971e6a18d410f40738c820002009c1510c3a014c01f8011009e01540ba87d1002601cc1ba401380a6004a0bac051001e03740cb4151807600f4007800d023e) (ReplayFast.packedGroup 6 0x17c37681a51e721eec007405d8c820764788861d0b3206ec06586ed0342095202ac6450c82001a027c1fb00320104320815f009e086432281d900aa3c44140828301a6093c15182630eca222c217888680ab190432281d905060c5c0f08000809f19140fd81d902ca01d47888e3e808319140fd81d90082013c11682571c7e115c75580d1038601ca027c04103f6076406c80ad079a38fa020c1fb009e010408a404f8c8a07ec02e804102820fbc6ec8f1f031e1bb42a840438f820cac0a5873a8083005478f81ad0132166402f80ca802b03bc078805f0029007e0ff80aa8037058417240198036104c00c401b8082006c021801f0c8a062a00fc01b003e131c021804f14020064020840f0b5e395c3228a3701ca0a9c74c87430e821abc32e8273090a246c14388a28083006c32a8040809f0cbc3928043803601061b880188043010402a401b8836006600c82650822008200cc0190036010c00c8431085e09d478f82848087010c00c8447063a0bea021c04304ea395c00c872505f60a9c0b78d16808700642f684551cfe09e472b82a31c0615b46f5828480371c9417d4019852a0a8404282750c8a0bec215801904de013c1614019810a09d4322801902ca0cc200cc08504ea006402181d90c8a0bec7f7808a803309e4151808504ea191417d82a101ca006400d845701171034132401b85420394042827504f20a8c19a80198ab209e40ec82a10c8a0bec2158285003602340458bf70136105400c81aa8117116c5f78e3f00250216045810b05420a0413781750226021415386631b3219f427f8f6e81170a8408582ed0042089415384430c2203942f183770b8239e4045823704f205a408c81931c021ab43578fb10e8613ec1b341198bce178c26c84c9051e0b041bc829082170a9c1508443081e042c176829f0d5e1d0c0b3410b881e0a04196408b844a110c30880e50bc63a4c3a186af0dc2049c18f83ab051e128c11b408582de195417d404f9cae08a413682a107ae04640428265022608a407285e3038a0ea4160804f04f20734191808b011a0974142404f85820a642b0810b009e072424d83230d86022c357825d080e0a140c982c5056e08da085c29901ca090411a808b032605ac0858406838b10ac14c80e50dbe1b9c6bd86830d6635cc37d816b080e09e40e2808b0326084a08cc29908560dec1448119056505c63a88c98802b005404941678c5e3a8420740a1814e3d5c050409181220b4a0b2c64104bd033603b8de6804f009c066413d95da2c0c09e8b2082bf057c141805282bf05c40af816502ce0b44214898a82cf044c0e685450e3e06520b2c6d905f9057e10582fd0c8a044c1688171039a1bec36386810d8a1a7c14e816502de1a9c181815f02ce039478f82ce82bf0a742158425059e0bd46c082d70bc2057a0b8c2c90416071a029c053114a014c20d8304828b339c6538145183904162e68105120d014e02981d7020a08640b881e50f2e3b3408a41d780a6071e48382c903ae23420b8c41d00a6001c04a82cf02e208640ca851f0b9a1d143cb869703d505c64838171059106564cd82be80a7081c136864502ca07942b380530bd6106410240538c8a059420c820704da06540e382190a4a07942b382d1040a0a5c1f38052840f06543228165040e0bfc0ec8f1104bf0a04000420782ca097c10c852505c61c3434d8419040e0b4217fc41905f9097e20c83028417191417f41958c8a059420c82c882bf07342a5819504be057c105433583b20f32198c1d91cfd0bfe20c8164859f1cac17f40df81e63e2471540d58b02035406f8d6e82830b3c0a08cc9059e05040ab8c0a80870a8472b8279050a010c11b41d98c8a167c3198e5f008d06b60d68e3f04fd010e0ca854b008506de0ec82b080df06dc194806f1e690b960af82e4835b076c73140a5806602920bac26f04520a52006c61b02ea0032042c0850359086e042821a865f02143cd432d810a12ca0c6c085031905560428154864f02142c44325810a1d6a102c08504090c86042855a82030214080431d810a13e218dc0850eed011e042804682d302140b44317810a127218ac0851c5d0c4e0428a72861f02143e34309810a1f0a183c08512290c1604288be860702144f942ff810a295a17ec08513910bee0428a7e85eb021453442ed810a24d2174c08512550b7e0428a8685bb021446942db810a263216cc08513750b5e0428a9a85a302144c442c9810a241215fc08515490af604289e88577021447c42b9810a2422158c08514b50ab60428a9e854302145294295810a2612147c08515190a1604289ee84f302144804277810a27da13ac085154509c604288c284df02144e24269810a29b2132c08514cd08de0428a9683bf021414a41d3810a24320a9c085127904ce0428920825b021449840fb810a220a06ec0851131013e04288ba8043021451a40138042077c027827f062a0c5c11b801281ab0ba41758770818302143bc409588fa113422380d5012a3b1c132409581ba035423e847b089a111c23285710b66030428180c1002a025402f809d01f602d60968139016903ee3d180c1073208ac01a80fb02662e84668802302a619a40dc8cca82a702143d1841b0822038c1a7824b03a61bf44574133818208ac09981531769090e1218afd02662ac206ec44d08fa))) (q (ReplayFast.packedGroup 6 0xdc045828101ba0a0c06b802f01a209ec02c820f00f60b4c0df810907de19e4170816f01920b7a02cc037011600bc068828101ba0a0c06b807504f6032c08d861d035e03841cc837d0bd20804074800b02d60b8412683c900b203ac032805f032237fc19980af029e08e42f285d90bf102be179871d015e18b2070c61d035e00dc045828100ea089c0708dff00be09f2070c28305020244070871881bb054c15381d281b30c540cc40d7849e0a9c138406f893e01ba068c2bf054e0b4205bcecd05ee006e00d808b05a6063c05b40c9830e0ba418982bd01ae06042228c72818f06bc7958708805f00bc04580b981720322056c0c1004204aa017c5f3015a022c0178037018100be14085f3015a186c0008021002611f401781af1bfe017c06d85bf010e15ac2c282f1027500be14085f30002004c23e811b03ea047422381db015a00a401780890422017c6e48f3f02ca013a017c5f3015a031c20e828100020a9c23e82f106520ad412c802e818f0a042f98001002611f40458021088e09dc06382b10026046c0fa811d03b617cc0148dc91da2083c3ce8209055a0b5404484d5058a017c0b28c371a423cfc2a440c780020084223861b035e37fc02f80db08f6055412940ad815a031c04580c985720a8c16d40c785520a9c16e80ad815a076c07840bf8402011a05ec27f11b2140a01cc13903ce05c4676803919d100de3928021017a3b1c03a80371bfe018c72f82f1055e0ca205ec07b07de01d2010c449004102e615482a705b902c6047809303aa088a055c12300e901ee00d807a8153065c1938411043501661a082ef00b101d632881430306042403a40a381fa03d464e401b8162006a047c08f03f9024e299863c8037006c5f7814d1939020e301816903450206248845d00f702dc3b240579b2e0fbc3d6405588f6043a028c483121e0a8c464404f844608b4019c56b009d00a614680288057067423080b708c206743b240298506000a00fc0dd02e90066065808d0001000e00c801f0006012c04140198052007c00c800303be07940418123071a10741fd8001010e0154715805104a605443d380ff02de00ac019858500f60932019c56b05d616fc7ab8177006608ba028c38d1d6e180c0bf8fb90c120702014c01f0006020c014847d02b6048c7dc833d1e8500a6041812303be000c00f802908f6012e715870b02b605840a78fd70ea900a63658480803f3bdc041401981063bdc01480cb011a000404d800303be0794041801702460e342c9801f00ee012c71f80930d3a056408a83110032027408680a903de057c25e814919ce10e4024830119e9012e04181df0156000c00b838d03f202b4085816701b2049406381131e99007e01480cb011a000400181df01a2007c0cd816f026a062c16582bb053a07a2014c0cb011a000404d81df0156020c7d1811101923f5c0978051024e02f40bc8159001e0b2c190401f803e02c43b0401f82f60432001c08307b202e40ef81f703e607c41c681af030a185c04081e50246164c11680d3037202fc20e80290c6a1a9431e804b181e2f9c6038251047e015c00f829b0d6a1adc27b855d086a000c073841b07220c1c0b6812c8097020c30b8185071a06bc0ef81e5010207cc06980bf0d4a18f425b85c503ee048c0f880290c6a08b40dc85930146038c02481450872327478684ed0096039435d841b082e04cc13587250351038e05181b902ba080c64a85d3043a047c35086b900ad02fe05480b1016f08f43b040b18036053c0b18be68107038c0418651035e050a041c0e3017e3bfc0fd8083016e077c322861b031e11f412d833308ca079423d826705ce041c6cb813d0162069a083cc4b0f5a02c605886d6817f020c05b80e303be191430d818f08fa096c199846503e611ec09f850302821dbc0dc81071b2e0b9c56880a5026102de041847d01c606bc04181df03ca07cc28181411b2e03cc23d813f01fe1dbc098814b096e055a041c0e3000e020c6cb8641016e06bc28140b7800e10742cd85a30c3606c40c7806907960d2c3394083800e02fc20e80070c82038c0ef81f10c3602dc185808306863d1a05bc0e30c3606bc065864102a2140c05b81a082af00cc0ab822f05ce33420d0c76f08e6091a0a8c18b05960ba40a882de81c7038c2b8419985be109413440e39b2e140c6cb80e3083a01d2071c71b01c615c43d8804681c7077c23e857101c6017c1a486b0831f117c04a846283170b2c16c4183835e15c206ec053064a0864127819901b903ee12785dd1c521d046bd81830556277c07d4183883203720bac27104320ae20b5c37d20063442036c1bd00da3d72042c567010901062b3804080e7159c03941698ace1c4a00cc6d10031059e0e8801882cb159c1ee415f8f26006209dc5670ee9049e7088018823308cc00c41158462006204bc567012d044e450801882173da400c40f183c6006206ccf530031034670780188197194c00c40bd8aee0062056c557003102ae29880188137190c00c40998ace13d2046c6570031022e3218040810b02f4020c08b00820212045c3310c8a0592042c64506360b2c15d40738a22141c1a38d1d0b5a08347c7405d9f120682027c54d0275010600c80410c8a07ec0ec804f00aa3c4431b851305020a0c02e827f035a060c6cb80c9063207ec075818f00ca) (q (ReplayFast.packedGroup 6 0xb4003800b071a01ec0d780088017001c00081791fae37b403f807d0002001c1c680050006032c0938255023205640074009803638aa003c005000600b403a4005811a000e003800b00ea11f400481090c8a19540148503002a3b3400180a904860ca40028d8b05e201b403382ae8017001c32a864508ca002c1c683ef001200a401780030076048c30b8261036a3e8c125847d08f600841fd80a1045a023c069804f044603dc7b980bb03720b9c21085f10f3a0564029801f03d20a942fa841b004600e431881171c85002e0048109000e02540048f23090200c403d4009800e002401b800d015500260058009002200a479c40118012002c003800d024600846ff809507de05fa006c00b0012001c01480130039002e00480070ae201d404a800b005202240e785028017009c2b84009800e0dbc00380090ae21954384802f02760bc4091400980be0184031800700d6002403a809501de140a004c0070032017c6ec806300c201ac04e80070076048c7d1809500420b34014800300e23e8c01f8123002e0034003803b08f6119411180930d4a034c116808f001601e40128391037215ac00883e5042d001e0048007006600ac06080410096030c0848fb900f500ce0158009000e03b4014805d04a900ae004800700e9009e0148ecc801319040048075004e140c1a6803d0b86011a013c009002a000c11d812902de00a403a85f31d9a15c43d1879f0212092c0dc822b004e00d407c826b0d7600ac01980a706bd00ae1a2817c8013000400b8641005600240c28dd91fae37b4032807d109a05647154009800200a4015800900f63b3402540098056000400185930476048c1c68641005217cc1fd80090126034c116817f004a04dc0dc85fb1f12171413580830446160c35e82c7011d002609183fb071a3ee403b80cf001100ae00080c30c82010c76580451f720984233802a808b3c8c00186410052092c04f8419020211a47c481dd01f609c2021c0030492001405f403d9e1601d201dc075006e048a005cd1b000608ec30b8ecd030a18f404785830f1a034c005822c8067139c111838d035e3ee406185be805b032c003400b837200941f9400180520054000800b1bb2042402f801d9e7238aa005c015003a00641408001005a3bdc71580df01623ce40058d92803b032c00a801d0052006400a800700f63764084805f1e72056a017c085003300a400a802f012a0fbc23e80010c3a0a0400c805f01b638ac0d78223045a024c35280250146171401d8033011900ee04e806100c60124232808d1a0a19540dc8099009a14d4199819e80330a0400a802f012a0fbc00c8e491e723bdc0bf4019802a0a04017809507de11f40ed84650002187400c805f01b638ac0d782110446024c116879d02e61a9401280a3078205140248c0f1c4e06cc0524019802a0a0401480011e720062017c015005a01ec0848179090200a400080de805b005400ec61d050206bc00080199dee38aa00ac001002a140c30e81af016a0c3200ac10901e6000604580010172004c20c81ca8027004c140800100ea00dc00a807b05ee365c0ad401580ea3bfc00c40138caa11ec23e808d083a1194000808b012a02e4082852300260fbc00a8eff015a3aac06180870b7e0a043d385691bb6007200ac08b000202e429181050052088c116841b0ad2376c2de40138116000405c841d0502004c028818f05261cc46b8851f002a140c02b801d8826087a00ac3331dfe0d2c00a80a70b66139c05a841b0456040c11083da8033033477b801a80130934063400180120be400040098052002401b8075016e006403b80cd0242030c00dc70b029e05843aa40198052002401b8075016e006c084815a801300a4000828103b6022c30e841d012a1954046847d005a0a2c39c87310e0e35c40048021002604741f78019041e1e74116822301a6064c34a856b008a1dcc25781951306098c499401980423b346ff806300be036c06382f1012d0026045818f0ac60244169803b019a0022000c01900020074045828101ba076c141809500ea02dc01e806100ca3e146ec80db04fa06fc017403d8002006404a8075003a022c14080dd050602dc34c81db0312213403b80cd0242030c385802f8f4e053c0b085d28033000400e808b031a00bc01d83ef00ee0a0c766812101861c2c2318563012200267ab80770242030c30e80090032031c02a806e80330a0400c403b8502076c30e828304fe3b342cc85a103da15c2017c1db017a022c00e83ef00f60b4c2314001803a022c017803b00020fbc040403b8002007401780770076022c06c845d0242030c385403b803a00bc0148f3903b6018405986991099000600e802f050602dc140801d0116036401780011dee1c2a000c08b0502007401786990002063c2b185e900d20b4c26f80cd069600ea017c1db0116187403a827f031e11742cc85a10b520b4c0d7834b018a15c200ec01304f6016408d811d011600bc06886550502006401e828301ba076c30e8083049a016c2f48453003a3bdc063820f042a06fc021807301d6017c1228f390e0901ce03983ca80b7187402c803d011600bc068824d0caa0a0400c80830506035c1f7846101ee158c04882d300123ce47ab834b037e02840a380d500b602bc153830f061236da057c1b705be05bc0b8405980ea) (ReplayFast.packedGroup 0 0x1809b0002001c00480c31f7204240028003005a01ea004c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21453 : (runProg 6 (evenMask 217) (s21453,get4 s21453 0) p21453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h94 h96 h102 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21453 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4562 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1135,(R Z5757 u106 106),Z1135,Z1135⟩,⟨(R Z2344 u110 110),(R Z6923 u95 95),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u128 Z3083 128)⟩,⟨⟨Z228,Z4732,Z228,Z228⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5849,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7142 u95 95),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3465⟩,⟨⟨(R u4 Z561 4),Z5308,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1883 53),(R Z6246 u88 88),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2732 53),(R (R Z7429 u80 80) u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩,⟨⟨Z882,(R Z5498 u91 91),Z882,Z882⟩,⟨(R u121 Z2125 121),Z6732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2914 57),Z4248⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4608,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1208 u32 32),(R Z5773 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2403,(R (R Z6971 u88 88) u92 92),Z2403,Z2403⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z5151 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u15 Z1569 15),Z5869,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2608,(R Z7197 u80 80),Z2608,Z2608⟩,Z3547⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5388,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u102 Z1963 102),(R (R Z6304 u80 80) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2754 53),(R Z7472 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3854⟩,⟨⟨Z966,(R Z5548 u106 106),Z966,Z966⟩,⟨Z2198,(R Z6764 u80 80),Z2198,Z2198⟩,(R u121 Z2938 121),Z4304⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4663,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1310 u30 30),Z5794,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u15 Z2419 15),(R Z7042 u92 92),(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u65 Z415 65),Z5191,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1765,(R Z6042 u80 80),Z1765,Z1765⟩,⟨Z2660,Z7275,Z2660,Z2660⟩,Z3591⟩,⟨⟨(R u15 Z708 15),(R Z5423 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2010,Z6378,Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R Z7582 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3882⟩,⟨⟨(R u68 Z1006 68),Z5576,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2232,(R Z6794 u88 88),Z2232,Z2232⟩,(R u57 Z2956 57),(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4696,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1396,Z5821,Z1396,Z1396⟩,⟨(R Z2452 u79 79),(R Z7075 u80 80),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3341⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5261,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z1831 4),Z6162,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,(R Z7365 u95 95),Z2696,Z2696⟩,Z3719⟩,⟨⟨(R u15 Z724 15),(R Z5475 u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z2052 u38 38),(R Z6592 u95 95),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2847 117),(R Z7784 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4182⟩,⟨⟨(R u117 Z1069 117),Z5730,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2273,Z6896,Z2273,Z2273⟩,(R u57 Z3014 57),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4570 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,(R Z5761 u106 106),Z1154,Z1154⟩,⟨(R u46 Z2349 46),(R Z6933 u80 80),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z275 u78 78),(R Z5078 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u94 Z1533 94),Z5855,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7173 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩,⟨⟨(R u68 Z574 68),Z5312,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6260 u95 95),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2738 117),(R (R Z7439 u80 80) u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩,⟨⟨Z911,(R Z5506 u91 91),Z911,Z911⟩,⟨Z2140,(R Z6736 u88 88),Z2140,Z2140⟩,(R u57 Z2922 57),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u57 Z1248 57),(R Z5777 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2407,(R (R Z6983 u92 92) u95 95),Z2407,Z2407⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z5156 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u15 Z1573 15),Z5962,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2613,Z7221,Z2613,Z2613⟩,Z3566⟩,⟨⟨(R u14 Z653 14),Z5400,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6318 u80 80),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2760 53),(R Z7481 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩,⟨⟨Z970,Z5552,Z970,Z970⟩,⟨Z2214,(R Z6770 u95 95),Z2214,Z2214⟩,(R u121 Z2944 121),Z4311⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4670,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u94 Z1320 94),Z5799,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2429,(R Z7053 u80 80),Z2429,Z2429⟩,(R u128 Z3302 128)⟩,⟨⟨(R u65 Z424 65),Z5207,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1805,Z6102,Z1805,Z1805⟩,⟨Z2665,(R (R Z7295 u80 80) u88 88),Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u15 Z712 15),(R Z5429 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z2018,(R Z6414 u95 95),Z2018,Z2018⟩,⟨(R u53 Z2818 53),Z7618,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3886⟩,⟨⟨(R u53 Z1032 53),Z5584,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2238,(R Z6823 u88 88),Z2238,Z2238⟩,(R u121 Z2977 121),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4708,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1419 u32 32),Z5835,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2456 46),(R Z7080 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3355⟩,⟨⟨Z523,(R Z5274 u106 106),Z523,Z523⟩,⟨(R u4 Z1837 4),Z6178,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2703,(R Z7404 u80 80),Z2703,Z2703⟩,Z3727⟩,⟨⟨(R u15 Z729 15),(R Z5482 u91 91),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u102 Z2060 102),Z6642,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2869,Z7824,Z2869,Z2869⟩,(R Z4194 u91 91)⟩,⟨⟨(R Z1098 u30 30),Z5736,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2278,Z6904,Z2278,Z2278⟩,(R u121 Z3028 121),(R Z4516 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4578 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5765 u106 106),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z6939 u80 80),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z317,(R Z5095 u91 91),Z317,Z317⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5860,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2576,Z7182,Z2576,Z2576⟩,Z3503⟩,⟨⟨Z599,Z5333,Z599,Z599⟩,⟨(R u117 Z1911 117),Z6274,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),(R (R Z7454 u80 80) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3828⟩,⟨⟨Z916,Z5534,Z916,Z916⟩,⟨(R u46 Z2149 46),Z6742,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2930 121),(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4636,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1270 121),(R Z5782 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u15 Z2411 15),(R Z7006 u95 95),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3237⟩,⟨⟨(R u4 Z353 4),Z5175,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1698 65),(R Z5972 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R (R Z7239 u92 92) u95 95),Z2637,Z2637⟩,Z3577⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5410,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6330 u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2783 117),(R Z7510 u88 88),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3873⟩,⟨⟨(R u4 Z980 4),Z5564,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2220,(R (R Z6781 u80 80) u88 88),Z2220,Z2220⟩,(R u57 Z2948 57),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4678,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1347,Z5809,Z1347,Z1347⟩,⟨Z2435,Z7061,Z2435,Z2435⟩,(R u128 Z3307 128)⟩,⟨⟨(R u65 Z431 65),(R Z5219 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1815,Z6116,Z1815,Z1815⟩,⟨Z2669,(R Z7301 u80 80),Z2669,Z2669⟩,Z3641⟩,⟨⟨(R u15 Z716 15),(R (R Z5465 u91 91) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2026,(R (R Z6458 u88 88) u95 95),Z2026,Z2026⟩,⟨(R u53 Z2822 53),(R (R Z7657 u88 88) u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4134⟩,⟨⟨(R u117 Z1053 117),(R Z5710 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2242,Z6875,Z2242,Z2242⟩,(R u57 Z3000 57),Z4380⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4720,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1470 u30 30),Z5840,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,Z7090,Z2463,Z2463⟩,Z3384⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5289,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u68 Z1853 68),(R Z6198 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2716,(R Z7409 u80 80),Z2716,Z2716⟩,Z3739⟩,⟨⟨(R u1 Z814 1),(R Z5487 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2073,Z6678,Z2073,Z2073⟩,(R Z2883 u64 64),Z4218⟩,⟨⟨(R u94 Z1110 94),Z5749,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2292 u106 106),Z6910,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3050 u91 91),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4588 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,(R Z5769 u106 106),Z1186,Z1186⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z6944 u80 80),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z332 u79 79),Z5113,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u15 Z1565 15),Z5865,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2600,(R (R Z7190 u80 80) u88 88),Z2600,Z2600⟩,Z3534⟩,⟨⟨(R u15 Z615 15),(R Z5375 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u102 Z1951 102),Z6286,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2750 117),(R (R Z7459 u80 80) u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3835⟩,⟨⟨Z940,(R Z5544 u106 106),Z940,Z940⟩,⟨Z2189,Z6748,Z2189,Z2189⟩,(R u121 Z2934 121),Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4656,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1282 u91 91),(R Z5786 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2415,Z7022,Z2415,Z2415⟩,(R u128 Z3291 128)⟩,⟨⟨Z387,Z5186,Z387,Z387⟩,⟨(R Z1734 u38 38),Z6022,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2647,(R Z7259 u95 95),Z2647,Z2647⟩,Z3583⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z5415,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z2002,(R Z6342 u80 80),Z2002,Z2002⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7544,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3877⟩,⟨⟨(R u4 Z987 4),Z5569,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2224,(R Z6787 u80 80),Z2224,Z2224⟩,(R u57 Z2952 57),(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4688,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1363,Z5815,Z1363,Z1363⟩,⟨Z2444,(R Z7068 u80 80),Z2444,Z2444⟩,(R u128 Z3311 128)⟩,⟨⟨Z464,Z5228,Z464,Z464⟩,⟨(R u4 Z1822 4),Z6138,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,(R (R Z7334 u88 88) u95 95),Z2677,Z2677⟩,Z3696⟩,⟨⟨(R u15 Z720 15),(R (R Z5470 u91 91) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2030,(R Z6501 u92 92),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R (R Z7703 u92 92) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4164⟩,⟨⟨(R u117 Z1062 117),Z5718,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2254,Z6888,Z2254,Z2254⟩,(R u57 Z3010 57),Z4396⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4724,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u94 Z1478 94),Z5845,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2472,(R (R Z7109 u88 88) u95 95),Z2472,Z2472⟩,Z3428⟩,⟨⟨(R u4 Z554 4),Z5296,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1860 68),Z6226,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),(R Z7418 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R Z5492 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2089 57),Z6718,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z2896 128),Z4234⟩,⟨⟨(R Z1125 u88 88),(R Z5753 u106 106),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2321,Z6915,Z2321,Z2321⟩,(R Z3073 u64 64),(R Z4556 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4563 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1137,(R Z5758 u106 106),Z1137,Z1137⟩,⟨(R Z2345 u110 110),Z6927,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u128 Z3084 128)⟩,⟨⟨(R Z251 u38 38),Z5071,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5850,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7155,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3467⟩,⟨⟨(R u4 Z563 4),Z5309,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1885 53),(R Z6248 u88 88),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R (R Z7431 u80 80) u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩,⟨⟨Z885,(R Z5502 u91 91),Z885,Z885⟩,⟨(R u121 Z2126 121),(R Z6733 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2918 57),Z4249⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1235,(R Z5774 u106 106),Z1235,Z1235⟩,⟨Z2404,(R (R Z6973 u88 88) u95 95),Z2404,Z2404⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R u4 Z340 4),(R Z5153 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u15 Z1570 15),Z5871,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2609,(R Z7199 u80 80),Z2609,Z2609⟩,Z3550⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5395,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u102 Z1966 102),(R (R Z6306 u80 80) u92 92),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2755 53),(R Z7474 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3858⟩,⟨⟨(R Z967 u91 91),(R Z5549 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2207,Z6765,Z2207,Z2207⟩,(R u121 Z2940 121),Z4306⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4664,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1311 u30 30),Z5795,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u15 Z2420 15),(R Z7044 u95 95),(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u65 Z418 65),Z5192,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1776,(R Z6044 u80 80),Z1776,Z1776⟩,⟨Z2661,Z7280,Z2661,Z2661⟩,Z3593⟩,⟨⟨(R u15 Z709 15),(R Z5424 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z2011,Z6394,Z2011,Z2011⟩,⟨(R u53 Z2809 53),(R Z7583 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3883⟩,⟨⟨(R u68 Z1012 68),Z5579,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2233,(R Z6797 u95 95),Z2233,Z2233⟩,(R u121 Z2973 121),(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4700,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1398,Z5822,Z1398,Z1398⟩,⟨(R Z2453 u79 79),(R Z7076 u80 80),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3351⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5269 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1833 4),Z6172,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,(R Z7367 u95 95),Z2697,Z2697⟩,Z3721⟩,⟨⟨(R u15 Z725 15),(R Z5476 u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u102 Z2057 102),(R Z6594 u95 95),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2848 117),(R Z7788 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4184⟩,⟨⟨Z1070,Z5731,Z1070,Z1070⟩,⟨Z2274,Z6898,Z2274,Z2274⟩,(R u57 Z3015 57),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4572 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,(R Z5762 u106 106),Z1155,Z1155⟩,⟨(R u46 Z2351 46),(R (R Z6934 u80 80) u88 88),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u128 Z3095 128)⟩,⟨⟨Z281,Z5081,Z281,Z281⟩,⟨(R u94 Z1535 94),Z5856,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7176 u88 88),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨(R u68 Z581 68),(R Z5321 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6262,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2740 117),(R (R Z7441 u80 80) u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3823⟩,⟨⟨Z913,(R Z5507 u91 91),Z913,Z913⟩,⟨(R u46 Z2141 46),(R Z6737 u92 92),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z2927 57),Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4622,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1253 57),(R Z5778 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u15 Z2408 15),(R Z6985 u92 92),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z347 4),Z5163,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u1 Z1663 1),Z5966,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R (R Z7227 u88 88) u92 92),Z2623,Z2623⟩,Z3570⟩,⟨⟨(R u14 Z654 14),Z5401,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u102 Z1973 102),(R Z6322 u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2762 53),(R Z7486 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3864⟩,⟨⟨(R u4 Z973 4),Z5559,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2215,Z6774,Z2215,Z2215⟩,(R u121 Z2945 121),Z4312⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4672,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u94 Z1331 94),Z5800,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2430,(R Z7056 u88 88),Z2430,Z2430⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u65 Z427 65),(R Z5208 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1808,Z6106,Z1808,Z1808⟩,⟨Z2666,(R (R Z7296 u80 80) u92 92),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u15 Z713 15),(R Z5430 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2021,Z6430,Z2021,Z2021⟩,⟨(R u53 Z2819 53),(R (R (R Z7634 u88 88) u92 92) u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4122⟩,⟨⟨(R u53 Z1036 53),Z5585,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2239,(R Z6851 u95 95),Z2239,Z2239⟩,(R u121 Z2979 121),(R Z4365 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4714,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1420 u32 32),Z5836,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2458 46),(R Z7083 u88 88),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3357⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5275 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u4 Z1838 4),Z6182,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2713,(R Z7405 u80 80),Z2713,Z2713⟩,Z3729⟩,⟨⟨(R u15 Z731 15),(R Z5483 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z2068 102),Z6646,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2878,Z7825,Z2878,Z2878⟩,Z4198⟩,⟨⟨(R Z1100 u30 30),Z5737,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2289 u106 106),(R Z6905 u88 88),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 Z3036 121),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4582 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1178 u88 88),(R Z5766 u106 106),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z6940 u80 80),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z328 u79 79),(R Z5100 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u94 Z1544 94),Z5861,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2581,Z7185,Z2581,Z2581⟩,Z3505⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5339,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u117 Z1913 117),Z6276,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R (R Z7455 u80 80) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3829⟩,⟨⟨Z917,Z5535,Z917,Z917⟩,⟨Z2151,Z6743,Z2151,Z2151⟩,(R u121 Z2931 121),Z4282⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4642,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5783 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2412,(R Z7007 u95 95),Z2412,Z2412⟩,(R u128 Z3243 128)⟩,⟨⟨(R u68 Z361 68),Z5176,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1706,(R Z5982 u88 88),Z1706,Z1706⟩,⟨Z2639,(R Z7242 u92 92),Z2639,Z2639⟩,Z3579⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5411,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1977,(R Z6332 u80 80),Z1977,Z1977⟩,⟨(R u117 Z2784 117),(R (R Z7513 u92 92) u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩,⟨⟨(R u4 Z982 4),Z5566,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2221,(R (R Z6782 u80 80) u92 92),Z2221,Z2221⟩,(R u57 Z2949 57),(R (R Z4332 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4680,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1348,Z5812,Z1348,Z1348⟩,⟨Z2438,Z7062,Z2438,Z2438⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z436,(R Z5220 u91 91),Z436,Z436⟩,⟨Z1816,Z6118,Z1816,Z1816⟩,⟨Z2670,(R Z7302 u80 80),Z2670,Z2670⟩,Z3684⟩,⟨⟨(R u15 Z717 15),(R (R Z5466 u91 91) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2027,(R Z6470 u88 88),Z2027,Z2027⟩,⟨(R u117 Z2833 117),(R Z7662 u88 88),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4150 u106 106)⟩,⟨⟨(R u117 Z1056 117),(R Z5714 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2243,Z6884,Z2243,Z2243⟩,(R u57 Z3001 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4721,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1471 u30 30),Z5841,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u46 Z2465 46),Z7092,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3413⟩,⟨⟨Z546,Z5290,Z546,Z546⟩,⟨(R u68 Z1854 68),Z6206,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,(R (R Z7412 u80 80) u92 92),Z2717,Z2717⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5488 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2076,Z6682,Z2076,Z2076⟩,(R u128 Z2890 128),Z4226⟩,⟨⟨(R u94 Z1119 94),Z5750,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2293,Z6911,Z2293,Z2293⟩,Z3052,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1189,(R Z5770 u106 106),Z1189,Z1189⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z6947 u88 88),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z333 u79 79),Z5114,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1566,Z5866,Z1566,Z1566⟩,⟨Z2601,(R (R Z7191 u80 80) u92 92),Z2601,Z2601⟩,Z3536⟩,⟨⟨Z644,(R Z5378 u106 106),Z644,Z644⟩,⟨(R u102 Z1954 102),(R Z6294 u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2751 117),(R Z7468 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩,⟨⟨Z941,(R Z5545 u106 106),Z941,Z941⟩,⟨Z2193,(R Z6749 u80 80),Z2193,Z2193⟩,(R u121 Z2935 121),Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4658,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,(R Z5787 u106 106),Z1288,Z1288⟩,⟨(R u15 Z2416 15),Z7024,(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u1 Z389 1),Z5188,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u102 Z1744 102),Z6034,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2648,(R Z7260 u95 95),Z2648,Z2648⟩,Z3585⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z5416,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z2003,Z6350,Z2003,Z2003⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7567 u88 88) u92 92),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3879⟩,⟨⟨(R u4 Z989 4),Z5570,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2225,(R Z6788 u80 80),Z2225,Z2225⟩,(R u57 Z2953 57),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4690,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1364,Z5816,Z1364,Z1364⟩,⟨(R Z2449 u79 79),(R (R Z7070 u80 80) u88 88),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3317⟩,⟨⟨(R Z487 u78 78),Z5232,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u4 Z1825 4),Z6142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,(R Z7340 u88 88),Z2679,Z2679⟩,Z3710⟩,⟨⟨(R u15 Z721 15),(R (R Z5471 u91 91) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2036,(R Z6510 u92 92),Z2036,Z2036⟩,⟨(R u117 Z2844 117),(R Z7712 u92 92),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4166⟩,⟨⟨(R u117 Z1064 117),Z5721,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2264,(R Z6889 u88 88),Z2264,Z2264⟩,(R u57 Z3011 57),Z4398⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4726,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u94 Z1479 94),Z5846,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u128 Z2486 128),(R Z7113 u88 88),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3460⟩,⟨⟨(R u4 Z555 4),Z5297,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1862 68),(R Z6234 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩,⟨⟨(R u65 Z854 65),(R Z5493 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),(R Z6719 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z2899 128),Z4238⟩,⟨⟨Z1129,(R Z5754 u106 106),Z1129,Z1129⟩,⟨Z2334,(R Z6917 u80 80),Z2334,Z2334⟩,(R Z3074 u64 64),(R Z4558 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4564 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R Z5759 u106 106),Z1151,Z1151⟩,⟨(R Z2346 u110 110),Z6929,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3086⟩,⟨⟨(R u102 Z264 102),Z5072,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5851,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7160,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩,⟨⟨(R u4 Z564 4),Z5310,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1887 53),(R Z6250 u92 92),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩,⟨⟨Z888,(R Z5504 u91 91),Z888,Z888⟩,⟨(R u121 Z2128 121),Z6734,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2920 57),Z4250⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4614,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5775 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u15 Z2405 15),(R Z6976 u88 88),(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R u4 Z341 4),(R Z5154 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1571,Z5872,Z1571,Z1571⟩,⟨Z2610,(R Z7200 u80 80),Z2610,Z2610⟩,Z3563⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5396,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u102 Z1969 102),(R (R Z6314 u80 80) u95 95),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2757 53),(R Z7476 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩,⟨⟨(R Z968 u91 91),(R Z5550 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2210,(R Z6767 u88 88),Z2210,Z2210⟩,(R u121 Z2942 121),Z4308⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4666,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1313 u30 30),Z5797,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u15 Z2421 15),Z7048,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u65 Z421 65),(R Z5193 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1782,(R Z6054 u88 88),Z1782,Z1782⟩,⟨Z2662,Z7284,Z2662,Z2662⟩,Z3594⟩,⟨⟨(R u15 Z710 15),(R Z5425 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2012,(R Z6402 u88 88),Z2012,Z2012⟩,⟨(R u53 Z2810 53),(R Z7586 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3884⟩,⟨⟨Z1023,Z5582,Z1023,Z1023⟩,⟨Z2236,(R Z6809 u95 95),Z2236,Z2236⟩,(R u121 Z2974 121),(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4702,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1415 u32 32),Z5830,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2454,(R Z7077 u80 80),Z2454,Z2454⟩,Z3352⟩,⟨⟨(R u15 Z512 15),(R Z5270 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1834 4),(R Z6174 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,(R (R Z7399 u80 80) u88 88),Z2699,Z2699⟩,Z3722⟩,⟨⟨(R u15 Z727 15),(R Z5480 u91 91),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z2058 102),Z6622,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2857,Z7818,Z2857,Z2857⟩,Z4186⟩,⟨⟨Z1076,Z5734,Z1076,Z1076⟩,⟨Z2275,Z6901,Z2275,Z2275⟩,(R u121 Z3026 121),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4574 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z5763 u106 106),Z1167,Z1167⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R Z6935 u80 80) u92 92),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u15 Z301 15),Z5087,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5858,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7177 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨(R u68 Z587 68),(R Z5325 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6270,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2741 117),(R (R Z7442 u80 80) u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3826⟩,⟨⟨Z914,(R Z5508 u91 91),Z914,Z914⟩,⟨Z2145,(R Z6739 u95 95),Z2145,Z2145⟩,(R u57 Z2928 57),Z4272⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4624,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1254 57),(R Z5779 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2409,(R Z7003 u95 95),Z2409,Z2409⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z351 4),Z5165,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1689 65),Z5968,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R (R Z7229 u88 88) u95 95),Z2634,Z2634⟩,Z3574⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z5402,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6326 u80 80),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2780 117),(R (R Z7501 u88 88) u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3866⟩,⟨⟨(R u4 Z976 4),Z5562,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2216,Z6776,Z2216,Z2216⟩,Z2946,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4674,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1338 u92 92),Z5801,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2432,(R Z7057 u92 92),Z2432,Z2432⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u65 Z428 65),(R Z5215 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1813,(R Z6110 u80 80),Z1813,Z1813⟩,⟨Z2667,(R (R Z7298 u80 80) u95 95),Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u15 Z714 15),(R Z5456 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨(R u53 Z2820 53),(R (R Z7641 u88 88) u92 92),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4126⟩,⟨⟨(R u53 Z1038 53),Z5586,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2240,(R Z6853 u95 95),Z2240,Z2240⟩,(R u121 Z2981 121),(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4716,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1447,Z5837,Z1447,Z1447⟩,⟨Z2459,(R Z7086 u95 95),Z2459,Z2459⟩,Z3359⟩,⟨⟨(R Z543 u91 91),(R Z5276 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6188 u88 88),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2714,(R Z7406 u80 80),Z2714,Z2714⟩,Z3730⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z5485 u91 91),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u102 Z2070 102),Z6654,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2880 u64 64),Z7834,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4210⟩,⟨⟨(R Z1101 u30 30),Z5746,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2290 u106 106),(R Z6906 u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z3037 121),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4584 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5767 u106 106),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u46 Z2360 46),(R Z6941 u80 80),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z329 u79 79),(R Z5101 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5862,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2582,(R Z7188 u80 80),Z2582,Z2582⟩,Z3528⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5371,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u117 Z1914 117),Z6282,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R (R Z7456 u80 80) u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩,⟨⟨Z935,(R Z5542 u106 106),Z935,Z935⟩,⟨(R u46 Z2154 46),Z6745,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z2932 121),Z4286⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4644,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),(R Z5784 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,Z7019,Z2413,Z2413⟩,(R u128 Z3245 128)⟩,⟨⟨(R u68 Z367 68),Z5177,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1712,(R Z5986 u92 92),Z1712,Z1712⟩,⟨Z2645,(R Z7243 u92 92),Z2645,Z2645⟩,Z3581⟩,⟨⟨(R u14 Z663 14),Z5413,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1984,(R Z6338 u80 80),Z1984,Z1984⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7520 u92 92),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3875⟩,⟨⟨(R u4 Z984 4),Z5567,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2222,(R (R Z6784 u80 80) u95 95),Z2222,Z2222⟩,(R u57 Z2950 57),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4682,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1349,Z5813,Z1349,Z1349⟩,⟨Z2439,Z7065,Z2439,Z2439⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z440,(R Z5221 u91 91),Z440,Z440⟩,⟨Z1817,(R Z6122 u88 88),Z1817,Z1817⟩,⟨Z2671,(R Z7304 u80 80),Z2671,Z2671⟩,Z3691⟩,⟨⟨(R u15 Z718 15),(R (R Z5467 u91 91) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z2028,(R Z6486 u88 88),Z2028,Z2028⟩,⟨(R u117 Z2835 117),(R Z7673 u88 88),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4158⟩,⟨⟨(R u117 Z1058 117),(R Z5715 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2245,Z6885,Z2245,Z2245⟩,(R u57 Z3002 57),Z4390⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4722,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1472 u30 30),Z5842,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u46 Z2467 46),Z7093,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3417⟩,⟨⟨(R u4 Z548 4),Z5291,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1857 68),Z6214,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2718,(R (R Z7414 u80 80) u95 95),Z2718,Z2718⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z5490 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2081,Z6713,Z2081,Z2081⟩,Z2891,Z4228⟩,⟨⟨(R u94 Z1120 94),Z5751,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2294 u106 106),Z6912,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3068,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u32 32),(R Z5771 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2401,(R Z6950 u95 95),Z2401,Z2401⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z334,(R Z5149 u106 106),Z334,Z334⟩,⟨(R u15 Z1567 15),Z5867,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2602,(R (R Z7193 u80 80) u95 95),Z2602,Z2602⟩,Z3539⟩,⟨⟨Z645,(R Z5379 u106 106),Z645,Z645⟩,⟨(R u102 Z1957 102),(R Z6298 u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2752 117),(R Z7469 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩,⟨⟨Z956,(R Z5546 u106 106),Z956,Z956⟩,⟨Z2194,(R Z6753 u92 92),Z2194,Z2194⟩,(R u121 Z2936 121),Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4661,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1291,(R Z5788 u106 106),Z1291,Z1291⟩,⟨(R u15 Z2417 15),Z7028,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u1 Z395 1),Z5189,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u102 Z1750 102),Z6036,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2649,(R Z7262 u95 95),Z2649,Z2649⟩,Z3586⟩,⟨⟨(R u15 Z706 15),Z5417,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2007,(R Z6358 u92 92),Z2007,Z2007⟩,⟨Z2806,(R Z7576 u88 88),Z2806,Z2806⟩,Z3880⟩,⟨⟨(R u4 Z990 4),Z5571,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2226,(R Z6790 u80 80),Z2226,Z2226⟩,(R u57 Z2954 57),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4692,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1365,Z5819,Z1365,Z1365⟩,⟨(R Z2450 u79 79),(R (R Z7071 u80 80) u92 92),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3331⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5233,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z1827 4),Z6146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R (R Z7344 u92 92) u95 95),Z2693,Z2693⟩,Z3716⟩,⟨⟨(R u15 Z722 15),(R (R Z5472 u91 91) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2038,(R Z6526 u92 92),Z2038,Z2038⟩,⟨(R u117 Z2845 117),(R Z7779 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4174⟩,⟨⟨(R u117 Z1065 117),Z5724,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2267,(R Z6892 u95 95),Z2267,Z2267⟩,(R u57 Z3012 57),Z4406⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4728,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u94 Z1481 94),Z5847,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u128 Z2488 128),(R (R Z7119 u92 92) u95 95),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3462⟩,⟨⟨(R u4 Z557 4),Z5302,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1863 68),(R Z6236 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩,⟨⟨Z859,(R Z5495 u91 91),Z859,Z859⟩,⟨(R u121 Z2121 121),(R Z6722 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z2902 128),Z4242⟩,⟨⟨Z1132,(R Z5755 u106 106),Z1132,Z1132⟩,⟨Z2336,(R Z6920 u88 88),Z2336,Z2336⟩,(R Z3075 u64 64),(R Z4560 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4566 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,(R Z5760 u106 106),Z1153,Z1153⟩,⟨Z2347,(R Z6932 u80 80),Z2347,Z2347⟩,(R u128 Z3089 128)⟩,⟨⟨(R u102 Z270 102),Z5077,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u94 Z1531 94),Z5852,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7164,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨(R u4 Z566 4),Z5311,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6258 u95 95),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2737 117),(R (R Z7438 u80 80) u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩,⟨⟨Z908,(R Z5505 u91 91),Z908,Z908⟩,⟨Z2138,Z6735,Z2138,Z2138⟩,(R u57 Z2921 57),Z4251⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4616,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5776 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2406,(R Z6979 u88 88),Z2406,Z2406⟩,Z3211⟩,⟨⟨(R u4 Z345 4),(R Z5155 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u15 Z1572 15),Z5958,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2611,(R Z7206 u95 95),Z2611,Z2611⟩,Z3564⟩,⟨⟨(R Z650 u78 78),Z5399,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z6316 u80 80) u95 95),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2758 53),(R Z7480 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3860⟩,⟨⟨(R Z969 u91 91),Z5551,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2212,(R Z6768 u92 92),Z2212,Z2212⟩,(R u121 Z2943 121),Z4310⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4668,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u94 Z1319 94),Z5798,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2428,Z7050,Z2428,Z2428⟩,(R u128 Z3301 128)⟩,⟨⟨(R u65 Z422 65),Z5194,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1803,Z6092,Z1803,Z1803⟩,⟨Z2663,(R Z7293 u80 80),Z2663,Z2663⟩,Z3595⟩,⟨⟨(R u15 Z711 15),(R Z5428 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2014,(R Z6406 u92 92),Z2014,Z2014⟩,⟨(R u53 Z2817 53),(R Z7599 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3885⟩,⟨⟨(R u53 Z1027 53),Z5583,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2237,(R (R Z6820 u88 88) u95 95),Z2237,Z2237⟩,(R u121 Z2976 121),(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4704,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1418,Z5833,Z1418,Z1418⟩,⟨(R u46 Z2455 46),(R Z7079 u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3353⟩,⟨⟨Z517,(R Z5271 u106 106),Z517,Z517⟩,⟨(R u4 Z1836 4),(R Z6176 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,(R (R Z7402 u80 80) u95 95),Z2701,Z2701⟩,Z3724⟩,⟨⟨(R u15 Z728 15),(R Z5481 u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z2059 102),Z6634,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2859,Z7821,Z2859,Z2859⟩,Z4190⟩,⟨⟨Z1088,Z5735,Z1088,Z1088⟩,⟨Z2276,(R Z6902 u80 80),Z2276,Z2276⟩,(R u121 Z3027 121),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4576 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5764 u106 106),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u46 Z2354 46),(R (R Z6937 u80 80) u95 95),(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z304,(R (R Z5092 u91 91) u106 106),Z304,Z304⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5859,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨Z2560,(R Z7179 u95 95),Z2560,Z2560⟩,Z3500⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5326 u91 91),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u117 Z1909 117),Z6272,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R (R Z7453 u80 80) u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3827⟩,⟨⟨Z915,(R Z5532 u106 106),Z915,Z915⟩,⟨(R u46 Z2147 46),Z6741,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2929 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4634,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1268 121),(R Z5780 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u15 Z2410 15),(R Z7004 u95 95),(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z352 4),Z5170,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1694 65),(R Z5970 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z7235 u88 88),Z2635,Z2635⟩,Z3575⟩,⟨⟨(R u14 Z657 14),Z5407,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6328 u80 80),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7503 u88 88) u95 95),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3868⟩,⟨⟨(R u4 Z978 4),Z5563,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2217,(R Z6779 u80 80),Z2217,Z2217⟩,(R u57 Z2947 57),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4676,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1346,Z5805,Z1346,Z1346⟩,⟨Z2433,(R Z7059 u95 95),Z2433,Z2433⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u65 Z430 65),(R Z5217 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,⟨Z2668,(R Z7300 u80 80),Z2668,Z2668⟩,Z3632⟩,⟨⟨(R u15 Z715 15),(R Z5458 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z2025,(R (R Z6450 u88 88) u92 92),Z2025,Z2025⟩,⟨(R u53 Z2821 53),(R (R Z7655 u88 88) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u53 Z1039 53),(R Z5709 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2241,Z6871,Z2241,Z2241⟩,(R Z2998 u106 106),(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4718,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1469 u30 30),Z5838,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,Z7087,Z2461,Z2461⟩,Z3373⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5284,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u68 Z1851 68),(R Z6190 u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R Z7408 u80 80),Z2715,Z2715⟩,Z3735⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5486 u91 91),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u102 Z2071 102),Z6666,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2881 u64 64),Z7835,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4214 u106 106)⟩,⟨⟨(R u94 Z1107 94),Z5748,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2291 u106 106),(R Z6908 u95 95),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 Z3039 121),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4586 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5768 u106 106),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z6943 u80 80),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z330,(R Z5105 u106 106),Z330,Z330⟩,⟨Z1564,Z5864,Z1564,Z1564⟩,⟨Z2585,(R Z7189 u80 80),Z2585,Z2585⟩,Z3531⟩,⟨⟨(R u14 Z609 14),(R Z5374 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u117 Z1917 117),Z6284,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R (R Z7458 u80 80) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3833⟩,⟨⟨Z938,(R Z5543 u106 106),Z938,Z938⟩,⟨Z2160,Z6746,Z2160,Z2160⟩,(R u121 Z2933 121),Z4288⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4648,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1280 121),(R Z5785 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u15 Z2414 15),Z7020,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u68 Z373 68),Z5182,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1726,Z5998,Z1726,Z1726⟩,⟨Z2646,(R Z7246 u92 92),Z2646,Z2646⟩,Z3582⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z5414,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z2001,(R Z6340 u80 80),Z2001,Z2001⟩,⟨(R u117 Z2786 117),(R Z7534 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩,⟨⟨(R u4 Z986 4),Z5568,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2223,(R Z6786 u80 80),Z2223,Z2223⟩,(R u57 Z2951 57),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4686,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1358,Z5814,Z1358,Z1358⟩,⟨Z2441,Z7066,Z2441,Z2441⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u14 Z459 14),(R Z5225 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1818,(R Z6134 u95 95),Z1818,Z1818⟩,⟨Z2674,(R Z7305 u80 80),Z2674,Z2674⟩,Z3694⟩,⟨⟨(R u15 Z719 15),(R (R Z5469 u91 91) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2029,(R (R Z6498 u92 92) u95 95),Z2029,Z2029⟩,⟨(R u117 Z2836 117),(R (R Z7699 u92 92) u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4162⟩,⟨⟨(R u117 Z1059 117),Z5717,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2248,(R Z6886 u80 80),Z2248,Z2248⟩,(R u57 Z3003 57),Z4394⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4723,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1473,Z5844,Z1473,Z1473⟩,⟨(R u46 Z2469 46),(R Z7098 u95 95),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3422⟩,⟨⟨(R u4 Z551 4),Z5295,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1859 68),Z6222,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R Z7417 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5491 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2086 57),(R Z6716 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z2893 128),Z4230⟩,⟨⟨(R u94 Z1122 94),Z5752,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2295,Z6914,Z2295,Z2295⟩,Z3072,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4606,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1207 u32 32),(R Z5772 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2402,Z6952,Z2402,Z2402⟩,Z3158⟩,⟨⟨(R u4 Z335 4),(R Z5150 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1568,Z5868,Z1568,Z1568⟩,⟨Z2607,(R Z7196 u80 80),Z2607,Z2607⟩,Z3540⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5380 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u102 Z1962 102),(R (R Z6302 u80 80) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2753,(R Z7471 u80 80),Z2753,Z2753⟩,Z3841⟩,⟨⟨(R Z964 u91 91),(R Z5547 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2196,(R Z6755 u95 95),Z2196,Z2196⟩,(R u121 Z2937 121),Z4302⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4662,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1302,Z5789,Z1302,Z1302⟩,⟨Z2418,(R Z7038 u80 80),Z2418,Z2418⟩,(R u128 Z3296 128)⟩,⟨⟨(R u1 Z398 1),Z5190,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u106 106),Z6040,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,(R Z7263 u95 95),Z2659,Z2659⟩,Z3589⟩,⟨⟨(R u15 Z707 15),(R (R Z5421 u91 91) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2008,(R Z6366 u95 95),Z2008,Z2008⟩,⟨(R u53 Z2807 53),(R (R Z7579 u92 92) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩,⟨⟨(R u68 Z999 68),Z5575,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2228,(R Z6791 u80 80),Z2228,Z2228⟩,(R u57 Z2955 57),(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4694,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1367,Z5820,Z1367,Z1367⟩,⟨(R Z2451 u79 79),(R (R Z7073 u80 80) u95 95),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3337⟩,⟨⟨(R Z490 u106 106),Z5234,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u4 Z1828 4),Z6150,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,(R Z7364 u95 95),Z2694,Z2694⟩,Z3718⟩,⟨⟨(R u15 Z723 15),(R Z5473 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2047,(R Z6581 u95 95),Z2047,Z2047⟩,⟨(R u117 Z2846 117),(R Z7782 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4178⟩,⟨⟨(R u117 Z1067 117),Z5725,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2268,Z6894,Z2268,Z2268⟩,(R u57 Z3013 57),Z4410⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4730,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1499 u95 95),Z5848,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u128 Z2497 128),(R Z7123 u92 92),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3463⟩,⟨⟨(R u4 Z560 4),Z5306,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1864 68),Z6238,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),(R (R Z7428 u80 80) u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩,⟨⟨Z864,(R Z5497 u91 91),Z864,Z864⟩,⟨(R u121 Z2123 121),Z6726,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2908 u88 88),Z4246⟩,⟨⟨Z1134,(R Z5756 u106 106),Z1134,Z1134⟩,⟨(R Z2342 u110 110),(R Z6921 u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3076,(R Z4561 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21453 ok21453)
