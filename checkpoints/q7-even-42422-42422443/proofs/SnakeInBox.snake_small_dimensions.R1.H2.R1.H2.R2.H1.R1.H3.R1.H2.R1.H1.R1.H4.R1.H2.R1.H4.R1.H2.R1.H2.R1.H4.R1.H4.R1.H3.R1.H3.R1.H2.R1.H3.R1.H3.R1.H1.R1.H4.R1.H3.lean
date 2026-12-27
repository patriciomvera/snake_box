import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457325) (lf 7674701296663068655630) (lf 155653)) (node (lf 8338730055520019054755) (lf 116554675683335) (lf 792724797909237798) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 102261024309302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 137999044542490) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1646737) (lf 3473749) (lf 999880487445430292) (lf 1646737)) (node (lf 3020251171) (lf 126452763705446) (lf 8117504242315940200504) (lf 3020251171)) (node (lf 12249124504285802479628) (lf 981886979791339578) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 892971) (lf 124806918275128) (lf 892971) (lf 892971))) (node (node (lf 3422724115) (lf 3441021) (lf 8560117995003019984918) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 8412679162496524402732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206597) (lf 1035944470984310868) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395718072385586) (lf 1130525567025397852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707979) (lf 1035926879402246196) (lf 8191102054232423186464) (lf 50031738707979)) (node (lf 1405154423310975000) (lf 981880384734838830) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584816600607743361050) (lf 1022438071088152588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 68727329235005) (lf 5534689832924518449166) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1204359) (lf 3408183) (lf 8560280120191559106574) (lf 1204359)) (node (lf 125906229502117) (lf 117656670437462) (lf 8191210143922015158310) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 116556554731574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 87967574491168) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3539291) (lf 8560280123490093989908) (lf 11476787339)) (node (lf 26941055131661) (lf 6862972516317008347180) (lf 1044942872669356092) (lf 26941055131661)) (node (lf 7583965257) (lf 102262903799866) (lf 7583965257) (lf 7583965257)) (node (lf 1958091) (lf 124807857881148) (lf 1958091) (lf 1958091))) (node (node (lf 10182981044251920580612) (lf 954857684640038917) (lf 8191246163922941165590) (lf 10182981044251920580612)) (node (lf 3691405331) (lf 1035922479812231212) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215052822) (lf 117656200904790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056518695862450) (lf 7231790286609372577804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805747853) (lf 119855827861558) (lf 972865486348320800) (lf 10805747853)) (node (lf 105015911211163) (lf 98963563135028) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555817045) (lf 1022431474152505358) (lf 53332555817045) (lf 53332555817045)) (node (lf 3260675) (lf 7305586271203111387150) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3195197) (lf 720657308266528788) (lf 1351813)) (node (lf 96218610196643) (lf 119855693922394) (lf 936845484885508144) (lf 96218610196643)) (node (lf 5973286981) (lf 8322285622) (lf 5973286981) (lf 5973286981)) (node (lf 61029942616103) (lf 1022424878559035428) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5301985295) (lf 3424615) (lf 720658407778156566) (lf 5301985295)) (node (lf 130303739076749) (lf 837764092583657516) (lf 8117504245614475083838) (lf 130303739076749)) (node (lf 5839151123) (lf 126450683084878) (lf 5839151123) (lf 5839151123)) (node (lf 8389500973) (lf 1022435875420307518) (lf 8389500973) (lf 8389500973))) (node (node (lf 83573018345606) (lf 95666437537838) (lf 8560009910810986151962) (lf 83573018345606)) (node (lf 64325524299797) (lf 837765192095285294) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191327264458147414166) (lf 126452293746784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 7674566187574735667212) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612439) (lf 954865384644313146) (lf 8560181050895361425440) (lf 6375612439)) (node (lf 4228341807) (lf 954862083492184116) (lf 4228341807) (lf 4228341807)) (node (lf 6510338139) (lf 1022431474555158548) (lf 6510338139) (lf 6510338139)) (node (lf 3293453) (lf 6125039686479826386958) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3260743) (lf 7674593213570546450452) (lf 335889)) (node (lf 3825606697) (lf 8926494816) (lf 8191327243009885143088) (lf 3825606697)) (node (lf 647243) (lf 1035930175722340410) (lf 647243) (lf 647243)) (node (lf 57731273498697) (lf 1022438072832983078) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 3457393) (lf 8117315072439892623382) (lf 5436088337)) (node (lf 105015240155303) (lf 837764097147093036) (lf 8191327255104513048646) (lf 105015240155303)) (node (lf 48933972254741) (lf 963886876946251860) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040902830) (lf 1044959921408114758) (lf 16040902830) (lf 16040902830))) (node (node (lf 10805780631) (lf 95666572345390) (lf 7231979445490303877146) (lf 10805780631)) (node (lf 31339772796967) (lf 1026916379263615022) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210304249880) (lf 1022395190134030348) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2007257) (lf 7674674273965792755724) (lf 2007257) (lf 2007257))) (node (node (lf 10551960982613441822734) (lf 125353251864654) (lf 8560081973902582349860) (lf 10551960982613441822734)) (node (lf 1515697) (lf 1035926877187604532) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1022424877619511318) (lf 8523604047) (lf 8523604047)) (node (lf 3211553) (lf 8117315068041846112270) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 8560145012202737745934) (lf 155659)) (node (lf 55528894308389) (lf 116557158940756) (lf 8191147093527231856678) (lf 55528894308389)) (node (lf 125908377215173) (lf 102263037575222) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944727638820388896) (lf 1130517866014703642) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7379454317793767374980) (lf 3490135) (lf 7969849205141493235732) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 8322416647) (lf 8560262128882793775160) (lf 3959775243)) (node (lf 44535523106831) (lf 981886981804605498) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 1022431476971077688) (lf 811083) (lf 811083))) (node (node (lf 10403094675) (lf 3359103) (lf 1044917583901851670) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 8412697176895033917484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406036) (lf 981902372954128470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007251) (lf 5460875833932270125068) (lf 2007251) (lf 2007251))) (node (node (lf 12550627467) (lf 98964502642693) (lf 7674638256163890004000) (lf 12550627467)) (node (lf 12416622761) (lf 1026916380874407982) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350171) (lf 1022399588314824718) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675216444) (lf 7674512145478718750734) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335435) (lf 3522871) (lf 6789077440436839301140) (lf 1335435)) (node (lf 8412526040113556504708) (lf 117656670568534) (lf 8560181054193896308774) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1035945568885194806) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 1022425977802244128) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 6789095455934860443670) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 783720900679024684) (lf 999913472794427452) (lf 26941055082509)) (node (lf 1712328) (lf 116554675683406) (lf 1712328) (lf 1712328)) (node (lf 2056363) (lf 124809065988156) (lf 2056363) (lf 2056363))) (node (node (lf 12147925139) (lf 963864887183458348) (lf 8191327228716233981974) (lf 12147925139)) (node (lf 12550824099) (lf 94566456721452) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 119855223930970) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 5903633720499123699724) (lf 8389566517) (lf 8389566517))) (node (node (lf 87971266199692) (lf 9060483126) (lf 7674701306558673305632) (lf 87971266199692)) (node (lf 1126002723126591642) (lf 7822257255745224917044) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605909) (lf 1044959917650018318) (lf 68725718605909) (lf 68725718605909)) (node (lf 3547567) (lf 8191029986742780477454) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3547567) (lf 7969714097152671875092) (lf 188423)) (node (lf 8486285992611741450374) (lf 119855693938778) (lf 1044931877553012784) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 125352647884854) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1022438072698765348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 79174434898054) (lf 3211625) (lf 7969714098252183502870) (lf 79174434898054)) (node (lf 1062946280693907596) (lf 981879282806997036) (lf 8191345265104976052286) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1035953265466703950) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 1044959920871243838) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 95666571952174) (lf 7010555466210603302938) (lf 1253401)) (node (lf 101716973740197) (lf 95663954509870) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 1035953266137808996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7231862344203410636812) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127759) (lf 1035930177802911802) (lf 8560226086891635212320) (lf 1812127759)) (node (lf 69823216672815) (lf 954862085371232308) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 1130525562193559572) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 7010483402019495477262) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598057) (lf 3391821) (lf 792714902304587796) (lf 598057)) (node (lf 11879653543) (lf 8926511200) (lf 936849882932019256) (lf 11879653543)) (node (lf 14698504387) (lf 8043735281518988918842) (lf 14698504387) (lf 14698504387)) (node (lf 108807456308923179341512744) (lf 96763667513392) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456911) (lf 3359091) (lf 792716001816215574) (lf 11879456911)) (node (lf 105015105872015) (lf 1026915279751987244) (lf 8117540284307098763344) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 981901274516242516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 1022438075651555408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 98965106835508) (lf 8191210137324945391642) (lf 12416393365)) (node (lf 65424767508519) (lf 7896161322331974303790) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384921) (lf 1022405085738827788) (lf 14564384921) (lf 14564384921)) (node (lf 16443449529) (lf 936825693676208140) (lf 16443449529) (lf 16443449529))) (node (node (lf 1297089471455625232) (lf 8926396494) (lf 8560118002699601379364) (lf 1297089471455625232)) (node (lf 4765294659) (lf 8486529193584326639668) (lf 4765294659) (lf 4765294659)) (node (lf 1827030) (lf 1022435872735952918) (lf 1827030) (lf 1827030)) (node (lf 3457315) (lf 7674638246268285353998) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 7674737325460087685134) (lf 548883)) (node (lf 99517145063587) (lf 116557293256788) (lf 8117396146029278461990) (lf 99517145063587)) (node (lf 1026937276495052932) (lf 7516831798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811043) (lf 1130524463084568602) (lf 811043) (lf 811043))) (node (node (lf 2885787659) (lf 3277145) (lf 8191237155624174780436) (lf 2885787659)) (node (lf 11611234443) (lf 8456634375) (lf 882809985133166652) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 102262903668794) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 1130525564609478712) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3473791) (lf 8117423158830949711894) (lf 12013723795)) (node (lf 11879686313) (lf 1026915279752134700) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 117655261151318) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 6493893502061884063756) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868939) (lf 102263507337270) (lf 7010591498306157215776) (lf 120409073868939)) (node (lf 1531963) (lf 95665834033198) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1022408384407977998) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 5682272792713718054926) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597603) (lf 3277113) (lf 8117243013746342936596) (lf 1597603)) (node (lf 30239724216359) (lf 117656670683222) (lf 828759092486406192) (lf 30239724216359)) (node (lf 1035945575462789254) (lf 119853210615862) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 130307497435301) (lf 1022439171941974048) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9731940491) (lf 3375461) (lf 7674539171474529533974) (lf 9731940491)) (node (lf 90673421238059478307651620) (lf 7822230229749414133804) (lf 1044956066809086012) (lf 90673421238059478307651620)) (node (lf 14027391120) (lf 981902372551442510) (lf 14027391120) (lf 14027391120)) (node (lf 7584194661) (lf 122052435230780) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295441557) (lf 94564442800135) (lf 6493974574551758274586) (lf 14295441557)) (node (lf 33538661834789) (lf 7822230230848925761582) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 119855089844314) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007269) (lf 7010438364923710062604) (lf 2007269) (lf 2007269))) (node (node (lf 120956615032972) (lf 7516635143) (lf 8560145022098342395936) (lf 120956615032972)) (node (lf 68723570860077) (lf 837768494254080052) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 1022408384810631188) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 6789095451536813932558) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3178821) (lf 6493992585651732906004) (lf 1237127)) (node (lf 1384489) (lf 125353386082400) (lf 8117450194722365145136) (lf 1384489)) (node (lf 15638012103) (lf 126452293746742) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 1022418281623388198) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3359083) (lf 8117306065240637866006) (lf 1140973581)) (node (lf 26941189349391) (lf 94566456148012) (lf 7969930296323065118788) (lf 26941189349391)) (node (lf 14430134467) (lf 126452159529038) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1022438074846249028) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893719) (lf 1026916381478387758) (lf 7674674281662374150170) (lf 5972893719)) (node (lf 134702591025301) (lf 7822257252446690033710) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 125352782200932) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 8191102043237306908684) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375563279) (lf 116557158711374) (lf 8191345248612301635616) (lf 6375563279)) (node (lf 12819316910) (lf 963869283820683316) (lf 12819316910) (lf 12819316910)) (node (lf 69825364451415) (lf 1022407285433204758) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 8117288046444081840142) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3359055) (lf 7010591491709087449108) (lf 1384583)) (node (lf 12416524453) (lf 125353251962980) (lf 7674701319752812838968) (lf 12416524453)) (node (lf 6241787973) (lf 954865383100809274) (lf 6241787973) (lf 6241787973)) (node (lf 15638257865) (lf 1022425978875985968) (lf 15638257865) (lf 15638257865))) (node (node (lf 14026940557) (lf 3252619) (lf 8117360108436166410262) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 7896161321232462676012) (lf 8560289163674697580624) (lf 8781442908838841073806)) (node (lf 119311307530437) (lf 1035944469373648980) (lf 119311307530437) (lf 119311307530437)) (node (lf 958547) (lf 1022439175163199568) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 981883680853491717) (lf 8191327230915257237530) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 954858786836348974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1022418279878557708) (lf 1794139) (lf 1794139)) (node (lf 15638143161) (lf 7674728317161321299980) (lf 15638143161) (lf 15638143161))) (node (node (lf 2617548835) (lf 9060712526) (lf 990882084149493796) (lf 2617548835)) (node (lf 14161584323) (lf 1035926878664048692) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051105) (lf 1130525562327777302) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260709) (lf 7010591488410552565774) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 8117504219226196017166) (lf 1204357)) (node (lf 125906229436579) (lf 116557293273172) (lf 999890383050080294) (lf 125906229436579)) (node (lf 56630687899719) (lf 116554675683382) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 1022408385615937568) (lf 1859747) (lf 1859747))) (node (node (lf 10403029131) (lf 3391835) (lf 8191291198819703324692) (lf 10403029131)) (node (lf 12550758563) (lf 8456732679) (lf 999903577189630012) (lf 12550758563)) (node (lf 6510223439) (lf 1026922978078392378) (lf 6510223439) (lf 6510223439)) (node (lf 1941707) (lf 138001460478012) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 810742494416699399) (lf 8117450180428713984022) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 94566456492076) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1026938370301657174) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 8190993956846249820172) (lf 2056371) (lf 2056371))) (node (node (lf 14832378011) (lf 116557158711350) (lf 8191183119025716002848) (lf 14832378011)) (node (lf 94905178124558541550600218) (lf 954862082686631988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 124804099702798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 6789077437138304417806) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 303109) (lf 3440955) (lf 8191048004439824875540) (lf 303109)) (node (lf 88859811084653856798556166) (lf 119855827910746) (lf 8560118009296671146032) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 119855223881782) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1171471) (lf 3506533) (lf 8559982887014198624278) (lf 1171471)) (node (lf 95119232770189) (lf 8412526040109193527340) (lf 7674737351848366751806) (lf 95119232770189)) (node (lf 6107603027) (lf 117656200593486) (lf 6107603027) (lf 6107603027)) (node (lf 8389501029) (lf 127558583386172) (lf 8389501029) (lf 8389501029))) (node (node (lf 3691192343) (lf 94565516541959) (lf 7231844337501482516506) (lf 3691192343)) (node (lf 33538930286613) (lf 8412526041208705155118) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 125352647884896) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 8191029985643268849676) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128795) (lf 8926511158) (lf 8191237162221244547104) (lf 4228128795)) (node (lf 1564735) (lf 98963563331636) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 124804502355988) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7969687072256372719630) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3342661) (lf 8191093040436098662420) (lf 204807)) (node (lf 7046766631) (lf 8926396512) (lf 8117504237917893689392) (lf 7046766631)) (node (lf 14564335817) (lf 954865381221711930) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022424878693253158) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731789) (lf 3285391) (lf 747680005542428694) (lf 2214731789)) (node (lf 34637770711055) (lf 837764095133827116) (lf 8191345268403510935620) (lf 34637770711055)) (node (lf 1744981) (lf 8456732750) (lf 1744981) (lf 1744981)) (node (lf 8523735119) (lf 1022431477910601798) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 95665833492487) (lf 936833390257602586) (lf 3825475609)) (node (lf 1098979476296319124) (lf 837765196524503086) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103971162662587912732344344) (lf 126452293927014) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798361) (lf 7231916387398939181068) (lf 16577798361) (lf 16577798361))) (node (node (lf 6375858199) (lf 119855693643854) (lf 6789194542823244169252) (lf 6375858199)) (node (lf 12819243169) (lf 981883682330198068) (lf 12819243169) (lf 12819243169)) (node (lf 8523604059) (lf 82470016352278) (lf 8523604059) (lf 8523604059)) (node (lf 3162395) (lf 738668408241160206) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1384581) (lf 3260753) (lf 8191183112428646236180) (lf 1384581)) (node (lf 15637881001) (lf 125352782102535) (lf 7674728341350577111096) (lf 15637881001)) (node (lf 6241689613) (lf 963872581281824826) (lf 6241689613) (lf 6241689613)) (node (lf 1049465172316979368) (lf 999895880944042032) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674674279463350894614) (lf 7674638256168252850316)) (node (lf 1450033) (lf 954857686519414828) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 1026937270790029396) (lf 121510599237829) (lf 121510599237829)) (node (lf 974899) (lf 1022439175700070488) (lf 974899) (lf 974899))) (node (node (lf 3959644171) (lf 98964972765236) (lf 8117306070738196004896) (lf 3959644171)) (node (lf 31339772813353) (lf 963865986091106350) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909905947) (lf 1022424876948422668) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007707) (lf 8117504218126684389388) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 963886874261880839) (lf 8191210142822503530532) (lf 12013838499)) (node (lf 1613893) (lf 98964503232564) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 1022408385213284378) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227943) (lf 855761998687207438) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3522861) (lf 7969849201842958352398) (lf 90119)) (node (lf 1351717) (lf 116557293027412) (lf 7674638259462424887334) (lf 1351717)) (node (lf 117111478853827) (lf 1035930175722176566) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517664) (lf 1022424877887946778) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1384601) (lf 3490133) (lf 1044916484390223892) (lf 1384601)) (node (lf 3959791659) (lf 126452897923174) (lf 8191291218610912624696) (lf 3959791659)) (node (lf 12249124504285399777292) (lf 8486484160886587736122) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 909411) (lf 1022421581366280248) (lf 909411) (lf 909411))) (node (node (lf 5570207763) (lf 3473789) (lf 855766396733718550) (lf 5570207763)) (node (lf 91882494582086001678942224) (lf 963864886579478572) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510330671253) (lf 116556554960980) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023669) (lf 1044959922884509788) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426299748362) (lf 98964972896308) (lf 8560036935707285307424) (lf 10404369013426299748362)) (node (lf 12416622761) (lf 95665028595758) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825607806998102042) (lf 1022439170599796748) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68726792364093) (lf 5903624714399380570126) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335431) (lf 3424567) (lf 8560289127390813863950) (lf 1335431)) (node (lf 6641602578041397330052) (lf 117656804655190) (lf 8560145025396877279270) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 116556688949302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 124805307662368) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3318163) (lf 8560289130689348747284) (lf 13624270987)) (node (lf 24741897609229) (lf 7822203208151649861676) (lf 936857579513495612) (lf 24741897609229)) (node (lf 7584096337) (lf 102263038017594) (lf 7584096337) (lf 7584096337)) (node (lf 1958059) (lf 114355853721660) (lf 1958059) (lf 1958059))) (node (node (lf 83418980840614172431630340) (lf 954857687928700972) (lf 7969930271034297679894) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 1035922480751755308) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1026940568519573594) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157))) (node (node (lf 14832378005) (lf 6442893317) (lf 990879885126238240) (lf 14832378005)) (node (lf 1126004372998078634) (lf 98964368441396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321755) (lf 1022435872199081998) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 7674521152677973508110) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1613957) (lf 3244349) (lf 7010483405318030360596) (lf 1613957)) (node (lf 127005338443943) (lf 119855089664007) (lf 972874282441343024) (lf 127005338443943)) (node (lf 7047028805) (lf 8456503350) (lf 7047028805) (lf 7047028805)) (node (lf 65427989127239) (lf 1022425978070679588) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81605370723237347941498886) (lf 3457383) (lf 7010483406417541988374) (lf 81605370723237347941498886)) (node (lf 792728653582860428) (lf 94563234922540) (lf 8191291221909447508030) (lf 792728653582860428)) (node (lf 6107586627) (lf 7516979278) (lf 6107586627) (lf 6107586627)) (node (lf 892973) (lf 1022438074443595838) (lf 892973) (lf 892973))) (node (node (lf 963853893275631750) (lf 95666571755566) (lf 8191102050933888303130) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 95662746550318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 8322416736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 8117288045344570212364) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128783) (lf 102261024309253) (lf 7969930276531855818784) (lf 4228128783)) (node (lf 69823216705583) (lf 8412670159695316156468) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690001999) (lf 1130517865612050452) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 6493974567954688507918) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3293511) (lf 8191102047635353419796) (lf 598033)) (node (lf 7046832169) (lf 8322285575) (lf 8191345257408394657840) (lf 7046832169)) (node (lf 614467) (lf 102262098214970) (lf 614467) (lf 614467)) (node (lf 62129454243913) (lf 1130525563401519142) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436219409) (lf 3482023) (lf 8191102048734865047574) (lf 5436219409)) (node (lf 97318524477583) (lf 954857684640317484) (lf 8560262136579375169606) (lf 97318524477583)) (node (lf 51132995510293) (lf 981901273442500692) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 98964972421172) (lf 7674701303260138422298) (lf 12416393367)) (node (lf 34638441930791) (lf 1035923578652573742) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384981) (lf 1022398488668962828) (lf 14564384981) (lf 14564384981)) (node (lf 2007225) (lf 8191183108030599725068) (lf 2007225) (lf 2007225))) (node (node (lf 1318945) (lf 125353386082382) (lf 7674674287159932289060) (lf 1318945)) (node (lf 1515681) (lf 98963563479092) (lf 1515681) (lf 1515681)) (node (lf 14967062742) (lf 1022425977131155478) (lf 14967062742) (lf 14967062742)) (node (lf 3244321) (lf 8191102044336818536462) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 7305793436785970806798) (lf 286731)) (node (lf 55528894341157) (lf 116556554731525) (lf 8560081975002093977638) (lf 55528894341157)) (node (lf 954873085387358340) (lf 116553870327862) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 827491) (lf 1022435873004388378) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3178841) (lf 8117423157731438084116) (lf 1138699)) (node (lf 11745468587) (lf 9060712560) (lf 8191345261806441168952) (lf 11745468587)) (node (lf 61029271347279) (lf 1026922976333529146) (lf 61029271347279) (lf 61029271347279)) (node (lf 811051) (lf 1130517868027969592) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 3383707) (lf 7231979443291280621590) (lf 12013707411)) (node (lf 11879702701) (lf 981879284283686956) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 981902374027870294) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007219) (lf 5534662810227242549260) (lf 2007219) (lf 2007219))) (node (node (lf 14698111115) (lf 98964973010996) (lf 7969786161343779700768) (lf 14698111115)) (node (lf 12416622745) (lf 1026916381008625710) (lf 12416622745) (lf 12416622745)) (node (lf 121510733439131) (lf 1022401787338113038) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050138345532) (lf 8117234003248553295886) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597579) (lf 3178809) (lf 7010438369321756573716) (lf 1597579)) (node (lf 8412526040113757855876) (lf 117656670666838) (lf 8191291208715307974694) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 117655261069366) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134705812644037) (lf 1022431475360464928) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1155085) (lf 3473761) (lf 693636810013884438) (lf 1155085)) (node (lf 33538393350157) (lf 783720901618548780) (lf 990910671452045372) (lf 33538393350157)) (node (lf 14027391120) (lf 1026937269984591950) (lf 14027391120) (lf 14027391120)) (node (lf 1663147) (lf 120952923586620) (lf 1663147) (lf 1663147))) (node (node (lf 14295408787) (lf 981879285692973100) (lf 8191345243114743496726) (lf 14295408787)) (node (lf 12550824083) (lf 810743594062610478) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1026940569324912730) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 6051207673089068548108) (lf 7852564565) (lf 7852564565))) (node (node (lf 990879889287708812) (lf 125353251864630) (lf 7969849211738563002400) (lf 990879889287708812)) (node (lf 9224227823600260169882) (lf 8043618184630142189620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 1022399588717477908) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 8559964868217642598414) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3359043) (lf 8117288049742616723476) (lf 319495)) (node (lf 1035920284480454790) (lf 119855223881735) (lf 7969849220534656024624) (lf 1035920284480454790)) (node (lf 13490512069) (lf 125352782102582) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 1022439172210409508) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 95667176464518) (lf 3260777) (lf 8117288050842128351254) (lf 95667176464518)) (node (lf 1062944631225090188) (lf 94564442882092) (lf 8560289153779092930622) (lf 1062944631225090188)) (node (lf 14295916739) (lf 125352647884878) (lf 14295916739) (lf 14295916739)) (node (lf 7584211047) (lf 1022425980218163268) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 954858787440328750) (lf 7674638252865355120666) (lf 1677910037)) (node (lf 101716973740181) (lf 95665028251694) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1035953266943115364) (lf 1777753) (lf 1777753)) (node (lf 13798732086115580952630) (lf 7305649320498383061004) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 4228079639) (lf 1035930177937129530) (lf 8117540257918819696672) (lf 4228079639)) (node (lf 8523341879) (lf 954862085505450036) (lf 8523341879) (lf 8523341879)) (node (lf 6510338127) (lf 1044959918052671508) (lf 6510338127) (lf 6510338127)) (node (lf 3277077) (lf 7231844330904412749838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014184452) (lf 3440973) (lf 7674638249566820237332) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 8456503303) (lf 990893079265771576) (lf 12416524455)) (node (lf 14698504331) (lf 954865382027067450) (lf 14698504331) (lf 14698504331)) (node (lf 13282128667113555558440) (lf 124806381404208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14026940559) (lf 3391859) (lf 7010555464011580047382) (lf 14026940559)) (node (lf 131403384938639) (lf 94565516820524) (lf 8191327260602071187536) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 981901275321548884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312604388730732592) (lf 990906275485941840) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877013) (lf 954862085975212084) (lf 8560145018799807512602) (lf 14563877013)) (node (lf 34638307581975) (lf 8043735274921919152174) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 1022407284762116108) (lf 14564368585) (lf 14564368585)) (node (lf 1908953) (lf 999876089398919180) (lf 1908953) (lf 1908953))) (node (node (lf 1319065) (lf 9060614222) (lf 855774093315112996) (lf 1319065)) (node (lf 97322144410151951708749891) (lf 1026919679409291316) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967062742) (lf 1022438071759241238) (lf 14967062742) (lf 14967062742)) (node (lf 3178789) (lf 7969786151448175050766) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 8117459183229922230286) (lf 548899)) (node (lf 125905424130211) (lf 116556688949253) (lf 8191183122324250886182) (lf 125905424130211)) (node (lf 1026937276696404100) (lf 8322138166) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876195) (lf 1130525562596212762) (lf 1876195) (lf 1876195))) (node (node (lf 5033271307) (lf 3293529) (lf 8191246162823429537812) (lf 5033271307)) (node (lf 11745452195) (lf 9060728944) (lf 936853181466918972) (lf 11745452195)) (node (lf 100949364644900102929465358) (lf 102263037886522) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 1044959920468590648) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3506559) (lf 8191210135125922136086) (lf 14161207443)) (node (lf 11879686289) (lf 1035922479141093420) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 117656066457686) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 639588116927201292) (lf 2023603) (lf 2023603))) (node (node (lf 981886983751221386) (lf 102263641554998) (lf 7674674284960909033504) (lf 981886983751221386)) (node (lf 34638710399003) (lf 95665968250926) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 1022413881966198798) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 5903633721598635327502) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 8191029990041315360788) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 117656200593415) (lf 7674674293757002055728) (lf 56628540137507)) (node (lf 1035945575395639430) (lf 1026940568519524406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 134705543946405) (lf 1130525562998865952) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11610988683) (lf 3391845) (lf 7969687076654419230742) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 7896017206044386557996) (lf 1044957166320730172) (lf 90673421238059478307651596)) (node (lf 14027391120) (lf 117654187327566) (lf 14027391120) (lf 14027391120)) (node (lf 8389533805) (lf 124809468690492) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295670933) (lf 1026915281966759980) (lf 6789122479731647971354) (lf 14295670933)) (node (lf 33538661834773) (lf 7896017207143898185774) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441649815) (lf 119855224062042) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 7231799293808627335180) (lf 2007253) (lf 2007253))) (node (node (lf 120957017686156) (lf 9060614198) (lf 7305793446681575456800) (lf 120957017686156)) (node (lf 68723570810925) (lf 837768495193604148) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369941) (lf 1022413882368851988) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 7010456380421731205134) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3195205) (lf 7010501419716539875348) (lf 1368199)) (node (lf 2751782949) (lf 126450683084805) (lf 7674737344151785357360) (lf 2751782949)) (node (lf 14027399365) (lf 8322416694) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 91266109374502) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731791) (lf 3391851) (lf 8191093041535610290198) (lf 2214731791)) (node (lf 34637904994343) (lf 837764093925867564) (lf 8191291225207982391364) (lf 34637904994343)) (node (lf 14430134419) (lf 126452293746766) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 1022439174357893188) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 95666438012974) (lf 8191183115727181119514) (lf 2214797333)) (node (lf 134702322458773) (lf 837765194645454894) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 125352782299236) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023657) (lf 8560036924712169029644) (lf 2023657) (lf 2023657))) (node (node (lf 6375858203) (lf 116557292929102) (lf 8560280130087163756576) (lf 6375858203)) (node (lf 12819308721) (lf 963869284760207412) (lf 12819308721) (lf 12819308721)) (node (lf 6376087639) (lf 1022408384944848918) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 8191075022739054264334) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3408207) (lf 7674674278363839266836) (lf 1646727)) (node (lf 15637749925) (lf 125351842578439) (lf 8117423177522647384120) (lf 15637749925)) (node (lf 5436383245) (lf 954865383906115642) (lf 5436383245) (lf 5436383245)) (node (lf 15638257833) (lf 1022431476434206768) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879587985) (lf 3309943) (lf 8191147084731138834454) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 8043735273822407524396) (lf 8191345279398627213400) (lf 8781505959783715651726)) (node (lf 119311307530389) (lf 116555749523540) (lf 119311307530389) (lf 119311307530389)) (node (lf 958515) (lf 1130525566220091472) (lf 958515) (lf 958515))) (node (node (lf 7969822190145161576596) (lf 981883683739484212) (lf 8191345245313766752282) (lf 7969822190145161576596)) (node (lf 93696104730989123407757334) (lf 954858786970566702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52233044189267) (lf 76972458213388) (lf 52233044189267) (lf 52233044189267)) (node (lf 1108019664322756792) (lf 8191237151226128269324) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 2886000675) (lf 8926511182) (lf 999889283538452516) (lf 2886000675)) (node (lf 13624729795) (lf 1035926878798266420) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1044959918186889238) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309861) (lf 7674674275065304383502) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8191291195521168441358) (lf 1335429)) (node (lf 99517413531813) (lf 981902375437156438) (lf 1044926379994873894) (lf 99517413531813)) (node (lf 56630687948871) (lf 1026937269984591926) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 792721501991600160) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3440987) (lf 8560226080294565445652) (lf 11476770955)) (node (lf 12550758539) (lf 9060728956) (lf 1044939574134423612) (lf 12550758539)) (node (lf 7583965263) (lf 1035930176393625658) (lf 7583965263) (lf 7583965263)) (node (lf 1941675) (lf 107758783856700) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 810742499986800684) (lf 8191237156723686408214) (lf 1220629)) (node (lf 3959857203) (lf 1026915280557473836) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 1026938371241181270) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 10403094669) (lf 116557292929078) (lf 8560118000500578123808) (lf 10403094669)) (node (lf 94905178115550791936065562) (lf 981883680853508148) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 1022424877082640398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 675618013457858574) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3473723) (lf 8559982885914686996500) (lf 565253)) (node (lf 88859811120682653817520134) (lf 1035947770123173978) (lf 855780690384879664) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 125351037239350) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 1022418281489170468) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3154255887) (lf 3539301) (lf 6125039690877872898070) (lf 3154255887)) (node (lf 97318390243469) (lf 810742498443296812) (lf 8117459209618201296958) (lf 97318390243469)) (node (lf 5704933395) (lf 119853210615886) (lf 5704933395) (lf 5704933395)) (node (lf 893029) (lf 1022424880303865918) (lf 893029) (lf 893029))) (node (node (lf 5838921751) (lf 94566926483500) (lf 7674566195271317061658) (lf 5838921751)) (node (lf 64325524332597) (lf 810743597954924590) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804653068439) (lf 125352782102624) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443416757) (lf 6493974566855176880140) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375612443) (lf 9060728886) (lf 8560172043696106668064) (lf 6375612443)) (node (lf 34638576148527) (lf 98964368638004) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 1130507970007253012) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 8117261024846317568014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335879) (lf 3162439) (lf 6494001592850987663380) (lf 335879)) (node (lf 3288670245) (lf 7516979207) (lf 8191291214212866113584) (lf 3288670245)) (node (lf 15638077641) (lf 981886979388588090) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3375473) (lf 7305658333195195957270) (lf 3288473613)) (node (lf 61027123585063) (lf 8412553061706957799468) (lf 8117504250012521594950) (lf 61027123585063)) (node (lf 51132995625029) (lf 8043744303011894837332) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523735087) (lf 1022435875957178438) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 95665967710213) (lf 972862187813437466) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 837765196658720814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438565912) (lf 8456732784) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577798329) (lf 7674638245168773726220) (lf 16577798329) (lf 16577798329))) (node (node (lf 6375858191) (lf 119855827861582) (lf 792723698397610020) (lf 6375858191)) (node (lf 1564849) (lf 981883683135504436) (lf 1564849) (lf 1564849)) (node (lf 69825364418639) (lf 124804636573718) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490079) (lf 8191093037137563779086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646725) (lf 3375445) (lf 8560117993903508357140) (lf 1646725)) (node (lf 8560118009301034123428) (lf 125353386295396) (lf 7674737348549831868472) (lf 8560118009301034123428)) (node (lf 12249124504285802479684) (lf 963872582355566650) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 909421) (lf 1130525564072607792) (lf 909421) (lf 909421))) (node (node (lf 1204243) (lf 3375485) (lf 7969822184643240591382) (lf 1204243)) (node (lf 62125695688749) (lf 954857687324721196) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510599237781) (lf 1026937271595335764) (lf 121510599237781) (lf 121510599237781)) (node (lf 811091) (lf 1130525566756962392) (lf 811091) (lf 811091))) (node (node (lf 6107127819) (lf 98962489376775) (lf 8191093047033168429088) (lf 6107127819)) (node (lf 31339772813337) (lf 963865986225324078) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961290) (lf 1022425976460066828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 8191291194421656813580) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 963886877550231636) (lf 8191246171619522560036) (lf 11476983971)) (node (lf 6778560579) (lf 102259816349750) (lf 6778560579) (lf 6778560579)) (node (lf 53332555800609) (lf 1022418280818081818) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309863) (lf 999877188910546958) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3359023) (lf 8117423154432903200782) (lf 155655)) (node (lf 29140078338083) (lf 1026937272199315540) (lf 7969786164642314584102) (lf 29140078338083)) (node (lf 125907571876035) (lf 102262098051126) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944728738600452128) (lf 1022425977399590938) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1646745) (lf 3408215) (lf 7231979442191768993812) (lf 1646745)) (node (lf 3959808043) (lf 8322416645) (lf 8560226100085774745656) (lf 3959808043)) (node (lf 12249124504285802430476) (lf 981886980865081402) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 909387) (lf 1130507972423172152) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 3506557) (lf 990874387568099350) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 963864886713696300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 116556689178708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056437) (lf 1044959923018727518) (lf 2056437) (lf 2056437))) (node (node (lf 12550627475) (lf 98964972994612) (lf 792721499374354464) (lf 12550627475)) (node (lf 12416622745) (lf 95665833902126) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350227) (lf 1130525561656688652) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347548) (lf 666610814203101198) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597575) (lf 3473719) (lf 5903633724897170210836) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1026938371710943318) (lf 8191237165519779430438) (lf 8412490009117514285188)) (node (lf 118210990497987) (lf 981902372551442486) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076771388835266596) (lf 1022421579755667488) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3375457) (lf 5903651740395191353366) (lf 11476885643)) (node (lf 33538124898317) (lf 8043564137036567134252) (lf 972891874627551292) (lf 33538124898317)) (node (lf 62128917192777) (lf 102263038115898) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859787) (lf 124808529051708) (lf 1859787) (lf 1859787))) (node (node (lf 10182981059645083369476) (lf 954857684640038919) (lf 8117504223624242528278) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 94566322405420) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 119854284406874) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 8191020978444014092300) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832377997) (lf 8926265398) (lf 999887084515196960) (lf 14832377997)) (node (lf 1126004372998078618) (lf 98964502659124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057755) (lf 1022438071222370318) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 7969669057857863204878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3309885) (lf 7231844334202947633172) (lf 1105927)) (node (lf 127005338427555) (lf 119855828140122) (lf 990888681219260464) (lf 127005338427555)) (node (lf 5973352521) (lf 1035953265466703926) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 1022431475628900388) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 96216999387275) (lf 3539303) (lf 7231844335302459260950) (lf 96216999387275)) (node (lf 1062946280693907620) (lf 954857684640120876) (lf 8117540274411494113342) (lf 1062946280693907620)) (node (lf 6107586579) (lf 8322285646) (lf 6107586579) (lf 6107586579)) (node (lf 15906676909) (lf 1130524465500487742) (lf 15906676909) (lf 15906676909))) (node (node (lf 117657945956486) (lf 837765197128482862) (lf 8560036932408750424090) (lf 117657945956486)) (node (lf 93091568007182266614972436) (lf 963865983540707374) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 8456634464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8191075021639542636556) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612431) (lf 102263507648570) (lf 8117504229121800667168) (lf 6375612431)) (node (lf 8523341883) (lf 8486457135990288580660) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 1022435872601735188) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 6789122473134578204686) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3342663) (lf 8560036929110215540756) (lf 335897)) (node (lf 7046897705) (lf 9060712544) (lf 8560289146082511536176) (lf 7046897705)) (node (lf 745547) (lf 102262903521338) (lf 745547) (lf 745547)) (node (lf 62129454243881) (lf 1044959919260631078) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731956877) (lf 3506545) (lf 8560036930209727168534) (lf 9731956877)) (node (lf 105015240155279) (lf 981879282807193644) (lf 8191345269503022563398) (lf 105015240155279)) (node (lf 102762974726248130400632900) (lf 8412697198885266473044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 1130522267685158992) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877015) (lf 98965106638900) (lf 7969849208440028119066) (lf 14563877015)) (node (lf 34638441930775) (lf 95665028448302) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441764505) (lf 1022399588180606988) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443580633) (lf 8560117989505461846028) (lf 16443580633) (lf 16443580633))) (node (node (lf 6509830169) (lf 126452763508814) (lf 8117396144929766834212) (lf 6509830169)) (node (lf 1450145) (lf 98964368785460) (lf 1450145) (lf 1450145)) (node (lf 14967062742) (lf 1022431474689376278) (lf 14967062742) (lf 14967062742)) (node (lf 3277089) (lf 792711603769704462) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3522863) (lf 7674728318260832927758) (lf 548875)) (node (lf 88253503491431971867082756) (lf 116557159039060) (lf 828753594928267302) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 6443089974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 1130522264061280282) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3211609) (lf 8191210134026410508308) (lf 1006739467)) (node (lf 11611234467) (lf 8456634373) (lf 8560280143281303289912) (lf 11611234467)) (node (lf 52232238784527) (lf 1035930175722487866) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007691) (lf 1022435875017654328) (lf 1007691) (lf 1007691))) (node (node (lf 14161191059) (lf 3408255) (lf 7674701301061115166742) (lf 14161191059)) (node (lf 11879702697) (lf 981879285088993324) (lf 11879702697) (lf 11879702697)) (node (lf 9003002017000365523092) (lf 981902374833176662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056439) (lf 5903597691702104670220) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 98964502642695) (lf 8117360113933724549152) (lf 14698373275)) (node (lf 1515689) (lf 1035923579323858990) (lf 1515689) (lf 1515689)) (node (lf 121510733373595) (lf 1022405085873045518) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 8191020979543525720078) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3211577) (lf 7674521155976508391444) (lf 1335443)) (node (lf 1368103) (lf 117656804884566) (lf 8560226090190170095654) (lf 1368103)) (node (lf 1035937878814244998) (lf 117656066375734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 134705812644005) (lf 1022435873407041568) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3020038157) (lf 3490145) (lf 7010456384819777716246) (lf 3020038157)) (node (lf 33538124849165) (lf 810742494550982700) (lf 999917870841004092) (lf 33538124849165)) (node (lf 14027391120) (lf 116556554731598) (lf 14027391120) (lf 14027391120)) (node (lf 9224444023323630321834) (lf 124809334456380) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 117110136283283) (lf 981879282806915079) (lf 8560280124589605617686) (lf 117110136283283)) (node (lf 837768498751226002) (lf 6862999539014284247086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 1035947768579670106) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 6124994649384040972300) (lf 7852564533) (lf 7852564533))) (node (node (lf 120957017735316) (lf 7516635141) (lf 8117423164328507850784) (lf 120957017735316)) (node (lf 33539064504365) (lf 837768493180338228) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321749) (lf 1022405086275698708) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 5903651735997144842254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3424579) (lf 8191075026037589147668) (lf 581639)) (node (lf 1035923583082487942) (lf 119855828156506) (lf 8117423173124600873008) (lf 1035923583082487942)) (node (lf 14027399367) (lf 126451354222646) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288199) (lf 1044959919126413348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95667109314694) (lf 3309929) (lf 8191075027137100775446) (lf 95667109314694)) (node (lf 1062946280693858444) (lf 1026915279751790636) (lf 7674737355146901635140) (lf 1062946280693858444)) (node (lf 14295916691) (lf 125352782102606) (lf 14295916691) (lf 14295916691)) (node (lf 8523751535) (lf 1022431477776384068) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 963865986695086126) (lf 8191147086930162090010) (lf 2214797335)) (node (lf 99517816152213) (lf 95665833558062) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 1035953267077333092) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 7674584201973245181964) (lf 2023655) (lf 2023655))) (node (node (lf 6375563287) (lf 102263507779642) (lf 8191327234213792120864) (lf 6375563287)) (node (lf 8523341871) (lf 8043744285419708792884) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1022401787874983958) (lf 8523620447) (lf 8523620447)) (node (lf 3293461) (lf 7674566188674247294990) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3457357) (lf 8117360107336654782484) (lf 1187975)) (node (lf 15637749927) (lf 9060728928) (lf 999900278654730296) (lf 15637749927)) (node (lf 119860392116362) (lf 8412670162993851039802) (lf 119860392116362) (lf 119860392116362)) (node (lf 13282160193960214593576) (lf 138000520937520) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10805715085) (lf 3424627) (lf 7674638250666331865110) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 94566322126892) (lf 8560262142076933308496) (lf 7010555477762724118670)) (node (lf 102762974726248130400518164) (lf 981901275455766612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974965) (lf 1130524466708447312) (lf 974965) (lf 974965))) (node (node (lf 12416458905) (lf 954862082686615559) (lf 8117504225823265783834) (lf 12416458905)) (node (lf 93694038668630720082395158) (lf 954858784957300782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 1022408384273760268) (lf 14564368537) (lf 14564368537)) (node (lf 1908921) (lf 7969849200743446724620) (lf 1908921) (lf 1908921))) (node (node (lf 1319057) (lf 8322138117) (lf 882795691481989156) (lf 1319057)) (node (lf 13356277955) (lf 1026919679543509044) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051161) (lf 1130524462816133142) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195173) (lf 8117360104038119899150) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 8191246159524894654478) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 116557159055444) (lf 8560118003799113007142) (lf 99517413499043)) (node (lf 1630279) (lf 8456355894) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 1044959918455324698) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3342681) (lf 7969930269934786052116) (lf 1812062219)) (node (lf 12550791339) (lf 8456732677) (lf 972881979022753852) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 8486529196882861523002) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941731) (lf 104460248924220) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 3539327) (lf 8560145016600784257046) (lf 12013756563)) (node (lf 797232803100295312) (lf 94565516967980) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317923927) (lf 117656200675414) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056419) (lf 7010402336126691033100) (lf 2056419) (lf 2056419))) (node (node (lf 10805797013) (lf 8926117942) (lf 7969822190140798730272) (lf 10805797013)) (node (lf 94905178124558541550665770) (lf 95665968349230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1022418280012775438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 6124994650483552600078) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 106501) (lf 3359035) (lf 8559964871516177481748) (lf 106501)) (node (lf 56628540203047) (lf 117656804900950) (lf 8117396151526836600880) (lf 56628540203047)) (node (lf 1646665) (lf 119854284357686) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11611021453) (lf 3424613) (lf 8117261029244364079126) (lf 11611021453)) (node (lf 90673421238057828838834188) (lf 8043591158634331406380) (lf 7969876249829001691198) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 117655261069390) (lf 1728595) (lf 1728595)) (node (lf 925805) (lf 138003608223804) (lf 925805) (lf 925805))) (node (node (lf 7822230218758660702340) (lf 1026915282100977708) (lf 720660606801412122) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 8043591159733843034158) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 119855224160346) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007221) (lf 7674521151578461880332) (lf 2007221) (lf 2007221))) (node (node (lf 2214813719) (lf 8926494774) (lf 7674728328156437577760) (lf 2214813719)) (node (lf 1423171021246464044) (lf 981883680853704756) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14832853205) (lf 1022418280415428628) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 7231817309306648477710) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3260741) (lf 7674584206371291693076) (lf 1630343)) (node (lf 3288670247) (lf 126450683084807) (lf 8191246178216592326704) (lf 3288670247)) (node (lf 14564270277) (lf 8456634422) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 124805710315558) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473615) (lf 3457387) (lf 6494001593950499291158) (lf 3288473615)) (node (lf 26941189316623) (lf 7822257251347178405932) (lf 8560226106682844512324) (lf 26941189316623)) (node (lf 14698569923) (lf 8322416718) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 1130525565414785092) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 95665833492485) (lf 8560117997202043240474) (lf 3825410069)) (node (lf 828761849185206420) (lf 8486340039101441851438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287332377) (lf 126452159610982) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023641) (lf 792710504258076684) (lf 2023641) (lf 2023641))) (node (node (lf 4228046863) (lf 117656670355534) (lf 8560289137286418513952) (lf 4228046863)) (node (lf 12819308705) (lf 981883681256456244) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451407) (lf 1022413882503069718) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 8560009904213916385294) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3457359) (lf 7969822183543728963604) (lf 1187973)) (node (lf 12416589993) (lf 125353252061284) (lf 8191210153817619808312) (lf 12416589993)) (node (lf 6241787917) (lf 954865384040333370) (lf 6241787917) (lf 6241787917)) (node (lf 15638241481) (lf 1022435874480783408) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027071633) (lf 3449251) (lf 828744798835245078) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 954857685445673004) (lf 8560289170271767347292) (lf 8781505959783715618958)) (node (lf 121510330785989) (lf 116556554829908) (lf 121510330785989) (lf 121510330785989)) (node (lf 974947) (lf 1044959922079203408) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 981883680853491719) (lf 8560289133987883630618) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 8043744282121173909550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52233044189211) (lf 124803965485068) (lf 52233044189211) (lf 52233044189211)) (node (lf 1024123) (lf 8560172032700990390284) (lf 1024123) (lf 1024123))) (node (node (lf 87650737709102135901454371) (lf 8456355847) (lf 7231979450987862016036) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 98964368916532) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 1022405086678351898) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 8191183109130111352846) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 8191327224318187470862) (lf 1597573)) (node (lf 125905692598437) (lf 981902375571374166) (lf 7674701309857208188966) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 1035944469373550646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971941) (lf 1022413883174158368) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13624254603) (lf 3473755) (lf 8191327227616722354196) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 6641611587432091074604) (lf 936856480001851452) (lf 6862972516324592599178)) (node (lf 5436465169) (lf 1035930177198932026) (lf 5436465169) (lf 5436465169)) (node (lf 1958115) (lf 124807723647036) (lf 1958115) (lf 1958115))) (node (node (lf 46732801122323) (lf 837764092583575559) (lf 7674737329858134196246) (lf 46732801122323)) (node (lf 3557187619) (lf 1026915281362780204) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 117656066588758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 117656670355510) (lf 855771894291857440) (lf 14832328853)) (node (lf 94905178124557991190806554) (lf 98962489393204) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 1022425976594284558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 7010438366023221690382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3506491) (lf 6125039689778361270292) (lf 1155205)) (node (lf 88859811120685952419553286) (lf 119855693824090) (lf 882802288551755824) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 126450683084854) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 90166597746724) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3359079) (lf 6493974572352735019030) (lf 5301739535)) (node (lf 130304007577765) (lf 810742499248603180) (lf 8191246185913173721150) (lf 130304007577765)) (node (lf 6107619411) (lf 119855089664078) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 936853182742134846) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 94566926499884) (lf 8117288053041151606810) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 810743598760230958) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 126451354222688) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7010483400919983849484) (lf 2023543) (lf 2023543))) (node (node (lf 2214780943) (lf 102263641718842) (lf 8117459193125526880288) (lf 2214780943)) (node (lf 4228341815) (lf 98964502855732) (lf 4228341815) (lf 4228341815)) (node (lf 53332690034767) (lf 1022424877485293588) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 8191048001141289992206) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598023) (lf 3211591) (lf 6789149498030877360148) (lf 598023)) (node (lf 3825541157) (lf 9060614240) (lf 8560226095687728234544) (lf 3825541157)) (node (lf 15638143177) (lf 102261024473146) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022431475763118118) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3408241) (lf 7674593214670058078230) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 8486340038001930223660) (lf 8191291226307494019142) (lf 91277957943850287122169894)) (node (lf 51133264076869) (lf 963886876006727764) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449731119) (lf 1022438074980466758) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 95666438127662) (lf 990876586591354906) (lf 5973155865)) (node (lf 1098977826827436180) (lf 981880382318821422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691760790363645214744) (lf 124805308178464) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577667257) (lf 8191147079233580695564) (lf 16577667257) (lf 16577667257))) (node (node (lf 10551960982613844508694) (lf 8926265422) (lf 7010555471708161441828) (lf 10551960982613844508694)) (node (lf 1564833) (lf 981883683269722164) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 137998776107030) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 747675607495917582) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253521) (lf 3391829) (lf 936830091722719252) (lf 1253521)) (node (lf 1400875) (lf 126452763689062) (lf 8191246182614638837816) (lf 1400875)) (node (lf 12249052440094292082700) (lf 963872583160873018) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 893027) (lf 1044959919931719728) (lf 893027) (lf 893027))) (node (node (lf 1543675923) (lf 3391869) (lf 8117396137233185439766) (lf 1543675923)) (node (lf 62125695672361) (lf 954857687458938924) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771141) (lf 1026937271729553492) (lf 134704738771141) (lf 134704738771141)) (node (lf 811059) (lf 1044959922616074328) (lf 811059) (lf 811059))) (node (node (lf 6107389979) (lf 1026919680013271092) (lf 6494001599448057430048) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 981880382721572910) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 1022431474018287628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056411) (lf 8191327223218675843084) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 981901276059746388) (lf 8191327236412815376420) (lf 12013854883)) (node (lf 6778593349) (lf 954865381221548086) (lf 6778593349) (lf 6778593349)) (node (lf 53332555735073) (lf 84669039607834) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326247) (lf 7231979438893234110478) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286727) (lf 3408175) (lf 8191210130727875624974) (lf 286727)) (node (lf 55528894275619) (lf 1026937272333533268) (lf 8117360117232259432486) (lf 55528894275619)) (node (lf 125908377182403) (lf 102262903357494) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738332016672) (lf 1022431474957811738) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1646761) (lf 3424599) (lf 7674701299961603538964) (lf 1646761)) (node (lf 3959775267) (lf 8926494832) (lf 8191327247407931654200) (lf 3959775267)) (node (lf 52232238784583) (lf 981886981670387770) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 1022424879901212728) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3539325) (lf 999881586957058070) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 981879283209945132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8117540287063797563540) (lf 116556689277012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007267) (lf 1130531064717836382) (lf 2007267) (lf 2007267))) (node (node (lf 14698111123) (lf 98964368424967) (lf 7010555469509138186272) (lf 14698111123)) (node (lf 1515701) (lf 95665968119854) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 1044959917515800588) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347516) (lf 7010429358823966933006) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204363) (lf 3506487) (lf 6124994653782087483412) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1026938371845161046) (lf 8191246172719034187814) (lf 8412526037914533249156)) (node (lf 127007083520195) (lf 117654187327542) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307766132933) (lf 1022424878290599968) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624369291) (lf 3408225) (lf 6493947550754970746902) (lf 13624369291)) (node (lf 33538393350181) (lf 783720899605282860) (lf 990906273405468732) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 981901273039798350) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859755) (lf 118753900298300) (lf 1859755) (lf 1859755))) (node (node (lf 10182981059645284720644) (lf 954857688062918700) (lf 8191291199919214952470) (lf 10182981059645284720644)) (node (lf 12148170899) (lf 94566456623148) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 119855089713242) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 8559955859918876213260) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832279693) (lf 6442893319) (lf 7231979448788838760480) (lf 14832279693)) (node (lf 1126004372998013082) (lf 837768491972378676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869909) (lf 1130525561790906382) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 8117243010447808053262) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3350935) (lf 7674566191972782178324) (lf 122887)) (node (lf 783718705347707014) (lf 119855223881733) (lf 999895880608219184) (lf 783718705347707014)) (node (lf 7047094345) (lf 125351842578486) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 1022435873675477028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 783705509597364358) (lf 3178857) (lf 7674566193072293806102) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 963864884029079596) (lf 8191327250706466537534) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 8456503374) (lf 14430150867) (lf 14430150867)) (node (lf 15906668716) (lf 1130525565012131902) (lf 15906668716) (lf 15906668716))) (node (node (lf 117657878806662) (lf 95666437734446) (lf 792718200839471130) (lf 117657878806662)) (node (lf 93091568025196665124454420) (lf 981880382318624814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 8456732768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 7010501415318493364236) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858209) (lf 1026922978548154426) (lf 8191291205416773091360) (lf 6375858209)) (node (lf 4228309039) (lf 954862084565925940) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1022438071625023508) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 720654009731645454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598041) (lf 3375437) (lf 6789194534027151147028) (lf 598041)) (node (lf 11342766245) (lf 8456503301) (lf 855785088431390776) (lf 11342766245)) (node (lf 6107553867) (lf 102263037739066) (lf 6107553867) (lf 6107553867)) (node (lf 62129454227529) (lf 1022418282294476848) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715087) (lf 3539313) (lf 6789194535126662774806) (lf 10805715087)) (node (lf 96218744414351) (lf 94564443078700) (lf 8560289158177139441734) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 8486484175180238897236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 990906273875329104) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780629) (lf 98961281417223) (lf 8117423161029972967450) (lf 10805780629)) (node (lf 31339772698647) (lf 95665967972398) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1022401787203895308) (lf 14564384969) (lf 14564384969)) (node (lf 16443580601) (lf 855760899175579660) (lf 16443580601) (lf 16443580601))) (node (node (lf 6509830161) (lf 126452897726542) (lf 8191183121224739258404) (lf 6509830161)) (node (lf 104465954111648) (lf 98964503003188) (lf 104465954111648) (lf 104465954111648)) (node (lf 1827034) (lf 1130517865746268182) (lf 1827034) (lf 1827034)) (node (lf 3359011) (lf 7010555459613533536270) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 8191237152325639897102) (lf 286739)) (node (lf 88255274414891845003001860) (lf 116556554731527) (lf 7674674288259443916838) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 125351037091894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811075) (lf 1022438072027676698) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3227993) (lf 8560145015501272629268) (lf 1812045835)) (node (lf 12550774955) (lf 8926511216) (lf 8560289150480558047288) (lf 12550774955)) (node (lf 52232104501263) (lf 102262098362426) (lf 52232104501263) (lf 52232104501263)) (node (lf 614443) (lf 1022438074040942648) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 3441023) (lf 7969849206241004863510) (lf 10403111059)) (node (lf 11879702673) (lf 981879285223211052) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834291348) (lf 981902374967394390) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023651) (lf 6051171644292049518604) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 98965107228724) (lf 8191147090228696973344) (lf 120409073868947)) (node (lf 1515673) (lf 1035923580263383086) (lf 1515673) (lf 1515673)) (node (lf 122610245066955) (lf 1022407284896333838) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020088509751603462204) (lf 8559955861018387841038) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597587) (lf 3227961) (lf 7969669061156398088212) (lf 1597587)) (node (lf 30239321546787) (lf 117656200593413) (lf 8191345251910836518950) (lf 30239321546787)) (node (lf 8486466154191170060422) (lf 117656200593462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022438072430329888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 7231817313704694988822) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 810742496161595436) (lf 999920069864292412) (lf 59926403915789)) (node (lf 1712272) (lf 116556688949326) (lf 1712272) (lf 1712272)) (node (lf 1941613) (lf 138003473989692) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 94566926254124) (lf 8560289131788860375062) (lf 12147957909)) (node (lf 1482805) (lf 810743595673223214) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1035947769384976474) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 6493929530858903093260) (lf 7852433461) (lf 7852433461))) (node (node (lf 120957017735308) (lf 8926396470) (lf 8191210140623480274976) (lf 120957017735308)) (node (lf 68723570860085) (lf 8486340042399976734772) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 1022407285298987028) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 6493947546356924235790) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3490115) (lf 8560009907512451268628) (lf 1171591)) (node (lf 1035923583015338118) (lf 125351037239303) (lf 8191210149419573297200) (lf 1035923583015338118)) (node (lf 14564270279) (lf 126452159529014) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288167) (lf 1022413883576811558) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3342697) (lf 8560009908611962896406) (lf 1187857)) (node (lf 1433647) (lf 94566321930284) (lf 8191246189211708604484) (lf 1433647)) (node (lf 14698602707) (lf 126451354222670) (lf 14698602707) (lf 14698602707)) (node (lf 7584211023) (lf 1022435875822960708) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 95666572099630) (lf 7010591495007622332442) (lf 3825410071)) (node (lf 101716973625493) (lf 95665967775790) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 125352647983204) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023639) (lf 8191093036038052151308) (lf 2023639) (lf 2023639))) (node (node (lf 4228079631) (lf 102263507877946) (lf 8560262115688654241824) (lf 4228079631)) (node (lf 12819325103) (lf 963869282746941492) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 1022405086409916438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326229) (lf 7969714093854136991758) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3490125) (lf 8191147083631627206676) (lf 1253511)) (node (lf 11879653541) (lf 1035953267547095140) (lf 1044936275599523896) (lf 11879653541)) (node (lf 5436432397) (lf 8486457139288823463994) (lf 5436432397) (lf 5436432397)) (node (lf 15638257893) (lf 1022424879364341808) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456909) (lf 3506547) (lf 7969786155846221561878) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 94566456344620) (lf 8191345275000580702288) (lf 8781505959783715651750)) (node (lf 121510599237843) (lf 1026937269984690260) (lf 121510599237843) (lf 121510599237843)) (node (lf 958563) (lf 999913473130086480) (lf 958563) (lf 958563))) (node (node (lf 14563942553) (lf 954862086109429812) (lf 8191291202118238208026) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 954858786031042606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 977398781112287384) (lf 1022413881831981068) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1777849) (lf 8191210129628363997196) (lf 1777849) (lf 1777849))) (node (node (lf 1335331) (lf 8322138119) (lf 936838887815741476) (lf 1335331)) (node (lf 13624713411) (lf 1035926877858742324) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051153) (lf 1022439171270885398) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227941) (lf 8191147080333092323342) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 7969930266636251168782) (lf 1138821)) (node (lf 125905692565667) (lf 116556688949255) (lf 855775192826740774) (lf 125905692565667)) (node (lf 47834058006599) (lf 981901273039798326) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 1022407286104293408) (lf 1859779) (lf 1859779))) (node (node (lf 9597722763) (lf 3359067) (lf 8117504222524730900500) (lf 9597722763)) (node (lf 11745452171) (lf 8926511228) (lf 990896377800671292) (lf 11745452171)) (node (lf 1712209) (lf 1026922977944174650) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 124807320944700) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 810742499852582956) (lf 7674728322658879438870) (lf 14161240211)) (node (lf 1466419) (lf 94566322274348) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 8486529212276024311894) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056403) (lf 7674485122781442850828) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 9060335670) (lf 8117396142730743578656) (lf 10805797005)) (node (lf 94905178124558541550665754) (lf 837768490630168628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 78071969841166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 6493929531958414721038) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 172037) (lf 3391803) (lf 7674539170375017906196) (lf 172037)) (node (lf 88858040197222780681601030) (lf 119855693693018) (lf 8191183127821809025072) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 119855089664054) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 1022408385884373028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 774698310208405636) (lf 3457381) (lf 8191048005539336503318) (lf 774698310208405636)) (node (lf 97318390292645) (lf 810742497369554988) (lf 8117450202418946539582) (lf 97318390292645)) (node (lf 5839167571) (lf 117656066375758) (lf 5839167571) (lf 5839167571)) (node (lf 7584194605) (lf 127550328954940) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 94566926385196) (lf 7010483408616565243930) (lf 1237015)) (node (lf 33538930286629) (lf 810743596881182766) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 125351842578528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 8117243009348296425484) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214813711) (lf 9060712502) (lf 8117450185926272122912) (lf 2214813711)) (node (lf 1423205656064065580) (lf 98962489589812) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 14832845012) (lf 81370504724500) (lf 14832845012) (lf 14832845012)) (node (lf 3326217) (lf 7674539167076483022862) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3293509) (lf 8117306064141126238228) (lf 139271)) (node (lf 3825541159) (lf 7516979205) (lf 7969930285327948841008) (lf 3825541159)) (node (lf 15638012101) (lf 8456732726) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1022421580158320678) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957263) (lf 3506539) (lf 6789149499130388987926) (lf 5435957263)) (node (lf 34637904994319) (lf 8043618180232095678508) (lf 8560262135479863541828) (lf 34637904994319)) (node (lf 14698569875) (lf 8456634446) (lf 14698569875) (lf 14698569875)) (node (lf 7449927727) (lf 1044959921273897028) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 95666438111278) (lf 855768595756974106) (lf 5972893717)) (node (lf 1098979476296319140) (lf 837765195719196718) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691792317210438565960) (lf 126452293828710) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023609) (lf 7010555458514021908492) (lf 2023609) (lf 2023609))) (node (node (lf 6375530511) (lf 117656804573262) (lf 7010510435711887654948) (lf 6375530511)) (node (lf 1564857) (lf 8412697181293080428596) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 1022418280549646358) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 6493992582353198022670) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253509) (lf 3490127) (lf 8117396136133673811988) (lf 1253509)) (node (lf 15637815465) (lf 125353252077668) (lf 8560145035292481929272) (lf 15637815465)) (node (lf 7315628101) (lf 8043744288718243676218) (lf 7315628101) (lf 7315628101)) (node (lf 15638241449) (lf 1022438073504071728) (lf 15638241449) (lf 15638241449))) (node (node (lf 14027202705) (lf 3187075) (lf 7010591492808599076886) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 8412670155297269645356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 116556689047636) (lf 121510330785941) (lf 121510330785941)) (node (lf 974931) (lf 1022438076188426328) (lf 974931) (lf 974931))) (node (node (lf 3959644179) (lf 98962489376773) (lf 7010501426313609642016) (lf 3959644179)) (node (lf 1515577) (lf 963865984212058158) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 1022421578413490188) (lf 51133398212635) (lf 51133398212635)) (node (lf 1040507) (lf 8191246158425383026700) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 9060728910) (lf 7969849213937586257956) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 98964503134260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1022407285701640218) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 8560117990604973473806) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 8191345238716696985614) (lf 1138823)) (node (lf 125906229469349) (lf 117654187327493) (lf 8117423167627042734118) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 116555749425206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1022418281220735008) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3490139) (lf 8191345242015231868948) (lf 10403045515)) (node (lf 1417261) (lf 783720896786710572) (lf 999906875724562492) (lf 1417261)) (node (lf 62128917192783) (lf 1035930177333149754) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056431) (lf 108858295500860) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 94567060324396) (lf 8117459187627968741398) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 1026915281496997932) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 117656200806486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 14832328845) (lf 119855693643830) (lf 936836688792485920) (lf 14832328845)) (node (lf 105015911276699) (lf 1026919677798301748) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810525) (lf 936826794463068174) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7231799294908138962958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1220741) (lf 3522875) (lf 6789122476433113088020) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 119855089664005) (lf 891809487940714544) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 7516979254) (lf 5436416069) (lf 5436416069)) (node (lf 65428391796839) (lf 124805576097828) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5301723147) (lf 3408231) (lf 6789122477532624715798) (lf 5301723147)) (node (lf 130304007577741) (lf 810742499382820908) (lf 7969930293024530235454) (lf 130304007577741)) (node (lf 5839151171) (lf 119855223881806) (lf 5839151171) (lf 5839151171)) (node (lf 1024109) (lf 1022431477373730878) (lf 1024109) (lf 1024109))) (node (node (lf 118207768879251) (lf 94567060717612) (lf 8191075029336124031002) (lf 118207768879251)) (node (lf 33538661720085) (lf 810743598894448686) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 126452159529056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 7231844329804901122060) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128791) (lf 954865384510095418) (lf 8191246169420499304480) (lf 4228128791)) (node (lf 69823216705591) (lf 8043735278220454035508) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 1022425976996937748) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 8559982882616152113166) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204817) (lf 3227975) (lf 7010510426915794632724) (lf 204817)) (node (lf 7046766629) (lf 8322285573) (lf 8117540266714912718896) (lf 7046766629)) (node (lf 1663051) (lf 1026922976333381690) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1022435873809694758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3441009) (lf 7969741119849947774998) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 837764096207568940) (lf 8560226107782356140102) (lf 91277957943850287122169870)) (node (lf 51133264076821) (lf 963886876812034132) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040911023) (lf 1130525565549002822) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 95665967710215) (lf 999883785980313626) (lf 10268893333)) (node (lf 1098979476296204436) (lf 95663954706478) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691792317210438467608) (lf 16845135932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007273) (lf 8560081960708442816524) (lf 2007273) (lf 2007273))) (node (node (lf 10551960982613844475918) (lf 9060483150) (lf 8191147092427720228900) (lf 10551960982613844475918)) (node (lf 12416589985) (lf 1026919677798645812) (lf 12416589985) (lf 12416589985)) (node (lf 8523604055) (lf 1022421579084578838) (lf 8523604055) (lf 8523604055)) (node (lf 3178785) (lf 7674593210272011567118) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384593) (lf 3424597) (lf 990873288056471572) (lf 1384593)) (node (lf 3154485291) (lf 126452897906790) (lf 7969930289725995352120) (lf 3154485291)) (node (lf 12249124497688330010636) (lf 963872583295090746) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 893003) (lf 101161714024504) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 3416479) (lf 8191183113528157863958) (lf 1812111379)) (node (lf 62125695672337) (lf 963864884700430380) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 1035944470044786772) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 1022439175968505948) (lf 679987) (lf 679987))) (node (node (lf 50031738707987) (lf 1026919680147488820) (lf 6789149504627947126816) (lf 50031738707987)) (node (lf 1405154423445192728) (lf 981880384600621102) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825608357357895706) (lf 1022435872064864268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056379) (lf 8191345237617185357836) (lf 2056379) (lf 2056379))) (node (node (lf 12013887651) (lf 116557158809684) (lf 6789194543922755797030) (lf 12013887651)) (node (lf 6778691653) (lf 963872580610506806) (lf 6778691653) (lf 6778691653)) (node (lf 53332287299617) (lf 124804905009178) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 7305766415188206534670) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p37931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x500e07b8088a803212441f48c391c6230a9c5c77b077e4e2a9ffc77b063e0ef41ca4909921220d43c9c7770f261be41ca53fda66223ea9fdc4bd0b7615ea9fcc77b02fa17042bf53f791fe229a9fac18d074d4fce0c69310a7e323ec438c90b10e14fbe39f86d30f214fb6352871b0b354fae09d8374a75722649d553b381d2032297dc45701110ea63bf92f907524bec194832b27651f6647b87d8a7d34dc403552f98efe1aac14c829b25f14f9e3f1882f91e220ba469c8d311fe21ca419c8a310654f9625e851ea7c71b3444b53e18d9a1e4246ac8d50d214ec63bf871f06520cac9d8859ca7bf137c96353dd8efe165c38f83aa8f4b1e9447e53db89361ba29ccc77908ca1afc9cc47ab8f5623ec3c343a78efe0a541e783a6912f1de444c889727554f1e9e38886a7b31c2c38f8508912f225c3c887ab0dda23ec3c253d79216225a9d5c7790afe15f434293aaa6431dfc0c8846b26424f5a3cbc7770f2d4f5e3bf829b03220ea29eac6d90f2d4f4e09d9112915b1d0c3ca48998eea242448687ab0f4a23ec44c93d28f4f1e9c456537380d64dcc1c053d38afe15f433f86f10f094f460878146a79f1b3499d53cd8efe0e9a9e5c54d0a3d4f0e36093c30f21151e26584cd006515062a387110a814f2636d87770e860f243c953c791ea243a9e2c7770f0a20343bb873f0da61e4a325c60d0c951e3e35f87270f1d4f0e406878aa78309b41338636a77f185430c824891a31eac4688690a77b1a4447d890b11a1227e3d3889ea7771dfc1d453b98d7e16ac67fc5d50eee4edc3c288fb0f56225c4848cfea76f175423386d90eee1bb43788791095e15ea9dac8ff11314ece23593b188d200ca9d7c49b09014eb63c884af895e2262460c8c1121d4eae37b8790a753185c30c8032a74f1d042ed8790a74b240c436c8e310d94e8e37393a191fa23fc46e539fa606236a402c6b7271e1b9c402890b11b54e76232877727314e6e25c85a70af54e6648687a5113224243d588fb0b561e14378857aa72f1b349cac7770f254e4e0fe824ea723184c3629358901b4dfc48447a98f522032404c809118323d4460538f84fe0bec16e538d8d461a4c162530ba6161a429c5c31f07290b46340868f0dd20b442495389850a0c7c1ce538782ca05023c8c7770f214e162bd84812707225c4858866a703225c9bfc90b11f5202e471880aa6fb202c4718910a6f7091c36f824aa6f3041c09a537780a6091c36f9344a6eb0dfc035937390624dc646c87b2a6df0fb4216435f8082099c0fb822686ab0d54385835e85c3014c13482e1048d4db63e3936b91f21f829b4c4cf0b2d042e086810b0e410e8e19183a2a39f1c4c38f853e8a5b14942968720a39347248e7844723854726224844523914d9e01f816901114d9630a86530d594d8e0fb8224a6c31cd41ac535f86b21cec315840ea6bb0ec41cc535b8c26185c20651c184d2099c16251bba6b646ec21f91c8a36746cc8e08437237546ce21e844323654d6e223844323694d663bf828f0d594d5e029826b01114d56130837ca6a7164c356535191f220429a7c44d09614d3602a845101114d2e0d0835ca6930f5c1f091868fdb23e43f6534380a64d0a9a2c26726894d1e1ea83df24754d1602981f704954d061709340a687092c00d8088a683014c134824c90b723dc42d533f8eea20d441e87ab0f4e23ec44f857d0afe1bc433f878ca67b0e341c78088a6771ddc3a183cb0f314ce622d8088a66f4cdc3c688fb0f5620d447483950d161c0299bc67d0d021c041ca933591da23d441c533380fa15ba46bc86f0d221e9c46b5331921620d2997c777063e1d0c1ce93270f254cb65f78600895f1e9448644a98952020425753298932118424053218e3e167297bd2f70b394c7624c8604a6231dfc988531b8c161cb435e931aa62b0c8c1ae53018a9a180231ac6130c69352609981ac99ff1ddc36c84670f221bdc2bd4ccf870e0d62626c17d07392fbe98188a4906f355c41b8d54964304ec0ee48378b9a1ddc6268c9b078a333c3d588fb264224343d28837262a1bcc39187290e4a1c9c5f78d4919fe2c842d88d2c964304cc5904d2d8f161a041ca4b2187622c84110838706bd333e1e28777199d31362e68777189a34b447d87ab199f24246674d2d8eee4cb43bb9301263a05d499786ed0de21e54486818d0f4a34b444c857ca6031dfc1d486ab051e2c84980859f0b4a16bc696932919fd4cbe3bb8175263a1e1433d867f0f2e24340c687a51a5a22642bf532d86462fbc39493158b624c52995c7290d820ecc3c3531d8b4a4c72994c4c90b354c8e3bb932887331ddc99187ab11f60e6441b87a5121a4ca63ca87970dda19ec3c34399872e1bcc1cc5327921a4c9647f8836a6471ddc41a8909072e1be43ca53218eee333e6678796a63f0c6c1ca4c4d8796313298ec18d1a594c6e1058624a6331264300439987321a043c353178efe0e8a98ac6bf0f094c4e3bb889711321eac3d288fb121a1e1433d8790a6230a3c1d3530f82fa0a142be86ff07394c363bb86db04fe1e4c348890d261723fc46953098ef212e42d4857aa60f0fb422587310e66103a982c77902fa0e62981c90b12114c0636087850e461ca43938bef19fe4bfe1c3813306b1333e36c8ccea5fb1e9c48952fb8b361c7c1d452f98b364bde26a84d70065) (ReplayFast.packedGroup 6 0xdc09140c3808e030a11cc04b047108ee025823a846f012c11b423f809608fa093c037024d08f6025823c824b00dc0924121806e048220fc04d083d10860268420883b013420e4423809a108a3cac7770f291926306864890d323fc434487d91fe21f2459c8ff11651fa648587e88f6f242c3db47b592161ed2457c90b1179207e485881e802b236400a485591b221523f8c8d90fe11efe46c87be90f32364465481591b22052430c8d910f1217e46c88608f3f23c43cf47f991e21fe23e4c8f10f912126478885e9053212441448039092200a3eec8490fb91f9e45787e6911322bc4444883915e220a437c8af10dd1f6e45787da9147238c46a41f591c607d244ac8e311c10fae47a83ea903723d440d487f91ea21fa42cc8f51169211e423885890cb211c4674853908e2252427c84710c91d2e451874a909b228c46648459146211240bc8a3102d1fee45187fa8fe7228c3f9479d91f21e72425c8f910a5210647c88408f3723dc3cd47f591ee1fd23a5c8f30e951c0647787008fd323a438043eb909a0faa3f3c84f07d51ede42583ea83eb1fa40fa47b58fce07d2035c7b700d51ebe3da806a8f5b1ebc03547a18f5a01aa00ac7a100291e8e3d180148f3f1e7c00a479d8f3a0052a3dc3ff0d761cac24180ab0596080c31253d58eee4f521cac77b07290e763bd839c872f1dec1cb439b8ef60e6a3c2c7750f091e363ba878c8f171dd43c547998eee1e622bfc7790afd160e3bc85828af71de42bd457d8ef215f22c0c7790b01188e30586228c4b182c312547980aa51eaa3ac04f28f1519630b9464a70f01449c353b3809e4eca9c9c05327254dde1339376a6f7014c9bd53c18c264f029bcc03f26f14dbe02a936ea7a301449e853a78db24e9a9b4c77d26d10e8e3bf83a2a6c7099c9b1424780a6091a124c0530491092e029824a849f014c127442f80aa10ba219c055086510b602a842c88570154215443180aa10c2126c0530499089602082248b331df42cc45978efa165a1d5c77f075516763be859c8b2b1df42ca459b8efa166a100c61904010fde30b83f6819b013c066465b8c2a196a0a1c0510285051e0288146828b01440a240cb809e032a063c04f018d032602780c8816f00f405b4135807e04d20a0c051028118de30986368c73184c31c46598c2a196232bc6150cad195630a865484470104111422b808208aa113c041044d08a60208228881b010c206440b8086102a208c0430821103e021840e8827010c20943a58efe0e92995c775265518ee309863aa8bf1dd4a3a53ed8082517a9dfc77d27d94d6e02993bea60f010c9ad530580864c1a469c3b126091a464698690a60b05f499f93048f371e6c00a548d81be038c8c9548b818e0284a44c0a30d59521e035811f0f8e1ebaa42c42f0c2e0fd439054838d4e0a6c14c8721290313442698032a8ff1a9ca3f543b82ae00eca1d547f8d4a02a49d4547da40248c41b390e8a5fb06cc0d68099016d21de3bb86d909261e6497e8876a8f70fcc216547981460322a3bc6bd04160ac2a3ac7790eee34d2a39c0550a8151c630c86a7044e0b1aa37c4610932124aa34d4690b92171465b5469998a176c6895467a8d2519aa36c5630a8151ae263850aa8d317242df8cbca8cf33142ea8d26a8cb113c22a83f6a8c71ccc2648720a8c345ec826833d2331517e0388023044d424e84c8f8d0912424a95ed0072586122495e51399f9643140e49138a8bb44f486581c91fa11eae3ba87aaa7ef183436b874728b923f69fb88fca8bb08d432449098eea2422a2dc15526e951662d989be90331c9435c860b0eea22c440c88fb0c4a0d1c271878ca6ff1c9435c87878eea1e1a411c749027623d441183709003238c400531f807e01046dc8e3f067a3a0298ac03f00821cd498a47898eea1e2294dc285263d24263c3937f12114a46948929a90eb238c43a52918c3e4a42a2bc5d10f2120d62c481928f571eac41a543b89c250eaa2ac5270e41514e1968720a8a31dec14283bb0729513e01f8041289d22de1a1881d916e238c40e47ff916a23d43ff544f870e0d5299ad3350e0151361058e3ea897094c7325431a86201aaa24c03f0086142c286854b0b3e1802a23ca41288b13242da850ca887158c29f544191c622da3d8c8f10f6201aaa07c06b281e0832a1fc8b511ea24023e8c8f70fa123ae47f88eb0e0133fe2d28cfea87b122428c89d68f671ecc035543ba86a04849a8c88d0f8f23e43e347bb8f764d441845439875e2b62a1bcabf075e2b82a1ac4410ac150ce03580af2863505c3d7488f911e23c4a17c7e303d150b62d98ce2a84f509ca15d42b0b7616f42df8cb8a85750ac66385cf1a2950ae2e885d51965509e3be94271a5250a665d85db1a11509e3be9423284b343c2e18cbea84717142e48cb0a84350842d185a719e9508669385ad19d54dae9b587baa83f1cfc3a38c56a83b23d4411541b8e5a23b647a88ed0e015066478888ea82f23e43dd541586ce4dd2a09c16f01e60222a08c0f50111503e3f687ae8f671ecc09088d90f9550362b0937180d64dc444847ef91e21fba53dca7714f602220b8c1710111143e98487270cfe1e12283c5070e12143aa05c3f507da1412a04c779063e05f4626857d107f20fc42488a0a80f1dec1df88aca7d71d249f5488791ea221aa02c8af10ed)) (q (ReplayFast.packedGroup 6 0x4bfe399832325fd234e4d688d327cb0f2c3a193990f29234e2cf89ad27ca328c1de831f02fa234c59395991a0a54f41d78bf702663514aaf846527f2227c482838706aa08843c287251aa156660be8727097223cc2be8681292d565e3a88720ab2b1ce431a5593aa96335a9f2c59f27ca2fdc3948d452b231194a50890311f621d49eb8cd70afe552c0ba83a71725540e3989502ab1f1a242bd55718e521b04ab853e5935a0c8c39a838706b204cc6a283230e6a0e1c1ac811b15262a3c2cf8d050e4e12e4ab68d1f02761d242a693e509d221f4442558d913e2414a4f558b812e00caac4c6c10f09561e3a6865aab0b1b4cab7890f2675560e3948727178d2e3636d8b8caabb0f3caae558186321ca4ab7557f8db24ceaabec22106a952fe35f94beaaf704ec20d8522aaf3057c0a0557786464eeaabac2210c6d55ce3a1889b113e23b448986832675230646093f6aae30ecc3c6556f8c1a1d1c476556d8efe1d3c39a83870646520c1ac819d277555ae19183a4aad30ef4651556791321e52ab2c73b0266142aab1c29b279955860be839d0d1e4fe2aafc67f0d020ef418f817d073a20fc9fc555d852a0e8aaadc28307624ffaaacc0c10dba0b7aaabc28b06160b22aaac8430f92047aaa9c14727a204441d255518fd223eaaa7c31f27d5553699293feaa97030436e946eaa9307b4044554782761d249e5c4b72795333e39a8cceaa8b1aac164554382761d249f2554188ce030436e8492aa7f0c7c1cb553da67e0e5aa9dc165028954e61e383bd16ad54de39d81330a1154d6225840caa5b1cdc2065515898e1422a86d3810afd526e39d8358a6d30f6c98b4c2b85324c5a4d6cc532a2a30fc4d6949b182212a424c85b125dd26b64d685b51855311e03e84b2985730d46298c552772304260fc32306b126b661f949b187e26b460f8c53188e31524d9d129037a40724d8c161028126b6a9a952d18a6307c3939515135a26c461f85af293631544d98c2b0e821534a89950d25e607940f386010ede1dac94592f504ca111c9ba49b3899e1d3c9b489b3182154d661f859f18a6307c3938c552942240c47d890510ea4c0c3d38c112a4b173436c93d509325494a3755338f8e1eb2a98c2212a5f1b1431d552d983e30d46298c3f0b82549e39394a12702232aa8acc3f2a4e31542dc873318a6307c623d515188d549ea938c52aa5712dc2725527987e16c42f39527183e1324a958729174216d409985090ac617a2a95c5e72a4e307c62a8c3f0bd216d426485b90e9e158c60894a10a0a26cc48183f90b3621b422f86bf093211eaa94c28f262d549e61f872718aa16e460886d92942126448188fb120a21d498187a728de4f54a92c1c30c0926ce3be89b3135e05d40c6818b030e30149d483c50e424f5418b890d0f4a4c943c286810739548e1918720aa4324343d28784aa3f1ae43928784aa3b0284066551b851e0e8aa8cc2992a2f0a6c2a353c789724f1aa81c74d2a05545636c8c10aa271c9c3a0854d2a1a180aa88c3f10815543e1e794bca6274c4c2bd867f0d0a1e144068790aa0f1cbc47653c78e4e16a428793130af62434a83451fa78e147aa86c8a7114a1e94981950b8f0a19ec3c85509a60615eca83c6850f21541632e84150ca9540e33793c0a9eb0a3c0c693ba988f16bc391870b0e62311c35c878511f64c0c3cb83b9078a0f3460294bd1695127605e8461093a124a9e0c6550cb21a4c36f93c129ea091aa80c4c90a0953fe4068786a9fb1b7c32a54fb83f2088aa7cc18d075153de4418904a9eb07dc31b54f387da10aaa78c5b129421264a48d491120953be35d854d0e5612dc2d694ed87fe139423d94eb90da2202a74c4c70a09539e1368246a9cb24143c254e3a76a15eaa70c7272941537e48694dd8f4a5282a6dc7a5110953663bb83c506361e64a6bc8eb1219535644f8700a9a7027c06354d1820e0502a67c10f299b058c0a054cb851e4eeaa64c8170f5d531ea5f857ea98b0c6c1cb54c3813e0332183c7af102e0c1a9c4c6bb271153061108356a97f4e043c654bd852a4c5aa5dc1e726e9143e9da87a50a1d52e62cf949ea96f027c9d954b5813e0322a59c0f5095952c6187830d011123562d1846511a952be2648594a95b168ca4554ab89324b72a54c31b0739529e31094a589ca528e44188b8a94316c4a4fc6bf0f0952762d68600a937172c60854998d7e16aca479497a7021e12a4ac0eb0195524e0db8604a9231e9c30053018b5e4c02a47c4bd0b56522e232857aa8e309dc33c546389725026233857aa7f70c4c1888088a787043c0a0539d88ca15fa9cdc7af102e0c229c7c5410a7e134c0a0538987fe18829c2c6b90f194d7e142839ca69303a4065533787da10ba997c89f0af54c3e0ac9374a5ef1e6c3d048cb88ca232a168c6dd05a14a6e3bc93849a5b1dd49e14c4d80864d7a485c3c1261d23fe3ba933691f31dd469648d38506234a47bc04f291523d6309947091e70ef4a04450f8eea143a402c2fb100923c63be92f691df1acc9ce48e98ef63132471c3bf265d23863be946291b31dec94d48d58ef24fea467c6d1271d23361dd9388915b1ddc45648cb8ef24e6a45ec459095522d61f193488c43182c310411f806e047a323c60d0c8d083e01c820e841b00e4106440180761002057c035015d04f6024813c8247) (q (ReplayFast.packedGroup 6 0x5b94b76c6c50c6958c60b29630add70fb4207453d90aa224229bc5370a7a1c82b74d677028d5b9e135824aa6f3057c9bc56e583ee088ab71c2d924012ce63948725167130ae1948c2aadc3196ca738654aac718ec139863483230644ab156df9ed647cc1549246adbb0f9cb6dc7570ec61c82b6cc0e729a55b5e2f085cd16bd4ec638f93b0adab1aac14c829b11e15b4e1ff96a8ada31d0c9ca56cf8e8212f4b6554bfa91e16aca5f56cda9fe1e42b65c5a526255b260ea8fc6ad8f1c7c2c2859125f20eaab62c78527025022a49c49f08ce1b3c35985a50f0a240c47d890510ea4f5c3d38493292615fab61c13b21995b060b18144ad7f240c44a86e4ad7b01f40a053b18b3a11ac9d856bb899e14faa2bc74128ad0ea62c883a8a85f1ec4a1756b98d8a0b22b5bc46109215ad632e86e4ac470a341489622ad67500448a9394ad63036c18080af282e2042b57d3950d0e0e52b56c7510ca95aaea20889cad53188423d96a790de22e2115c27304555a9622b8412ad47115c20656a18cde1dcab4fc89f120a1e2a454c88711521802ae6c86d100211ecae682b0ad3b1b3435a84a30dc95a6e1418394ad3307dc12355178e3e59bca8b93baad2f11a42064b2187962c82b4ac71306ad5a4e22f8594ad23088436282c4ad1f22cc46e568d88b612c2b45d303272923be36685bf11de1e42b44c32702520d62b43c2cd059208541488032ad0b13242da9536ad07197c31056818e221dcab3fc729075e1e1ab3ed39f0f2155d63629574aabf1dfcaaf4d3d8b5e23163938784906f20dc69e4829918a20a41ba567bacf659f457985a515f559f62d085af161959ee57a8b070b522c5ab3cc11102261d663b287590e4159de08981110e4159d636f82eeace7598c3d0567189c203f40915587ab0e19e2b37c32905324eeab36c11f2cd70df4b34c8330f99599e3228238accb1b1431b47fd909e1ff2b31c7f5046e0b3c0635661806a03743d0565f8c9a14c4217565d81b200d402480fd0f65591622b9644acb71ce431d47d7909e1f5a40bc04d00924482181c7af102e0c0ab21d6430fd5596607b84b2acaf03c42585651aca20482b2ac4510861594e38187110a11594642387ceac9f021c03f84b0a7471acc9d1564d887a1ec2b25c6990d560b12b24c15701fa146409e56478ade1ccc3a68720ac8b189c20656438fea08e2b0ac0e52c295906317840eac7f18bc206563d822a1c82b1dc0fd024158e601292faac6f07e4113435384e600b408583530c5a089a3e0c06700c601a410687f30f9a1f04b1ac11f001202bab19d627041958c62998142ac5f1fbc3de80aeac5b03fc090562b8a7210aab14c7c7024118ae315840cac4f1fcc3e6562586ce07c411d5623864e00cab10c09701ca03223c9c77b2c42228c41d89110f25588637a86fd2c3f4e54b0ed3270729586e1378226a7474e8c3c256198e7604cc1ac835d2c2f09c411255678b4a16fcab352fb80864beab0ac097016d584e2678542ac2316fc5ba560fa55a4a942fb91a0ac1b1cec2a3850aac1719ec9ca5609a87e1882b03c6f90729581606a80d32311580e07080d71f85580612a823cabff111477a55fd9db6397c3228efcabf7137c090466d8f5e213433655ed8d821c9c3c35593a902150aac1c7130e3e150a99bc44b266d54f60f8820c91a70aec11244e991a613a46a186bf0b6a33cc3938d450b3e26b41e587432a7952e63cb88f997de1812274c8d30b6a16142c483a7135a13a41e595c9121e2434a0e87a511f257b4ac995832971564eafd94b90e9a1bcc393883716de568c66e48f991a616244d684e92b9224343d2891110ea0e9c2da858510fa23e4ac194a089d3234c2c483a70b6a356c5c984e92b065284ac98902abdb1d0c6818b911a3a571409d890f110e4f2a43ec74f2bf513a64698d5b0b6a341439389ad0b3e0c8cafe8d1f2bda12dc2a6888510fa13a408d8cceabfb2a4c547956cab2721d4ac955fb8efe0c8c39a93bb0d4e1c82afcc4b709d157de0b08144abeb039c06555f383923f22ab7c3192add57c61d5832b028d57be4388866abdb351468295471a3d57ae2a68602abd31aecad355e78f7e1f2aaf2c465090557869f495e0abc71b2435655e191221572aefd483262d577635f878aabb7043c0a155d98dee1a142bd55d786320dc2aeac27f2ab1574e48989050f2e1e5433d86ed0f09574609d8370ab9f126463155cd84060fe431d55c39142227ca0089132b85572e105872d0c4557261e588acab8f1a3c1ce55c5879a1e52ae1c3c50f2e1e5434386f9073957061e695bcab7f0ebc46c55bd8db61e5aaddc3c1050a23a2adcc6810f1956de14582c8ab6b0a2c17955b385f2078c1f355b182fa0e6aad7c3af167556b61058342ab571ae43608b1aab5312e42be55a787fe1892ad2c22106b92ee624c8bb8aabf0c8ca4183a2a93704cca4d48d391a634c44d68d5b07961d0c3ca890d276a244443a859f1a8611942bf8175074e23e65c8954b19a9234e2cf89ad11a6557c64283bd063e34cc3a18795121a1e9499288f9075e0ec45ec8b0b1a4a0e1c2db813329420d5439282211a55568e11a93eaab43204cacfc82f070156765ec959b8e525282aafc9ad11a6557c69955998d7e54f2aafc3cb0e8634943ca890d0f4a16dca50872925fe2f62a60c739298154f63c2880d0f29) (ReplayFast.packedGroup 6 0x4fa4067934d016e05b47aa80d923095b767368e6b0c9e48fc626923d20d2052c024803706a600b4113832f064e59c43e593e926c20064067934d005a0e2c113560d804e008400c802d2c193136228802700420064016802f2c8218bc2a38227064e1cec626875b8eb61c82327d069005e1f5432792432dba5ff691e963f88ae58fabfdc0dd24815b7628c814b009200dc1a98027005a0fa427097fb2ce20cbc113861b08022144425885b2dba1eb2bfdc51900920d4c01387c50f96216c9f496dd883a033c05e97d68c9f1f54327802d2ff6089c19396dcaff704dc016866f04961dc4a3e57f9895a49023eac43b086e490c3ea923c8c9f41a40a58049006e0d4c327924308ba1dc49189375004e008400c80cf011205bc8c297f781a65f5abf8d65724815b763b893608faf04f43eb84208fab1174016802f0c5e089c19387711899193e0a580fb005a00bcb2487d30f8e193c91e96410c5e1364113832f0245193eb2487d30f8e052c3ea96710c360cbc1134353adba48c4132924904ba476c12b920104a200b47358e6d2fe20d4c327824aafe35b7491882572402094401697f104955fd60e48fe48fab13841f496490faa1002bf8d6dd246209748ed8265249200b412897f10cde089abf9c16f2f255fc6b6e832726c158a62ae962911195fbe0e09184adbb5b7487483e3230a06fc1eb923aa85b1084a168400afdb194412557eb8bfe5f8abecc0272fb15fa60e09246afcf1944228842cafcb115c20757bf804e06fc0ea97bf23095f8e920844d08555f8611196ed044d5e36228842aadbb0444089978d24620f8cb6e57df804200642299410adbb39ac73683d72db95f7642d84212fb714440a2578d84ba476c13292491cd639b4128802d04ae4804125864f2cee1cd4bc647698eba1da4b3b57d9afa65f5e0648fe4afab092c90057d3837a06dc874810f228d5f4626c84e1081648f2be7c3ed0896102abe6c4550add5f2e21c841caf9309e404457c78b6a5f16264859aaf8711d4239924509f248f2be0c3dd24755efe7f297bd81ce0322bddd6211fc95ee63f081e88a3b147420e57b7820e050abdac27326995ece215923eaf6313242cb564d809a5932004c0db00115ebe39a83230a595eb600c802101115c660fc832c802f005c00f8088ac6b505cb1a400982aa0984155833906fe59b441680092e3159a60aa833926aa59a409357ab88b252cabd4c3ef08195e9e22c97a58a5610aa1a4c349044d0d4669185ab1a710d2e09a834b06a21c82bd1c1532c595e8604d809d0d595e7e2979794af3b11640b2852f0add5e6e01b81e90fc21f8c3e387b1000a0482b20c4572c815b9613396e4af3301fc04380b70056102a3d9c0370f655e5e01b8157088a1ecabcac1652bb55e4e01e80ed011150b6425885c87e30fc42085421af2650842d8942caf2716aca10579189c21f14090578f81fe0cf408f547988a21944a3c578d8c5a0d7abc5c1650a5e050abc4c7af10660df2bc3c7fb04755e160188226a6a304849a88558af07043c9c3533381024ccabc0c25303e2083abbfc27904e218dabbec4c70ac61ccc28554f3889653ca99cc0f726715dee17182490052031abbcc03b08824fa245fcdb10c8a36fa459c623116622fab96c6e32e595dde6be85ff1afd3b0676085ff1d7d5dd604f93a89c17382c2ff8e06aedb1a9cbb654159d9235dc7418e571bbe099401a80d902b25052bb9ce890bfe3a32bb8d7511c763a0419f8db4aedf034c6d0576d8596586c164576b8dc638aabb4cdad2ecf055c7165765833e06946fa57638672055408f574b88b25962ba4d7491dae10fc77a544bae96512c726553d867e54f2bb0c15b02a637128e0d1c104955d7e3e58120aebb0394b9f575b808200f4165575990620e02babc0d92eab023c057561b8c261864b0d5753867e2f0aba8d7511b720cdc6d7575186720cf471f574f9caa0ce46d8574d9d4a17fc754574b84be096471b5749888e110c766540f83e2503aba2d7450f595d1e06c80e11af958d63e39634ae8b1f1c09357438a0610421a7c34f2e655d0677a85ff1df9364602580471b215cfe04b80c686071b8c181573dae7a39f412a8e64ae7b098c12c8e4e94ab012c52a8e64ae37113cb8d4ef99de238b471885f31c553bc677c8ee30bea3bc277cc5ff0bee3be2b9dcdc50bfe3702b9cc0ff28755cde77486e31ced5cd606893e8ae67184c30c9702ae633a2474384731ae1215630f8e268fab21543ea572f809a01246f1572d81be4e6ab95c70f0e36185430b842d0a895c4eb948e2f2e2638b2b94d7290bfe17f477b57299dd217ec77157278d1e1602b92c6130c325c8e1398226a94f1aec1ff94a6ae43389c2708e2cae3f184c30b84f9081d23d603a807f01e203dc47a571d909a1ebab8dc6150c2e14ac217430385aa0c0ab8cd417015d5c5e229840cae2b0d9c6e757138bf238aab7fc03f2dfd5c462299656ae1f184c30a8cfd1a0a197c680570d8c26185403980710cf15c2e71d861f1d0d29563098615149e295432f8a5aae135324180570786be0bbab82c5e119655c0e1388226a85350aca1457019c3e385c19e8dacadff042404c93a8adfb184c30a96fb810a020c33c56f9914250041cb56f788b65962b7ac18b030e00caabac7392ae94dc69b88558ade71a4c34d82f2ade307f419656ef86be)))) (q (q (ReplayFast.packedGroup 6 0x48fc0c192490c56490c224862920d203ec0168453247a0fa4bc8885b0c9a5734210464dafb6118a09fc0cf08c618ac9219069004e55243b2813f2f5a113492080c90c99552626c84e12f9e48f2626d7fb1ea91d96314906901f604840678463030649243159243089218a40108019005e1f3c4298765247a112c0448161230a5fac2b04765819e060c924862b24861124834802f0eca4614c0097e28ecb118c0678161189a5eb2231c183249218ac92184490c5241a41a980fb005e43a40248463247a13843d987650a22146491f842b189b113492080dd01ae1f4ebdd8f548ecb1124b144463a1d201240c192490c56490c224862920d200dc1a987d308c64614aa48c4d0ec955262249647009200dc1a9845324820384aa45647805e5f42aa4c5ff285d1f4e01785110a3248fc225842a88c7118c0c192490c56490c3149069247e112c22480fb005e5f44b144463a1d201240c192490c56490c224862920d20d4c07d802f08c659243e987d10f8e048426f9245034a3d54b309371a482114cbe84463a6e2118c7aa547d909e01aa231d0e928fa060c20a802d26f6092c32a87130e22118a9b8c02d03064924874862b248618a48349647048e4dc406e80d124823f94bef82e902da48ec1b29230a6e301249b8844906a603ec01387b309be4914aa497d6ac8f43a4a3ed20128fa0dac9a355cd8c7a1914bea5549839206648a3537188920d4c07d802f0102033cbe887b2989b03842ff93708c9b035c7f2462b8c564614326923f089e00bc21585330a565fa487447d9821e06a2327c02f0c9d193631591850c9a1d9692080272fa65ff47f2464d8c52060c9249069006e0d4c315918501c259343f1864d21d206d40e09147248e061c2f3464d8c564614070862903d205942fb92470a5e0512316c7610eaa59da315c629030649248348021003205bc31592410c9a43a4024954908aa48f4c02844706a603ec3d984e3248a0694316464d82de00bc7358e6d02260444326923f089e14ccb23842e8c9b060c924862b2482111c0b7862920d20d4c07d8021003200bc02683eb247a115404480cf0f66136420543eb87d618b62398f548c5341a40a5815702aa43a49218629246118ae22c96708c5339ac736876887d711c4c0142cd89125f5a0c1d0690042060c1f5815302ae4614166924288c7065c08c43eb8c52476c834802f07d61364bf9835301f631321f5c6290eda03ec83481210f9a20cc8ed835324620abe19e8380830741a4bfc8f552f4e060c3b2924302ae18ac07d8353005e0fac23182af0f6610ecbd9462b86a603ec21a845b2ff61eca231c5112f4e03ec83481830eca490c0ab81210f8a1f4438587090e060facbd6813f21d2046409e8545005a52d4bf68fe528fa5f4c0b6918487d703ec0ab81210f965fe41a9802f019e5de4315923c830741a47358e6d0306052c0ab97a521d1060e7aa8183019e0abe0688fe50547009c06441839eaa5e9c07d906902421f2c3df87c50fb21f44bfc862923b600dc1a9802700420064016802f1cd239ac73687b3086a18b42a59797088210ec91e923f081610342a385090c4e167c32696770e4243a408a91472fda023c90080af03e20abc151801508c611ecae6886b10760fac25f84c3027a4ffc0c1462da0d23d54bd397f901f60d4c3d98435005e490c316923d08165f0c27c92412ce206ca316c435005e39ac7368437087e48fc920965f2ce259dc8c2862d21d1601e21a861b07fa103491e57fd81d60322326c64d08595e9e834802f09b25e9cbf9d24309c248f4bf8c45708155e9e31491db20d239ac73697a72cf243a2bd3c35301f6052c626c77124620cf408f87d58f9a20cc1c042cd88ba5fca161c2c30d360b32314d0690c5243a43ea802f1cd639b426c96412f4e48f23ead0690c5243a4bfe97f92fe246140b087d506a603ec0108019189a1ecc91e80cf0112116c920980581ba11c47aa9803834a4912bfece6b1cda055cbd257f9805a600a626c62921d25fc48c281610faa41a41a980fb004239ac7368c4d25f648fc06797f7809a1ecabf8c02f2ffa41a431490e902a61f541a980fb004e008400c802d2ff25fc4920845b0112059492184e130065fdc3d95803809a012c91f97ed24015fc6bfc87d520d26004bf89242b00303840a9835301f6009cbffc4e10f66011cbeb57f9a0d218a4874810f228e054c3ea835301f600bc04080cf2fe2490c27087b3009a06ec91f962b248d5fc631497efa1d239ac7369678af4f1384bd2d67924851f5631490e9005e39ac73684350faa48fc626923d08825b76921864f8a6610aa314c02f1cd639b4327923f08a2313491e8629088210fc92192412f4e491cbf7967182de03d4bd646299cda39ac327923f189a48f422880210c5259c403e862d2ff24612b38c019269a05bc8c2862d88a200bc0e097a5248d18a67368e6b0c9e48fc626923d08a241a40a58049026e0d4c07d8027003200b492184e12dba18a431682232ce25ffc9a681730f6660040d2924508e25fc2c00cf550592034414580c71fc95ffe270814b00920d4c07d80cf0f6559c60a5804906a603ecb3887b2aff35e4c07a8f5508e64902b38c4510032033c9a6816d230a0384bfc462dadba18b48348e6d1cd6193c91f8c4d247a052c024803706a6009c00c832f064e0884b3883590f96) (q (ReplayFast.packedGroup 6 0x53fea7f9394ab7f59fc9fe95bea7ef197c9fb569b86360eb4b4d579b82a65e6aaefc77f2bbd54863599520afa31accbe8562982ae58a21a5c169069559b60aa966caae71ddcab955858eee5612a41c77f2905521602a9484a537119494d490b8ef6242ab59c7432d6514f621d853caa571c9ca9557af8efe5eba590c5df164159760a6965ca927172ca4943a98b0a0ea2402c6d110095f5618f97d4ada31b34b68571d82aa5c72a08c05128210bd613a82f4af1f0554bc7553d84a654f2bbdc0e92ef55f660a98120accf0964b3344e98b7213a2bc8c5cd2b91143e2d4850eaa97172caa547b78c1e1eda0fac61103e91ed630887b48fcf183c3f3455b82ca156ab06c2732f2104b6096960c869309c41a457b782be5edabebc26d2fd923d634a88f4aedb1a54bb6562b889a58aa469c26f11a5581606b9604ac07038cb0155ab8d6656aaabfc5e12afd23363bd88ccad33099cb4c56eb88965baab8fc4552e3d54c639c9530a6ef07dc9bb536f88964dba9b1c04126c55ace1df96b327155f5614183bf07295f4e0de81c11fe95486a9096d0acbf0c9cb2f57d1a9fe5b429bed37d2ab14d460ab9350aa83175caa057c3a802241c3c457c18d7e33d2bdfc83f0735587e33d86812c3d5eee9fb8cf082e309d40b857b3881a00ac05b57ad84de088a29ec15107d21464200853d0ab9156e29a81428aaf155c033855aaf4f1cdc31c57a58ea21962acac2232b2a0892061c7310c6d003600680c2a9130a5c1759488af3b03aca5a57918c5e089aafdc0ff02ae57eabc0c0e929a55c7619e8126a6d74dac0f456dd902a1f92b41c74f0a914ce607880b6814f09dc99c40a5814e02943565671838a3e6ab2fc325006559260188224ac8f03ac255563d91e2063c019563b8d7e11942d5847aa8230584a0855238efe548a9acd4cb26b258ce0c481852751573607488f6aa5716cca95554988c211ea9efd3a10dd14dc6226842ca68f32e42eb8d0e85eb09c416142ed85ea1a8c17642df8da20b7a924c60d0d96234291fc9150f2d451e2cc859b099e17a2590d147164148f61918ccea28f1f7448a933a9eab4ea498283ed0e420ca40194e6d92065104312440f8c2e184c2074c4d8d625a0a5f7d3e117de181a3e9c0e729691da63ed89128ecb1accb3f4759a7be4232326c28511c5147680e92eb09124b82231c3e30ee5107621f83e9090e14721a9c14b2c750b3629c814282cf4fa4448855e827f0b340b390e9027e020cbed42cd883a490c0b390e9020e41a409f8087005e5f4420e9243059a48fc1a9864d02ce43a4083906901f658a220ec2cd247e059c874813f010e193a1a9c16721d204fc043802f06a6492422496dc86a700bc0b390e90c9a041c834813f01f609b413982792402476c918833d06a6490c23181230f961fc4c03978086a7059cbf742cd82ce43a408881131cd639b4166843b087a490c3ac9248859b059c874810720d2193409f82cd2402099c8ed826b2462043c8a3978f02ce43a4083906906a619343e68833027e0b34900826b2462099c15791da859b04fc03f80272fae04fc03f8027083a0b34920964f027d10760b390e9021e451c026864d020e41a401b835301f61d94009841d10ba216c3e387a101ae490409084d908c6490cbce81d1248d1d96026864d02ce43a40839069006e043c8a3813f06a61d942118645249209cc13c91db24620cf43b493e90f965e3a3b4c64d02ce43a40839069027e01fc1a980fb004e03447aa80b7023e0a7cb19476582ce43a40879147012a0134326810720d200dc09f808701f600bc42e87c70f3a0fa491e840b09b20482326c16721d2041c8348e6b1cda055c0aa92430ed248c2315d71d0cd518a608b963c88c704fc043964682cf059c8c297bf2f810fae15c86ac840b121cbe54167827e01fcbec413f827e0424083914721d2059c0da91848307113c0444167827e059c0c197ad0212451c08390e901ce5fd20c1c13f020e43a40408109228e009c0e497d6827f0d4c07d8021003241a40c192490c5218ac921844908c604fc3268161040a490407a97df011248f422684e12fee48fa102c4630c9a0584315924320d20fac270923d040a0134023923f1fca112c07397ac840b41a4315924307d600bc10280812fa1081683480fb004e118c08791470c9a18ac92183eb09c248f426f92450c52060c924844906a604fc01b93e90f96047c19787ad282e1e843fa84d902c2008400c802d005e02240d2844b1eaa48fc04780af053e104411191db067a08149189347039e3f9406382cf2cce4804a81824a87d7118c3268161027e060c924862b24861124314906906a603ec01080190f660134023923f1fca039c044844b07d648f2326c13f08c6060c924862b24861124314906906a6461432692410bfe1d9491e84e12f351d96087914708920d4c07d87650f6601340dd923f248e14e4a7947658bfe112401b83532c8e112c91f804d285d1936231810f035241a409f8183249218ac92184490c520d4c07d802701e25c44bff923c827f118c315924320d200bc09f84e109be48f4922864d230a03849b8464d82c25f7c0d28c4c827f033c2318021003204fc0448161230a034c06c87d2827f060c924862b24861124314906901f604fc92080e101ba46147aa81a5248a17e409087cf10a6158209fc085027e) (ReplayFast.packedGroup 6 0x646e09d8d0cb2330fe4286591785160b12c8ac4490f612456a008915107a227c25e85d10f321a142c15913aa66048ac88c5bf2959590e0f89643041d4c662e49318b21f172424f8600b21b1b642ea8798b20f1b642ed8798b20b0c7c1df961f0f0e6414c8347598eb24b22c85c7510dbe195a15bc2b7057a1ab2c84c10930251c0630583ff0e01193636d864cabab0becaea56b9851e5ae273cc0c10bc2401a39cc7391cf1641eb0f94fead1712e4b45590591f61a1c998938a900b08d44025903846a201458c5901850a63f2acbc6152b2d5ab636f96acb1db0c7c1ce5727804263b23a2c31f0ef205f4c6687452e4d63fe0888146b1fb63e41ca58fb8762556cc7cd3fd0f195a2e2d4960bac1619f4341968b0f09622e35082f0a1df0f6c87757edb1165fb2c7bc1a7058563d62f08cc2b1e716ccc6b57d18d9a5f42c78c6b30f0963be22984b0b1db01bc09a58eb80fa0c52ab9c5d92ae5554630595512a3d55ceab9857cb1d324349da98351989063e195818f0749639e98193a71975635618598d4b1cb18d4be793c0ab2f133cacb58e385065acac70c283075a5acac6fc49b18b9637623086e52a0a1242ac7c90111f623b49eb958eb1b70f1462158d987963002adcd3250f4a56e41ca58d78d9a5482c6ac28b2d215c9eb93839cb1a70a0c1d898bf27fa0e52c68c77b0506431623090c4b19f09b412646898d1e1a2499a88e8ac171dd447588ed121a2404b0558cd877a0c7c0be868a8fff1ffca3b481d8416572c40e8346b1970f14b4d53ad8db617649d658c9a66222c270dc2fb1c35631e0e28ff8b0db119cc3658c58d8a0d7ac61c6a30591582eb058784b183062c235859c8dab183436a58bf876257b246cc3af11b156a69c095a8b17b1ac445158bb835a06cc04c8192aef709a4bbd58b9878256fac5bc193035162d6b1081a8ab5756ac3c258b38e0e184c9b18356b163331424d8d42b15f16cca4f58adac420bc2c55c6ab08d211acbad8032b1532f8c24d8bb6b14f0a0cbf44e79acb639e2c52c6ab0b35628e020803f06b91e4e36c84610f2562868c390eb037a3f9a9d6d3ad1195627e0be85d92b8615f2c4ed3b52b1d5c162ef9704ad175a2c47d57c3af8617842ec8cbaaf8734a42eb8cc691b35f0c46c589b8e121522c4cc18d2ad5625e8029111037a46b2c4ac3ff1915624e05582c2b12305f4c1556e1b0225b82c46c5a13119623e22a841291af235caa4565b8086010431d4e799cf2596ac46c5bd28c5622e16181a706a905a60b48134b11321b423d453780aa520429b8118b10f1a9439058858892059ac41c74f0e6a0c8ca419576b103597c390587f8cea102ac3ec7270eea12dc32447b98f361ee2c3dc6e3259556a62d495a8b0f31cc4a7156818e125a02ae8c7492ba161de32e83f90c6961d63a68654b0e71c2c3898772b0e31184451586f8392407ac36c6dd114509260438248b0d7175ca315869831a5fca467c235119d619e0fb8248b0cb00ec01a8484b0c703fc08f5861806e00ec27546498c1a19223d1c7fb0f45514e017803128a5617e24d9548a947528c312585d8e561ad4c149388b0b711ac234965f006608541ab5859ad4e5792380c4e511061c02c2bc4cf0e411b5636a88d0abcb169caf2577f8e7254c4aba82212b4a5304bbf8457058602d49b357bf8d9e126c3724809af7e60aa3a2c8390b021a2447646498e8a23b216ec2dd10121922bfac3252fe9615608481348d171dec44d88a111da5004345839cb0a7115420558518d8a085c162582b8b4e60aac27d1d51faa075c86757f5851a5fd2c26c6990d560b2ac25d621035d6126020803d05855fc60c98109036511be23786e8acb7596cbf88636b08f07147f35845aa625fc4aba5843805e064ac20c6290325569639c95a4b04b169cc12583f81de02dac1ed18f2262073485e50c58d86228a7e5cfcb03ae43127e7d0c903ae3f3a236cfc72182075c8d243ef87de11b2c1dcfd12196075c8e85671b07659c4883583b838206f47fd5839afa6466485f81d71f895f4ebe990ff038a3e62c1bd025209a075c7c14f299e8a3c340eb8f28b06b12e42eb84670b054f6e36793dab06707147cb5831a4c60704878582f852a4f32b6ad6d527624eea844c4e32111609639583ff304a60ae25c982ab05b1d3c2a1547ba88221b4a3d582b88ca1602c14d68f0dcd609e3f488b0b04b5aac31252518b4e4942c11c6d10dcd6086337981f8e9a195ac0ec1b301de4bf273cc2190065386e40586b70da209fc45182df1c36071473c581b87de102ac0cc7310cde540cc0bd7cf0c716056223862ab02705ac09a581180aa10a4019580f8cbe3562457c8af11b56036a5a82ecb01705940a153dda7ba1aac2cc53b385de4ecc17b5809a39e601e9c38548aac75b549d883aaa9c718ecab18222a8af515c25e85d129c62432b4ac7032d2960161de8c22b00719743735801a986033405093baafff5b040a2815f06b15fee35c87250c455fe6bfb96f50b2e166426b846b00655fde26a84690b29543623285ab2a1a547abfac21504015fce19194caafd75facbf7c71f0b295fb61aa964b0586066c2cd57eb8b32165438484d506ae0854b7a57e98f0e4ff49ff57e38f0e2034ae454c7a6562034ae053f788ca16aca6348b38d62197c45993f6afbf0ecc13f82fb265651dcbedc803120d))) (q (ReplayFast.packedGroup 6 0xe6a242c0f12d1911f6242867f08f967ce05a82c2a7cf4f9c0f459bfb37e23eacf8d8af287e57a2b0ed4412b95242648499f10de65872cf8d3950dda2422beac3b12fa967be1df96d0b3db1acc3c356af8e865abacf5c6f307355e3632d865707e65e32cf4c7352d32091c1358356b3cf09cc112429986520a641d559e59ff246740de9102a62717443a09312b3c7101ca7159e1813200cac2bc77d30ad677e1e285e10f31677639a8041007e0d6aa12d42b28491ce62358738b3b717dc95f577f8d8a5dfa3f7c25b0602204c3f787b133b3001c10659d78096503aaddc77b2b7556c60be95b10dfe15f2ceac7a533a75084a8f59d1897a05f42c147dd8fba160ac55c8a3315566b69fe937eab77175c0be8467335a20ec44e95bb0dfe160ace7c0f1269d1f7645087dd03c1673663a83b115f966be35d93890b5a66bace2d9c52711672e48098aeb39317a42ca59c78b9632faa95c3ff315e53dca9559c5a87e62bace1c5c90b7e316ace0c3c931ad66fe98193c8856b0ad406d82b0aa134f5ca844c6fb11a12be2578c6eb14b0634c529576b37b05640f493e706f966ee96481c3203d66e636f8b90b36f0f14b0359b58b9a5702cd9c90d0f4a66c62d8951eb35f5a9ccaf55f98a9a57e2b03c7970f2a1a1cb0348d787fe235acd6c28530d9549ea8f890110fe240c43684b907fe549cb1d85f309c91a2e3458582b3571d0c3cc59a992225702cd3c4b907fe169c2755291a52247aacd2c1eb07cd61661ff98592bd1601e3848703300e14fa99ac777063e4cd49c553a58d6216cc1ff93a5315d66763668796b2e309fc17d82de939723f44e5592f85060ec4bf45921893e34f447e9300a91f174ca4753a5a74a617aad4c17d2b51647e32f9950b157240ca8f56938e866412485d3d72662242aaf5c8410769578e3598d3cab5360aca6ed381315d327e0ca83e6993b32349e44c9b9a7a1704ad44c95859e0f42646c90d0f4a62ba641c0e7018d31be36c85d50f213186233999c98071b3c3688b66975f232cb5595e884fb09f464e4b558d9a177c3a0879095bb113c217427d991a09f463798af120a1e9c47d9303120621d42d98c612a4a327a4e5c5c72bd527263a7877284fb1ccc6018c830b6a132464689c91396326cc978add193a1accaf1828d04fa1aac14597f90b362d542dc96f50da2128c2d88c950a0a14342a581330c022ebc453872929b9325664685b10eea0fe42038c950c16235c63055e3993664bc56e8c9d0d6632346018c830b6a132425185b12bc63254392951f12062414b499921288222543d3819b31561ba417c82c905861a6410185950c4a16e41fc991f0c0162ae3668c9eabc7323464e85b109461acc6018c830b6a1df44e489cb0c261b14cb88baf0e525284481969332422254095819b05960b2410b82f93156578c374592f993a326c64684a30d6e300c64185b5099227244e585b1334a2ebc099850d2d26547c64a8ccf080e0c94c9759a58b6216d41d984a9254d648648287a7120621b426497b10b3616e422f8601324211eab49c9050f4e240c43684c90a1214342a583f90c0211ec2dc9692980732342e08c03193d644628281a30a15300e64e93992b92300aa4bc6bf0b461bdc37694972959574e9cc95d30f2a227c37b9910b083229c45293b52606644437b8794814b0294c2054e5abce0d4a9d5c8992756559c3cb889f0dda19eca7259a3813e064acd0c5e127a9667e132942eaf93116cbe4599d8db2515accdc5c533331d049f05997893e1acc30088fd0f0966562e79498a78f16fc9e3599386321cbc47559918f2e143c486598f8a96181acc6c4c70ac6150aa07c253281d662e0a281410e9e59dacc4c4550086013c0748170b30f131c39985630a09661619583aab227055c07f9912b3074e241ff9858b3031de446a84bd29a965fe2e994988e7704cc39d8c1eb2fb5feca1f951eb2f71104222963ab2f30fe408d850cac4750c4bab55a5826654c4cb895a5080e588acbbc0fd0f6565d623288a2ac87094cb2158b38e3a62caad3c72b2b4d5b3e2df96ceb20f1d04c8359738efa565aaf4c72b2bd162be39398aea7131cac9c455cb8d7a572a1a4c1f9069159ce02596729eab01547aa5969870665a2cb8c6c5026654c411082cb2b4a101c059965eb22f0c2cc8b596f88ca168c24048b78d7a572c10588b6b2db054c3d9596b90ea552a984c6bb32bd19f625c85a92b1e1e3433e867f11da226c984596984e60d52cb3c3ad165165960fd824ea9d753ac2415963877a0e72cb0c6cf19b1657e1ff9958b2bb0ef4c6958fb8d8263eacadc90310da656246bc46111ad656624c9548b2af085cb255955914e1802ca9c6cf093e1b92ca8c6cb0dc9653e11683748e8b0ef43a2594d84c65ac2a28c31f28a1652e1428394a7b71ad49ed5949a87e1e12abec1332af9651e1f6840cab8f4c949da95c6b28b1cdcb7659438df652b2ca0c49f0dd164fe17d993d89461ad4374593b8d9a1b92c9cc453081564de2d68afab26b0aacb5850c58db2431298ec5c9263964ce48693b529595ade24c96b6b263179c964592facbe5bd4235859ab25b05d40d858778dca61dc23f55c7ab8e160ac95c13b156561c635f9870b2531034286592788ca168c9fc59258ef61b6c14288a2b2471dec14186b7114564861fc991f8a961412c8ec4550a19) (q (ReplayFast.packedGroup 6 0x378272bc61307622c7c09999f115f9393e3838d570e3a0d5c10186a70d2a263c6ef82c89bf337e46e683671bf5377e38e99dd0e0e687a4c7c6130c2a0be41858b8b172a2e4c2b086b9346e263a6a6c615268a1a7435386130c3201c40278961044a0c2c1784bf39d06395c1b38dde95075c5470c498fb0525fea45fc6151ab222cc5c78d570e3a1c1c45f8e81131e2a0c1ac98b3164755e4b874a838c2a2c8c3098d4d0c3208a4a268bf2931f185434e86a70d2a0c2c16282c9127f4d14c5648bf8c2a1c74a87827d15022a0c6ab86a70d2a1c1c1d883af16462fcc1859a20916722fc30a8619059e093c309994b046a395c1ed893f19323294a1b8725040622cc651493f9caa393c353871d2776263cba78d6d055624faba7ce551aae394438e86130c321c1cba7819b06b208a455f82a71c6d263e38e86a72776355c7288695053e5d6c164974f0e3a1a9c9dd8d570e0e263c0cd8c1eae9f066cba7594b917e18545418a81349a09f2b87cddb06ce39529b4c6a70e3a4da245fc8bf0722185430c82cf049e08d4d4a48bf917e0c7c30a8619059e093c3098d4d1ab21ae4adf8bf335265c3ccd6994aae1f18543098d4d1aae1c74383970f06ae69e4101997d0b5e3502d49c6151506355c7328e5707b66912b87cd570c2a0ebcd4954379c6e355c353871d0c261a543838e55058a0d5ca1b48bf859e355c38e86130c2a1c1c45f9a97046a353435c95bf17e60d5c1ac8203026667c4b875a978722185430c824f352b0f4472b5a9397e604ccd1f4d57b50e0f5cd4d9a93352e0eec6ab8e56b5276a4c38e86a707ae4c5c3098615193209f4c07c65f1945355ed4d871d0d4e0f5c98b869d07c26a1c1778615352e6a6474b9a97353608d430a869d07c21a9cd4383d705de1c7498b9a953526355c1c3980f075e68d2d4dda930c2618546258c510cbe3152d4cc3bb35296a5ed49869d07c21a9cd4383d705de1582d4ac27d046a2d6ad49c71d0d4e0f5c98b869d07c26a1c177876d1cca3ae473e8ec905a62d6c5a7839306d63854afed4cf1be522fec078d5a8ac3184c30a8b8f1726197c5c54123abfa158444687c7024622fc6e55a8db51a3b62d48da8b1c5157feaff8449088e3b8aaffd5ff1df96a3e30986172e2d6a3677a86451cb96a2e70c86451c6939b635c87251cda547ad44c44308923b3ad43c6150c325b9ad42c6150c2e10b2d41cecb0c3e390ad40cd791afe13846b15a7f93762a0c11a8960b01f184c30a980eae435c846d65a7d90aa38d2d17da2f1ce96936353871d349969ee62b8ba5075e3022d3ccd01046a308ac64d5cb31925a6ad13c6130c32689ad3bce451ad611cc7205a759af211d47665a439c3a0a9c7115437a6b2690c5fc5359a86e0ecc1d88bb2931f1a74352871d0d2a2ecc4c79359157d69ce6ba8e9d08e63a92d38c6130c2e1042d37da391a8d69b64ae89612c6569ae6f981b51c2969a66b48e1d0552385a49fc93f127a58ca6c5cdcd1b1606f46fa5a6781660b2ad32ce171c3e0cdc7115a5d8d2a1a9c1629a5d1cf9698e7338e3b055235c2d30c25d04c238e2d2fc3f90a156976383871d06ae3a4c7268eb9066e0a9c55f59f788ce67dad2dc6150c2e14cc2175a599c6e187c72c5a578d7e16c43c55a558b12179ad29c4ff345169461d9944cb49f4cacb3f8ae0b49b58cc9dd485590aa385ad25c1a1032a51faba6d74d1c4569262d18d34b01f603c6a95a479c9a0cdc75c5a458e3a677435386130d2a186438383572d12679c9d480b30591690e6a9820b165168d630986153469690618d969b050606e41cd5a3f8e3a1c1c1ac5a3d8b765262d1dc03904ba50bad1cc5ab0b6234a2d15c6190c2e68aad1bc6d10d962e3ad1acbed0cbe2fcaca4d9490c4166f606f99bcb467056ca175a3186360ebc1a15a2f9b6613847375a2d810201fc33c5a2badea4efad14c455081d689e1378224ae6f5cdc781576b9c6a5dac70e5a259c92187c7685a238e36184c30b870708aa142420856239c4e35e470180d902a6588ad10c2c9343f5a2405993a8aeeb043cbba5a1d86720cf48f8555f8e6a628caaf5179a2f246341548f42b4371b1433780c2b43317042bf5a17a5de407c24492e4b42b16f424c99558b4a6554d09d3b50f4a52b43789a02b4231d343378658a37b06f48de84892389683646a8c8533363222bdac0412f69193e227864f2c6163d6c7a9a0cb41f014402a8548b40f27ac4f48032b1eb681c2e698f4996b6834d0385df0bc232d2d03c5b915262a3cd0358098e266022d06cca30bc2318aacbc055099e1df439095970c2e4ea403d842cb41717cc8d45a09878a5714993935e84770d9c11d5579820e55e20c1c0550305681e0c696d4a61316b49844829921a4c94487881b12222004a2086bd05060c6c1d6872d0416572c9c582b106860ad41a386250886098ca2d47c3913e2414d01400d80d61ec442787c3001a107a325c8290c95681636d8908a7034e04aee5a038b56527aae3c3b32d99553e1de954e922b06dc80347998ba212f448a95c7073a24343438798b403113421759ff86361ca4c7e59fd8e82177c3cc59fb8de61e1ac40c7350efa1a942359880b10f1df4c43859cb3f31cfc3cc592f8d8264ba39cc4d509ae132434c8738b20f4c9cc8355078972541acfbc5d70afd62f630598bcb3eb23ec3c547ab8f56) (ReplayFast.packedGroup 6 0x504472c82711c823a74153953cac2f50dc01e80ff1caa1f1c13a9617023e055c0a58ecf1bc21164a0856178c32184c46994879c820cfc74e544d9c4e380cb1081b71b3550de72a87ed006e6a1c72c804b29a2513473782552c2e389c0a99437059e0b546cd975d2e1e585cd438e59289a39bc12a804b290e00dc6bc959f2c455c3ea268e6f350e396401b804b1caa1fb4a6882552c2e389c0a9943705aa366c16794c2a86f3b34a1b9487060d585ea268e6f1caa1fb4d438e5929a2505c08d871b0e0e585c6bc8197034a3b4428693bf2841585e055959f2eaa380cd3a81991da1567e3098619053e0aa4b0b8e40a89b39543f69a871cb25344a0b944d1b365c3c6bc808d015e0a7cd13959f1c815c3e30c861311a63904d438e591caa1fb43e38e9d067e54f414f983f0132380c07f811f02a64da2a26ce550fda6a1c72c94d12cce5132b7ec33f023d599e02782751caa505c309861900825ccc11288d3065e0a7c6bc96352eaa052c70197751bc1513672a87ed350e3964720944d1af2567e74e82ad2a795136b0a944d1d39534676686130c32038c06b80dd1cde366c6bc88d32c2a3a74720944d853e54f272ada871ca94da61ef8e268027599c322801308414d062168eca9cab396472a8de10296513402580372682033c3d6948701d603d49b45487a90e3b329a0ce551bc21a7435383e129a2366c9a08ebb05de072ca698e02a9a307549a08ebaa90f1114ba487711d9d50de37194369cab39641f08e6f04aa012c01b876d1dae3954a6887ad01be521aa68c153290f0f8c713544d84b250de3b68ed6a6834d041ea93699b3606f4713534187aa389c0da94b51c053a0602582590f59395621a9a89087a37e6d2d8eca9b271c7438383592c35355e07e9486993f054c08f4c5184ae0d9c11b4b8fb48e3a4a4ddc0d301be364a4c7c6a70d2a699a46fc03f3495198674081b5036e36222b0c66111be2e3c2b083b90d4e1a541de83c716b6263c4dd830b058926ee33083b90ac22e3c46f83c7077a2d6c4c7861504fa2ecc3098c511aae2b84105980f137531461de8c98971f19841dc86a70e3a4c5a4c7c69d0d4e18549a2961b05dd15866fc86150c32093c33088df0ac20d8c1b28dd300a2263c5c78c9f1ca9263e46f83c70cc115869a082030d4e19841dc83a30c2a18646fc824f1aae237c7289a990ac2263cd1345619bf21854353866107720e8c46f8619049e355c7289a9926d2158462853698c2a37e430c824f1aae3944d3f9a44a683355c38e870706ad37e633083b91aae1a74353871d0c2a1c1c6fc82ef268a0d5a98fc2a92d6137e633083b91aae0c2c34e86a70e3a1c1cc598357344e0bba628ce9306c639924ddce3b1c9a0d8c45f8e3691bf31544dd93690c2a31446fc8b4f0dae184c6258c570d720be46ab871d0e0e197c37388df11ba21643d297fb26fe080c1ab9a7a9bf326ec6ab871d0e0e0c2c5689a2726d20d5cd3d86131896355c38e870706ae50da4ddcc5518ae185462886131896197c6fc89bb1cfa19841dc869d0d4e0bbc73282d3169d37e630a9345263d26ee9a08c5693731b2c9d146618c2a198462889b91376184c6258c571886315432f944d1bf2080ccbe859f0b4a68ac61c544d8cc2310c62b89b913761dacb7e934107b60f940538ec19d8238929a0d341263f184c6258d570d4e1c7434a8707263d50dea268ba4a68326ec6ab9a452e494c7e162835715a269445d24ec98c2a1864134824a95072a0c70f4e819b9e07246c64e57807e186430b809f021200ca6ccc6b30d7235426a6c08f2d612c8e18f893f850663f245fc6150c3222ce136824a8cc322cc45f893f1d2e355c7408d4d0cc22c8c98f9a4c9647355c5918e811a9a262cd264b238e3a3a0430a870706ae0d649a28b228cc3355c38e87070cc2376c6cc957906b136661ed8e6b1cae035406d8d992c4235d272bcd571d02395c3308ddb07b639ac1308bf90c262fb435c872517663b2440998a706013b266ab8e8107b639ac13095791b7226260aa959e8cc3395c6ab8e810e3a184c30a86190e0e01241b3814f1caa092c12782e926824d14128826d1b3239ac1ab8eb901aa26245f69a350cc20c1a72bcd571d02353430a861906f2395c72a824b049e0ba49a09345010636647358e3f2ee253446ed81c91bfe5bfc6ba82a91d070234b584e579aae3a0419786130c320d9c6ed8e570282020c0af82272ea1395e1978d571d02184c30a86190c2e041cba89725044e3ae40438645085a3a826a6c05100a65c3a49fcd4d11661a7435386950c2a3a0cbb68e57061624fc1624e578d4e1c745ca8b3f075e395c5ad4e838d4e1c74727950f1caf69b49dd4e4fa6b23294cb38bf89bf3355c76483db34b9353645f88b31aae1c7438383571a9a327e30c86130e0e355c38e83571c9e089404399e7344e327c30a87071aae1c741ab934506b2677434e86a70c2e6934b448b5b27520bc4177809f2af210b46fc8de3036a0f74d484de39ba637cc3228de2993f1c1c6ab871d06ae393cd138615268a0d64cee869d0d4e0e4472b81092752027c17883d1193d395e6ab871d0e0e0d64abc8d570e0e1c741ab86190c26393c112808733ce080c1ac8e571aae1854383871d06ae4d141ac99dd0c2604cc6838d531aae37e40be8d350c26185c2069a2b350a068cd4881b507fe))))) (q (q (q (ReplayFast.packedGroup 6 0x21c2818dad09b25c7c72a8e351c5a357406b80470c2a18640808cd1083f092cd48410182ae00dc21c87252a3e39b4480825f2f2e01ac00881030202213c20f86492f95395630986172d450d661ac80049b7b3bdc28c8dea86b31a9405c80d7008e010c353871d0c261a5430c86170e0e36f446f971f0332068c05493bb08221034039808708ae00cc07d8c5b2eda0d641644c5b89b21c7430986150c320894b0c8e5518b6391cbcb824b2895316e62d8ea91d72097cbcb4e559ac636e46d782ad15ca38c657683af15a50d661ef83589b7b06946de4917882a02e4002859f1caa237c48b4dbd8342279a62dc33f15cb2e9c5dd83b1155d279e38d86130c2e1c1c208840d08aa142246fc6130c2e10442068073344604ac46f49179bea245c23a8d68922f010c30c86171bc2373c48b89f12dea075c2f38e30922f125c30c861713ce5bd42d5891693cf18540298dbd13ce1dacd4849179c4637846e789db2c66316c1d883af03aa2b945da89171c49395605c859f0e36185c30984110e0e103422a850900e6395409588df1c4539562cf871b0d4a05d42cd86a70e3a4eec72a8c6502fa32f272ac5ab18b604cc1d78bb49c8318549b74e27a84650a2701c7250d7265226f0c051021e23d26dece2b1c5a014402a8d9b1b9e50f471442afaaf21512002c0051b7a55e472082af1b361c6c3838de11c06389c76885052841366e387871b00a201542a242af9c820abc2978de11b363904157852f1bc2380c76880051b7a1a9438d81950b36158ca104e41800a36f4bdb8de11c0639049df81951b3539062f182ae9c0700147018dbc9c4f00146de803f3456380e0d18d9b9b36389a6efc04f2b15366e0028dbd036a06f4701882f1b3535e608393a8917f041cbc542af8d4a0abc6ef8d791da63b4445f8e030aea1c6c2ca80051b7a184c30c9421026639541148e411cae3a7415685b11619395e6918bd504162c1a72ac0051b7a04ccbb68ddf9da60abc76888bf1c0615d4352871b0b2a00146de86a70e3a06847138e9d277617c451c8c811a4e0ebc1c983b117aa3aec583891787ae377a45fc0051b7a20bc6cd8ed3032a0714713482f809e395a3e0c6150c2e6802157c0051b7a0abc0d18e26855f3b4c15781bb1c050c0ea0b9754855f00140ce8dbc800b001472a8e870236098412e8e6f1b263902002c2af1d9a39547438155000a378407e8917023e1f2c18187f11d9d0c0e07e80491d9a39547438155006e185430b87c50f961f449f484352e9210e4765842f0a2204f41b388bf1cb100161578ecd1caa3a1c0aa803700a21f0441787cb268200146cd80470f5a1fb41818e41067a5e3c08f8e0301f6003c10688f52c2e35e247ac6190c2e00f4cf04303855e3b349a087c11caa00146cd811b0e3a1c1c1ac8e550236364c73780471d0e055401b86130c320d7cb9282291cb23b5c14f8302800b20bc3e580511caa3a1c0aa80051c820104bba8e0301fe23d408f4005905e1f2c9ad8e6f055e3b349a087c100a239547438155006e0cf4bc7811f1c06001400797750f5a00f43f68d79055208329adc0511caa3a1c0aa811b1b26390419e978f023e380c07d977500ee05029a0c0e301c239bc1f28e26905f0abc76687f1105e3b3e07180d729a239bc6cd8e591bf309a44c4c2e326b520be1578ecd0f8239547438155006e1c3c38393e9009a3b2c417844f08a21dca417c037055e3b343e08e551d0e05549f4804d350a3b2a3e0c435088a10e46fc8ece855f0abc70180ff1caa3a1c0aa8917023e1f3441987c11caa20bc743491b811e036c05749179caa23d474342af9caa3a1c47a82af1c4e395408d871b0e3a186430b8707131235e49a08e4106b63a74bb682ad1236245c0cc96f51da2143455a85a715614d064c48e5502361a9c30986950c32364c9a082c90451262615781971c4d0abe15780d3290d0abe72a8e870f820abc47ac3391d391f06309861504a2099476b845b0cf10abe72a8e8702aa0abcb548ebb03d226243de8843102623d41ed8e5502361c74383835b1c823a1c0aa871b1cde50dc3e08d79033e3b442868e9d054e0edc2d78ab08f8300dc15480af2c6a246400587c10f5950de3538695058923d672a811b0c2618646c98e6f268208a41af829f11ea396418082cf05aa534c6cd53419caa046cd1f49899caa262474342af9caa3a1c3f182af1c824d041979436a6833954743811b1b2639bc1308155006e184c30a86190c2e5c941138ed7010e59349a054379caa3a1c08d82af1c82364c737826113121f8a417c15507010abe3f1882f02aa09741574e55a86e513472a8e2707ae3aecb54c1c3290d599e35d96a8ac47098cb265369811a02ba72ad3691cde5134a1b8e55282e065c74e8d790556036c057808d290f5e746cd5369a89a39543e386130c324da46bc803d0132234c7208e9d067e065c7138153023e03ec07e93a900a237829b4ce55282e4da4a438d9b011a02bc14f9a272c2e3902a43d369290e3954b338e4107be389c0a996352c2f0ab474e536981b24da2a43c32f2e66521aacfc2e529a55136b0b8e271caa505c701944d1af2567c1ef8e6eab3f036cacf9754ac2f380c0a9970ea89b380ca2696171cde588cb87ce9d01fe39543e3811f065e0cfcb998e40ac4705b4a1b80f1007a39543f6815702963b3c6f0845926ae) (ReplayFast.packedGroup 6 0x477180e11c0a57fc30986172e865d84b9d8411081a13642258d8f19a2067c70540019c0a0014d478101000217fc09180df07c239ca091c101000217fc7028005351e57fc6bc8d8f02b6184c30b8123006e01ac429841109b22b942ae49c38a8a178a091c101000200140d59a8f0c26185cba1973a800306ac0029a8f2bfe35e46de86130c2e103403984110a061364702810102b6010c30a9a4d2f3636e46e6800114be270c52983af350e048a6e6cd8f346536f60029a8f0202038406f8daf2e8e39ccbae830b2c2936a63f181e902012e3e01b8039006a2e3c6b14d8fb50e3652572c5110202056c0029a8f1db2013428c8de502c6576c7038cd115ca37026bcce410009357607d814299a303fc3d94c5b8c26185433c4bb584c6096c1308e4d069e3a4a13cc27925f52e3e6b5834f1ae12b9628885192f6e37924f3c0511af106ae00286130c2e5a8c0d5498f83d25b7418041ab800a6a3c0d548df81be03646b7440f836a359a0d5c101000a5ca4aff8d5d19a206ac6d78bb5081e368c6c78b8f13cd103e08080051aba33444c780430e36184c30b840f02b605347718e471bd20144d1593070896104476d953709123aa4d268c5b15ca082c718440f976a04040028d5d19a206ac6d7840f2bfe39bc46f825f04c60f8471c48df800a357466888df008e0404b94942e91bf00e446f8e81033637da5dac1010356103c6d48e6f1c2a06f4afe49e782b600e45da498f8086184c30b8411081a279c039812b131e4ea26cac04d0096396a231cdbd1db906ae00286130c2e1044027810103c60014021871b0e0e1424095882f03564ea2207c0051aba3344231840e9abb021c9834cd18e36184c30c861719a2089a207c1011b5e3574aff9729000a103c6d48d951b1e099401c942f171f01347208d9c881f39640808d5d1cde103c6e68b8f1bee0cdc6ff4b8fabfe04046ae8daf1cb25ca47378dcd081e011c0cd8b8f1d02667a6e6ce891d1e37ec0cd84751ae135760ad8b6182b23a32207c0471cb204046d795ff2e52001402186a70c261a5430b8e6f1b9a066c165840f081a01cc2259a2b2c663a045b08ae51aba2ed612f942e95cb2b945dd8bb50b563ab25b0ce451c862d8471f4e81807200d46b54e6f836e04026e6c1bd2af2373272cc9e7000936be070976e96c3122457248df806e00e46d74463800a4c1cd1180050c26185c208882f0202078c02786170c320014021812b006606ae04b81ae8203001408081ab11be118c1f18b611c0b1c1c387877299a354dc208440f8e361c7430986190e0e54dc1ab840f010e08925b0c0e734a626260648917812e027c0d8446382020014b8f81ab08c5237e0d58101000a237cb8f8462835739540024101800a04046c686130c2e5a8cd478e2b0356013c02189891c5e245c9d48475012e35a24c4c6130c2e5d0a48bc6130c2e04ac20841ab9c6a38ac2238dad16c235a406e81ab122e05540ab8e1f331238b248bc9891c2e37e470c81f1009638d412f80390086184c30b87ad0f8e33446fa89172c5933466fc8e1901d2013c04f97751b9e59cc1b5959f1c4906ae7158b611ad203746d68e35088e262470b825f0072013c02186a70d2a5dacd3482c7127206acbba8dcf0c26185c48b8648835724e46b48dad1bea5d543de81ab0f625c7cbb34b619b5a184c30b8b6102ae38147164b61809e185c30c8043012e00cc07d8dad1c5638d44c48e1704be2d840718e1d1bf238640f88cd1023e1f2c3f8820d053e5852668c3e12e012d8e7128e171bf238640f880fb012e03946d68dcf06d6598c71187c52df92d865b0804f0c2e18640218097006603ec6d68e351c56111c4c48e1704be184c20884d90f652d863098617009a54d4714498996c2279c4c4870f0e0e694c3b94b6193121c3c383971f0ee5262671a9a8f1c56111c30986190c2e09c4b99834f044a0cbc6d680371cae38b40ab89e71312234c208840d1c3a1364225976501c6098c714804d3225262601b829f088e1a9c34a8d6905920374b1a8e81131238621acc27926cd0406002810106b200145b086170c265f94d1484638e1e1c1c2314b61800a02e46688b630e36184c30b87071cae14240cc81a5081a021c1f28b6101a2035c6be4b618c32184c34a86a70592089430a936f04962d842448e071cba39cc7528d7d012a36fe12a82ab05aa5ac25b0c0471af63b6c6df8e5b1c862d847508035088a055c19f82ad281d395e30986171c0b11542064d5d9dea12247704cd1b51e0012665c3672cd933262e497c296cb1724a1443598c2a4dbc714848906b10406002861502022d949b78e2896cb001430986172e2e001472a80b916c62d940d289e698b7332c57483b118bd2d9605c8e411b7e2d8406b80470086184c30b8d7b011a10344f38073010e115476d8157033251fc7029a4d01f6104426c962d18b61f2c14f87bf015d2d8630a936f1db10406002810116c20d625b1c1a311bd2d8672a9a8f082a1a7405c86a70c2a0f7475f8b611d926a3472e82f705b22d8a5b0cebf1dea02e434e86a70c26185473982f305ae2d845b1865f16c9245e26c84108c93052ccbb43d9839e0f646bb441f8c261854a3843598c26185cb8b8e2a82030014d388359000a105472a86130c2a186430b840d010e040420f8cc88203184c30b8005082a245c1ac8e2f081a)) (q (ReplayFast.packedGroup 6 0x103eb13978e87b30b5418040ad8dc6111c18340638d765b4a02fc05f25a61224967405f891e1234966400f87a600041fc871b0e3a184c30c8707001e017c6e781a50342065c6f58dab0a1a04646ed84e3015a362406a80631baa37cc4698dd12696187cba9406380be035c06a8de511be375202fc00f07a600041ec81a1034e38bc02f84711c55017e1e9800f07b2068402f819b0a06186430988d300020fe40d088df34fa1c740cd86a72776388c30a8df9015a2b94d48812904fa2fa41d78d4a80bf003c1ec819b07a606846fa81050e3a1a9c9dd871b0d4a069c2cd8e2f00be018c00086130c2a387406a80e31b1a38ac0568ae5025604a471483e9081e13743e0834f06be5c945419a8b189e3114a9587d68f831a5471786a7058a385cd21967a881f388c3538695081e0b1470b9a4315622bec1d78ad4881f184c30a834f06be5c945419a9118390f6600783d300020fe438d87070f82065c0cf8dad1c5e143427183d91c3a0354b108d8c87b30f4c7118dad001e00041fc871d0c26186438388d307b2385c1ae840f1b191f0600783d30e361c7408c80ad0a061c6c38e8119001e1a940d2859b0f821fac0e48e0e8fd700041fc87070e361434a1047c18e361a940d2859b00020fe4383850d015a50846d245038cc237d2207c33f01ae2f0c71588df34f90f6630c800f0c26234c1e9805f00c2033c38d871d015a04640cb94d305ca2d8a056c03d0c32185c6ef400f87a600041fc871b0d4e1a5438383d901b6140c3f5840f0f82003c7388e1d1baa39d428c991110aa068cd1782c9015a2bc242ac00108f239da007c7eb0a06103c3e083d901a20f4c067800107f2184c30a88df13ce003c76483df1b9e36347168e351c326a44714836b0a32389468b82e510aa534c1a781a8801f279c1ec80d107a6003c6fc83df1b19003e4f387eb11be140c20787c107a6017c0318061000229bc1ef8e2d1c326a4471483e90a3210843eb8863001e5e1a537c9e707a60f7c6e749e78fd6237c2818e04881f1c3c38d840f0a89270e73283671d251fae3f583d88a070f6428187eb81ba0f4c71580db07ca39ca2bac00107f2187cd2c970b06ce3742281c459019e12c2207c44d2e550f661ec8d7b1aca0f4c6b4800107f21a9438d8707081e068c0ca8d810b36359ca1085052e3607346c1440f87b235ec30a861708661c6c00083f90e0e0f646bd840f1b065c6c2858d6507a635a4387871d0e0e140c6b381991b0250840c3818b2b2d140e06781cb039235dc6b08ae51afa032c07182e51add103e1ec8d7b1aca018c387871b0c2a185c2dc840f0a86113c216440f9ac603f400083f90e1e1c7438a86150e0e52142279a811afe145cb1443d9881e35941ec8d610a0635f40718d6f1bf235b46b180fd07a635a403083df1b2635c4bb88cca8a070f4c6b4840f00c635946b180fd00020fe4bd59a811afe1464b1443d9881e358c00083e91aca0f4c6b4806301ae03546be8d6f11be361c1ec8d810a06187c6b583df1b25140e00084e30802211c3e7835287b30f4c6b480d51ade06641ec440f9aca103c1e98d69019e1fac6be80e307ca35ba207c40f1afa038c6b783d307ca35a2207c3d31ad2103c6b080d51ade06541ecc3d91acd103e1e98d69082a033c387871b0e3a1c1c4178d67081e360c2a49887034600041fc871b0e0e3604bd585751afe141426e8cda881f013c01f870f0e36068c2559a2b08b2270a1e9c0d901a60f4cba38d610a063594bce840e8fd72b946bd8519117a35fa281c0d907a6140cba388df1b0e034c6b08df91ada2b946bd864513ce013cbba87ea93cf00043098615008229bc30f8d6a8fd703641e98d6707a6036428180d31ac25d1c3f581b91aed1fae172949487a7140c07080cf1b5236bc02780971bf23a9472e83d30fd6381c4dd81b91d7d1fae30c861311a63914b7f8dc12a7a0a7c05b43d381c236a430c85030c26234c7228daf1bf239740f8804f007a025c9d480fb00be018406787eb0fe21f2c4f38de52cc636c41b38ebf07a63a224f3cea5007a279cb7e8dc09b630184067836b2cc536a66d4850311be0f847024da988b2595a6c7c06300c221343354d7980020fe4d41864534b12e3e3a1831f0f312b9630a861726e126ee17280c691bf116c20f450391be58844dd41ab81be07a2002c0fb024100060028e57000100460088352824710e49f44101887a4fa2032c12700231f1cbdc4001800a3954702800100223bf412c9a871cbd00460008e05035600040088259024638140029a8f0202140c72e85ff00c9140ed438e0480cb019403082510c261864d438db11ada512cb998225065e0a7c572401182460004032806104a238140029a8f0202184c30c97411b960044b998225065e0a7c2818d8715cb58d4bdc4a5381d2567a281ce05000206ae00886130c32234cd43973c82470004702834f00236a1ca254001800a06ac30986172e8600046bc8edb002204040029a8f1dc6038477e97611b8a00dcb268da88023000400281ab351e57fc08086130c2a3bc40918d7f00224cdcb75853909b2140c6f4965d2e750046702837702462e3c0008d7f000a6a3caff8d8f1db6040400281ab351e3b8c07086130c2e104420684d90a060214bb0973b00d65974668884f0f6637a470580112bb6144424c97ca8247040400281ab351e) (q (ReplayFast.packedGroup 6 0x55744c2872f1272010402187310c7219bc53e82fd148212e4a8789b5062e1764ac242fda7ea01ee4e7807b136909264888895327501ee54382bd1276513c49c86cd31c2261203bc6cd0dcd00f60208043127d00761df83b11645006eab8943f263500663f5892300321ccc021803f2efa24e402089ab136a2674bd3865d135e2a043668ccb1222225437284a31349006603b8019008600fc491977d02861ccc3f5893900ea0074020807900f6006c53a97a70c7619743378a870d261a6c35786c5268610bc366893b007a273c1e782ef05f20bf201ec6cd33de638c4888895007a1b9a00dc9230e661fac00d824915f624e43668733008600fcbbe80412f4e18ec33786c512520bac49584c913ca1944497891309461e9ca2442498082010c538863b0d8a24da00dc9230fd6006c329890d1272092436c8043007e5df402089e513c219bcbd3424992721d0c9ca83bf0f22010c01f977d196a0922329c939264a1e94bea899880371b0403b8019008600fc491977d02861fac49c801d008201ec366801b12e60ec44be97a70cde1974217803d05fb194c373403d807e00f4020804305fa0bfc15382ab1e923cac78e8f4b086e1926024864892e724e436686c10e6601dc03a8041008601e403d98e312fa5e9c337863b0cba4d0c349869b12e61b9437382f905de0f3c25189c492e7010c01f977d0ca7236c98189e4803724e436686c1053e1d0c021803f2efa01dc03a804100f201ec197932b07661ca448196cd320a5f4444a83b9003625ccbd3865292e724e4366865d0dce0be44b9401b8036010c34d829530f2271a4b9c07700ea006c021807900f625ccc3c865292e701dc03a801b00f201ec34982ef049619bc329c65314491fae4ca8939007e010c491977d0e661fac4ce89a50b8a25cc28684b50992267c4d79933199525ce3f5859f2a3e26d23f5c7eb12e6167ca8f8a6092e7010c01f977d0fd624e43a187330a1a13241248973121a1e443668a5892e74ed4021803f0e6614342648a3712725df412484b5007a119457847eb92721d0c39987770fd624344b98733007e010ca238043007e5df451593b511a925ce305803f00861c94a8f859f0b4a143425a871f099223acc51831912e51fae49c8043007e5df43f589390e861e449f086d913d126664e68a872aba4cac4c14923927226644e88999132a2434992892312722834bea932b137e55744b54995927223ec9818995133227463a189d119b61e424e8c9ff0b92274266dc6d913a1265649c89950e861ccc021803f2efa23ec9818cdb0d9a1e44a22824899b724e447d930314524e9c4f449e592721fac49c87430f224fbc36c89e4932b010c01f977d11f64c0c49c899d274e2652665d99b1349313e10599f092fb25f4aae89c692470af44914c458e864cd260ec4e125b12d8e179937b05d92bee15e893295e364b42c142eb88ca16aca2b424984920baa524c6f727c128c625196be927324e401f80430e66511449c8a4914d2010c01f977d1462168c46a889f120a513c4c582bd127a55c454b4ae58c16506a541c2ab23bd2a0635786b90d66596c5384a7b807e010ca224a778d661e2a539d3f90d1e56c2537c17d05061b041d885c1267e67ac9fb4a1b8d7e4fda50ac1d103924332502cfd3039a3e4a4f3c71f0a19277638f850a93b344dcaf990c293ab171cb61457d82fa5be42be48558d66215249cca15289e262c54b893913aa29dc10586c1076628543978a690b5e1e3448194412b4d27564c589390d820ecc397804100861cc431c8a8f0cba19bc54085b30d961e3448188950d821b9424d89f2927f1cc4a974939857a24f246fc15920e921562e19920902f197431c8a048fff1b0449f46518ca224a23f5c7eb13aa17144ee47eb8b92176c51047c18f8228dc2e489d88faf1caca5347c18b7e17544ee465394f6176c4f04651927a1714497444dab960eb43ff42eb9436176c4ec42bf86361cbc2d986bf075e63e41cb42bd86166122124c5d90ba628c20fdc5d90bc2276a003c0471f52205c003912701d64d3a003c1fb225e001c17541fb857e092479c81fb0c4e0af2175c2bf089a092479c81fb127211cc88d863121a60ab488342bf889a092479c804b21c6205c9b182eb21a644bc0038a730c3e0afcca3911a889b092479c8817057e07ec36280471f52205cca3911b089a591c893444d849211cc79c42498492011cbae8fa885d709b422886510cf10afe226844b224e0af6239911a8493441c02590e3008e3ea417190f30492011c7d4829f0556585479c4249808e3ea402590e305c643cc167800300b65ac4b108f38841b112cca341fb808e3ea402590e3102e37c46f7820d01d6449c0fd82e705d20bac88986ad28f244bc00389ad07962a420fdc0471f520834075912701ca3ce407490f300fe012c8718817048e0934b4c81fb0ca2434c163912f0552001c49c40a381460332106c0471f52012c87188171be208341244007800e1b8c8794249818e00ac01480a101464d94124842c841b011c7d4804b21c637c46f794890191001e02590e3008e3ea46f78df1102e194c02590e3008e3ea4171826901d20c5400383e121fd001e15f8f39008e3ea414f800300ae016cb17804b21c6205c0038df11bde194c14f82bd220e434c19b820c8ca70b8cbbd86532b99140e01a80472e69) (ReplayFast.packedGroup 6 0x27c24a3cf43238a11cc8db491fb366251a1efc01113220f7c48f89690e52537c4a3c5cd2b92265a48fc0111322194602780510b621264326d1252032015432643df93221afc00885b112f207ec02a804f00a20f7c24c9125203219364a391bc87bf17344de83c50c9a05d48a386ab07be247c1d886510f150f7e012984504425a44099835507be06b2326d35d123e63544cb864d1291264e1e583c5132526ae1e583c51681251e02a804f00a226ac2448947223d26ae02a804f00a244944a3c1d507ba251a4bcc3230022264430981fb00a216c44bc85cd135617a44eb912b0276265a4d5c7350e9e615a4bcc991002216c40fd85c912f217a426798a4932300444f885c903f62a2c24f89ab135e4f845f789130f4e643c4c885e9099e26a44dac5ad142126be02a80530e821cfc5168a7f0cde5e924d5c05500a2152c4be85e9145a449c28c92dc92fb015402884cf134900460fd89df002217a4267897d140626a602a80510ac626963a78544933b133c02a80512a021c0c2a24999a03206f489249859e6611d488b497d94ca16cc532872714ba253e49189a8802317844bc8011129e2612008c5e100aa013c02889a520363ea407081b5029a3ef44be84d908ea3c640cd8011212525f602780511f52015480a806f00e6250c511856f0a3214724a1c05500a2133cb4141fb809e01442f3897d03f6250c51c89df08ce253c4c2899927aa24349da89a51f5226740da98351405269602a8051037a267e8908489224d267651c8055009e01447d481b50b0612f4a368a229333013c0288995838606fc7d4494f80aa014c02783e507ba4af417683cd129d250e0fd805500a6013c4a1804f00a2276c4f885a5203e44ac0de81d523a20f74964494392f226444c283e507ba0bb495e83cb079a250a4c8c04f00a217f44c5d01b037a449a4c2c055009e471c7e98489237d260e2fc91c692fb179c5368a4d13ee16f42d1897980aa013cd0b497391965aac9c4496babc62034ccd4963821e5af4a69435b8e6a0d6a4aec52f2a7514ee0b18141028a14ecb3b491b8556246a4abc0192679254e00c97c88f47012c3d1823892a30fa421b8400929b00d406e87ae9297131c3a79442928f4aec8028489258125168468f8703ae40aa4a0c7570ec618a249fc7330a1124f601b80351e3524ee367889510ea126cc6e493988c21b3c24848bb85ae0b5490f481d9fda3f84169900490070c2cada82ed26ee4e32226c6b704fe0bec15843fd99fa082c39686bd065e0a7c50b831b05060eb449c95cb089a207445b88b111760554130933110060e6c15a80ff0f6610d41fe841323da08ac950493999fa1af414f8d070722285cd278937875a0a0c18d820b0e5a1af4481890111f65104400881b26624c6c15882b534620d1c1cd844304c2055466843578e6a0d5a499d36b2ead13b625198de89cf13b437884e6902f20f4a00889f120e160433f878a80eb0f5ca944019a89e006201ec729075e640200cc075007a00644ae8a97151e27cc36887290d6629a424f94a11206225440b86e892571ca4c784817807a00644ae82f905f6612449e46af8d6662e2329c3bb2b7d01e60e181d5217901d601e898a80bf0234a1940438e5a56b2020d3092706623201fc05f201a403c243900a807b006403a807900820be418a803f150e194c36d803d14c229d449986b111b6205a020c03f150e194c02082fb309224ea020c03f150e194c36d8a611266236c4958a750e620104021965b0c721abcc0149338ca64c0ccda492b8d62298440bc4a30dd1194e01f801912ad0af61d7892a807f24dc1e68817262a194c01f82bd0b6627fa15ec9330e52194c15e98d7134924de01f82bd0032252cc5788fb260624dccce85e1128d24de00c83cb1281205e01f8019126e252cc5788fb2606205a49bc03f057a24dc4df945913221c9cce04937857a1acc1e195bf289e24ce01f82bd12c625ac39398f292570f0c495481780320af44a299ef1281194e15e86cd007e194c35980410086244448688950f4a578c25194a133621b9439188168ca700fc00c99b5129616ccc578903120a21d43d380192a4a251a01fc653057a1b34499999b003200fc021977d129a4f244ce493389461acc00c80410086244448688950f4a1b9437499b10cba0be4bd3984912a20bec4994653857a1b3401f80430e665df451082eb14f628da15ec93713061ca400c89530db60af45048a59294223ec981893914521d043294939807e010cbbe49378e6a00644a986db057a282401f80432efa28a41758a7b147924be3a085c52d9924ae1429a0492130ec448446538b8a1e4215ec9af003232744a9407b86322b9200cc2bd0ca601ec00c8929a9ba232a15ec2bd133e01ec00c82bd0b66194c39389390e8628f43f5d3e10f832034c784653857a1f0449c42bd80f6006439389390ca61facc7888fb2606513c15e93f5266224a436685cd12461e5c1e28990925325e449798cb1389248e36683cb2a411fae03d85b30031194e9fa82bd289e006403d8727127229644c18937139a16bc1d6831b0d820a0c1e298fc8ca323ec217d33126061734cdb42fda09a42642ff909c80f701ec9fa8a41003212e403d82bd127655744c282fd14ea082c39783cf127200fc0208043074e543c0ba89b5062e55cc1e5905309c647d217ec01900f6)))) (q (q (ReplayFast.packedGroup 6 0xcd417584ef09ea131c27b871f096a16d426c8d4714d6299c5368d29188635b423285e514fe35ac98b950f291e174c09d81750332067c0c483b9170e226c81991290fba433479c911b0a8e5074443815b0882023405d979b03de148c0f4823107d21f7c1ba83210f3519ee17585b5098e12d46878d151a423d2c5e987290f861704a56433585d6131c2da83351a1e34546909497066a131c17585b5268d00f61dd803c866b1d241758c570dda0bac26385b5066a34a4a159498866b0bac2da8749187216eca4b42eb898e16d433d8f4b19660cd417587411e662f32175c3350cf632cc7a584ef09ea131c388871f0e1216d42cf82eb179a23bc5eb87250f822f62477c6bf17b2666c2518911121a22543d2993b0f1619743b9863507ae1a6c36293170f2b2ad41d88baa85d7131c33d8f4b19660cd44778bd10cf632cc2df8f4b066a1c7c17588ef27321b6c3ca83b9167652f45d8940717410cd633d8cb30b6a517c26384b5066a1d0c3a08f3318490cd6394859f12920cd42e287c12942240447d93030f221a0c476831918691f063e0999a866b1ca44a494a111f6342c98193e116ca32c2198cd0906620cd48404d09a0b20ccc8f94cb39e9619ec2da84c7096a167c6598d0917aa0bac3668be29a131ca4989949f31ce23ea659cd09277232ca7a5c4f71e871c7c6674f338b7e525a33dc5b5098e3ccc33d85c50b7e343233dc5b50e1212d438884c709de3ccc7a194ad113e244c33d8f49279e666c6164f498796314a7a1cd0d1a621d0435a84a327c224444878895283a64ec32e877306ee0e1c5ed8c3702760f2caeb4f338b3e344c693846528ae1b346a14f2bb23a142278ec73b07ae0e8a5c6c6d30d9a2e32787c2a92ead0436be2859b021a04d277ec357064a091a77ac0fd2ec53bc6068975488df1ad444a846f114519361d7864c9db706346f74ed78c261cc43904ed38b7e22b43ca8797113e5762768c6c501853b3e01b815301be1e82056c263015930460b584ff2f990bce14a83cf05e522b62df89130f2a16fc48987970db21d0c2df8913333a304233dc59f0b7e244c48288ad27aa1e543cb86ed0cf61e1460948ad8b7e244c4564ecd8da667e2765c60b067e0cccc1386249d7f099cc334ebbaf4202da750c2fb30453a763bc99749d1b1d547374e59806a00ec72c4e878e52680a740c5ab2bb938fe35c8e3e9c8324043c64a818d7239045404e4d806a00ec2d384650d6a53ac7264c4d8e56313273cc035007639d623086b5093611fa28fc5df0276147c72d4e7181de0c52737c10b3025397e43f99ca9cb7177c99d4e59894611f272bd6a72635395619180752981393625c98609c8350fc7204e43b36a65ac4884e41807200ec71fc7250c4938c62da8d869c5309541b383392cd9006600c97749c2b0064b194dfb803269326fbc019345537ce00c9880830700640c14def8032558a6efc0192b49376e00c96e09bab0064b6a4537803214da6e8c0193105373600c985a9b8b0064c084dbd803260726d8c0192ff136be00c97ea9b570064a084da98032597a6cfc0192c7905c600c81709b1300647aa4d87803253e26bfc0192de9029e00c80a69af70064b634d7180325a1a6b6c0192a3135ae00c95169acf00649d843a980320ea26b2c0192b25358e00c95de9ac30064ab64d4b8032520268bc0192961336e00c94829997006497e4cb5803251fa64ec01927f5316e00c9412983f006497c45478032151a601c019275123c600c88f097df00649ab4b2380324d32019c0190065022600c808895f711cc79b4af1870220cc4a64ae585564e6a54bc2ab054e3c3a547c2ab054e3d32543c71b32320002540c725270923ae305872d063223aa53fc71b0e221c5c38496e894fb006422c940294f71caca93467d8eea19f2091c04d024529d63bc950694e30f1cad1493381b224ca1ecc0d507b10076360801c807b0c6c01e4a698646557a530c3af33fd1e663a0879894b31c7cc044a418072675a51ec5bf3081273639289cc9273126c49c4a3788b6316a515c729346128a6350978c944b1b64cef4a218e56669a506c6bb3305282635d985893ff174caa149f38d76609248fc5c5123d27a607f976293cb0c8c1ab49bb81d226ea4f1c6cd1805278639a8c1e93a31cd4a9149cf8e6a5a221aec73506b926a626389a8800f012400347018e561c024e6c7752aa1271e393968a938b1de4ac749bf8e6a5ffa4dec77530e126be3bb90c4916f1cb445b499d879a39e246cc72911b125e63bc986c929316fcb65491f8b5e544a3fec6b530bd194600c845d04ee504a091c0e1024519363d29325063659fc340839488ef66fca4f43df836e3e9a11fc17d2b864fe20fdc4c70ac624fa008c01115360044536865113ed07ce0e181d5218d0046008891f0b921b641ef877703f601540298025009e01cc24c8461081a19344a4946f203640447ef8d9f201a21cc43a85e908ee0fa421b930b122214440f9957f336a4fbc21087fd047d252624c864d00da01540298045003e014405e894921ba447488b803b08f210dc79a80b7053e25e486381e5038644344c883db21d9264612a94c907b125e602883dd27e6264c8864949893219342d685b10b921b640de81d527aa244448988750f4e5adc303854b0a3228444ce8a2c8c9b013c028864c923f0f7c00889e3123e) (q (ReplayFast.packedGroup 6 0x1dfc16494211c9e17347804ec59bba1c349b2877d0efe06541ee84ed331a508470883931d8937769b28ddd1d5f3ad42f78eae9bbb066475a8ddd039a38029b3c4d92f9d150e38b870d02c205bc2a153659de61734779935d8efa4d6e2e099c68c6713ec2db45018c6614042095359857660fa7e0c04b008e3f02905d20b26b2098c12a9214a6b3482c8ff82592471482e12b826504c2482a8bfc25904ca45fa9abd18304ae466a9a7cf31221611cc886534d82b268ea006c047091210e40064f6384d2091a422d86307261f3442283b49e4b3c9419c8f62a69748dc94186e3251d4d1e25b851f8e82147a9a1c32b14b14d068d59003037a443a99ed0ad226e06f47d95335a66a073c0dc81cb1f254cd64ec81b7036a3e7250aca05142a06d40dd8fa8940b4cd450a8a04a66b3eb485281d7227d3f5e0eb9180952f2a5c7f28f11055a3f5a993d4e5015d1ece0aa87b2a63b0fdc6d453158d8209fc3ba84670dba4c54451889d120650243789588a62b1bec37796c4a627101c31c530787620a0c36099fb07292e3e2e0823f8b46119411f495382fa2e3a0b6c16d01ea254a97ec28b25f3184c36286ac92130a0c48452cfa6624c0c18f83bf2d5d4b3614183b12d65230646093c8a57754c4aba94c12efe115c1c28c9ca5431de425184650dd223749da9943261547d62299658a3db1c2c38f8504a3bf055c0ad815d207d46fe31796492c7d004e3fa885b002546f60b7856ea36f1b7cc104a15836e28528dac08331d544a67d79131037a429a88ec54d333617149965117896e1d24abd500d80524032862c1fd04954276565813b15fd420609b945d036a06f47dd5075a36a11e47a04b7786360c7c5d245d196ee17445be5053912a5a72614c7430e7e1d046144fdf86363f7a684c4a31a1140f60748088a02b405479180db20d5405606e80e31e3d08ae317822aa0230fe4b51800128a5332666485e725790a760ff829d201b009c196500b914a180a7f0c65d2d393f7e18c8c009fb34c9ccce4f69882a540a7aac05304da0222020c04117793d3e996999c83f307e41144e57a6120ffc72b4bd1850663b2547ca8f17a13d36141839c9e973d2c2df85c517993d2e5ea85d1179d3cce5f38bdd0b762f4a78ed6df15072a0c15382ad1eb92a0e5418f4e9e27030443b4e879706126c5af4e2784ca05646f9d3e7070135ae3a499809a13126c5734b3b878a2cea659d29f210213849564cb187962afa623c2ad0c3e23ba61ac081010e0c525ebc74f331913b627695cf191d2f468f782a91ed12a5e54b8fd905523c4a5d0cc0d077e331a1fecbcb15fa0ff463a4b3b9676310a5b2c5cd28492cee1de8c92963f128c6514b1d87960f345954b1b9636324c62183bb170d2c6e58d8b530792300258dc3c3077e2d22588c3c707820f346044b0996b60f2c5a0436f8e860dba580c5cb0b8e32e257bc5cd2e092a86a158aa095d300bc018832c95b742dc0de8fbc959b021c041856e9543389ca128d288cdb187c221866c9527302418c8bb293ff0f345504935879a2cb22bfc4650b4615fa477cb1113fe2bdc4778b0915262b6c49a8e3091fb244c3d3931c91f3128c47c48ef8b4623bc1dc8b1f11fa2c724ffcb1d163e538447d930313fd2ae639483af2d252a4e47783b9163e2c4458d86cd13aa24343d28acd0e862c74af1876515ee2ae40998733070e333c1aa8713064a679c3b9854b0ac62c0428f86f1294127febc88acc93ab1734cce49cd878a0e624b0c3c50b9a05f49d5494988d211ac01948ef963a2c7c566893512922bdc58888ef161216d46c38adb077e2c6c2d884a309524b024a4c727163e2b345888b1b0b5e248a47fc325044923f62df95d291df2c7c9dc8ae891430334065802900fe091a3efc261285d1f762348df28f87181447e878a8e8b1c8428286eb87f2000233dd081067a47ca27bca93094629b227ac6b509461baa201c4030ad6142a19ac4b908ca0ffcaf48baf066a22e42f9886f08f50cd61ff94a52bd10c8682f83dd20790bae3a7998b0ad21dca118c085188d029619082310cf60bac26385b5014a34a46498f4b17ce1ca41d7942b297d029619082310cf60bac2da80a50e520cd4d1e8c88866b16d4175867b0642029439486bf066a12d42cf831b075e23fc3c688fb27ae23541de8c38814b0c8427b871f199e1afc118867b066a0bac27a84f70e361c4438b84b50e1216d42cf8bdd174a2ecc5fb85bb11aa0c7c251889d27ae1f744e6929b112a22949ac8bed0156181436281e30c6a06a432e80a50d921b92190c2eb09ee1c7c1908ccf17f10c8617583350cf6351c2da8d3511aa08c465288a12802131c27b859f06410d0635a84a332a10c8662b8d471a6a16ec25a85e514fe1d141de817d027654fc1a09032846319ec17584c709ee1c7c2da823106422a6c69a8c571ada16ec2f28a7f262e04ec81991071e3a0f5c3e18bf88fbb1afcb4f88d4864308c433d82eb0e3e16d41908a4d11aa2274a87887512c2552c4fb43219ada08c433d833505d616d427a84c709ee1c7c2f28a7f1ad64c5c0cc83b9064230e409d85c72066441c97f83d717ba1f0e19c90fe8643235444f89051136221ca0e85bb000e0c843e1813b13aa27fc9f59033220e446c1b8815303ce095cbbc83392eb11f0e97f8e8717490c8646a889f120a1bccd0142318cf6) (ReplayFast.packedGroup 6 0x17e0058263065e13646f3805e85d70aac057405fa9361c7c318800b0dc60be4099832105d6017c0678815202924f60f684b331de383202fd49b0e3e0bac099805f035207b442283dd127a382440ac8bd1029382681b81cb210d24f60f68133205a3a0c40ac4b308a65592175c1330e6a0694731904680bf098c099832f0332067c82390411e3624f417582ab204a01240a7837d209213e445e904501d6110c02f8f8286fb11249b9432185f2002c371863129361c7c09987352a6e143474c8e09036607b4745813300161b8c131949b0e3e54dc31887350a1a3a6470481b303da211411b8e83029e0cbc1ee832106fa20c440a8eaf1e46418484382d306020aac83e4eaf826606cc0f6873529361c7c79584b09d3304cca4d871f0e6a14340d681b1108a5c44816903703960f748434e8b917a4052190c36506ce0c82741c8bd205938260cb9711208d370e31681428c6305640f1800b04c61b8c0998735065e1364a4d871f0c62370c70481a91cc606d481b4e09939e1cec09995b31c1216d40cf82630326022c04f81bd1f0a3c241558c952d613826371949b0e3e078c25281e3026606cc0de96211f1136ee0df8f868c63526c38f815903c6002c13186e302661cd419784d90c6206a473187cd1b8640b23e6c735139e526c389882a8c6305640058263065e13646e1813300161b8c17584a920590baea4d871d0e321cd417593d0894b04cc39a81b32e221432005c00b0e7604cc19784d9139e12948cd907b01be054c09387c70fc207a43189101038206d40de928f22aa3fdcbce809f250a064c2fe8589251918c69c38141251208c42ff9284894b273ca4d800b0e7604cc19784d904c218c46dd84a51c121f341b39183036a4512704ce09209d12961308133065e136474585b5033e12943e6835306ce1f2c8c1921b1ea61efc06f82ab015e022c0c944a5829e01241309065209e420c7418f2706ce037c155803526aa5e244188435094a205484d83d9096603ac7c74e8b829e098438f81330e6a0cbc26c81b30a1a18d4b888e8b006e1f341a983670f96460c914812324593a2e827909b214217f4741c26120ca413c1b399bc9cc7595cb888e0d88b2142a6ddc13304c2526c38989cf0e6a0cbc26c8de7206a20ae3b9856d0ac6050a31ac0551b7518c6005826129361c4c0998355065e13649bb93452d321954318814f0c6a1f541a9463580a604cc8278635105638260da903a8c6b0b3c31a82e9037e423a318d49b02660d5413089cf065e13643188de782aa370e3ea81269b7704cc0d9882b0359314629c814690571c7c0998735033e026428683ed1b5118c6b4c82cf26ee1c4c9a2865500a61c7c38e8719026640d4b18956507da08346d4863129125e8431a400b846e002a31ac26121063c9c7c782ab1d0508de029813303da07aca4d8355268a1c4c38f937704ce1954044818308965592005c63505f2482c09984d9105641ec90a926f00160f7493b400b86a61f143fa836b05a608dc0e5800b22aa065c7b282ab01b64c9a415c63505f2482c19784d910561f341b2836707ba488a415c1330c6a0be4905832f20ca420c41583dd211d20ae0a7836726aa20ac3fa82d318a2002c0e5903b032e64d47934635826618d481a884582c21f464e78140824b1ef43e481248f9b0554b3581268c6b13640f589cf02824394880910907ba59a41b191148c671b142a1c7310c6904f62a1813d0c6617dc7068dc3033a06ec7044633827a150c3be8ef31b9217fc2fe8efb0c663c0209ec543027a1f3477985ff0ede3bea3e6c5f50bee1dbc772413d8a8604f474885f71d1504f609e8dbb027a150c77985ff0bfa3bec780811b0e324d843e6953b1be11f3675a833902a61aa434b8ef5037e06f40da87cd1d8e369c709883314a6067c73d82c91b0a0aacc959354827b150c0a988450efe14446f38ef30bfe3bec2998df101fa3ad4bb187c50fa206fc0de813d1d8e369c1b383d105d2398a708c1b51c25379e2fa85f71dca14cc0e08de699a33d2c79945438a8633447194e0d8bee17c47764845908a33462e6935c908b21142a1877d1c663bcc76f85fd009a10e47808e0d07c23a440ac876b1e0e09946684e0d9de639ec706876f1d21383676f8439009a1df4130815919a316dc07084d909f613e46e48ed519a211cc709819f1b0938061678ddd87a20f9a422c5430e2e1c3429f94271c663bcc2ff8efa8a87150c9b283e507ba0f8c6ee8efb1d6a17e47808199034a068c42245438a864d946ee83e50ede3a443b58f071cf61b8c1ee8ec7135a57dc1b28df09bdb0f145ab4ddd8a8636ee3be8b648a87150c9b283dd1d6a3abc74c819903a638022a1cdbb1bba043c2a181409b77150c38b870d341e4d943be8ec507ca37b41ee83e326d617bc2f98dbb1c1a3844742c5630b6d36ee742938303a636ea742c1d31d094e0e19c89e902aa1f34419838104a207b4044536b9cf63a447098dc9067209844f481550fa921166c28e7b1d22384c6e48ec705560ce40aa88449d8b55e46ee4ded8e1a1c146f683e30ace1dca6f6c7170e1a1174228853e9bbb0f946f68ddd034a068c38c86a90d2e1dfc16483dd07c64d8472785cd1d8e37c46c28e7b1d223724004c365001137b67628ddd07c60f940fd871926c21df49b58197284237b478081cd1c214dae3be86a90d2e))) (q (ReplayFast.packedGroup 6 0xd540b987730e3e086c97d9564870b04b48a481d5214d002e02f800b002e0ae218ac3e310890ae609980a5070e55940f581ed29360d54c3999692c7258fa096c1cf039243aa005c4a90266005c15c812d0e6a142c263871f29360e140a1800b062a36ec19784d907ae22d432484a500ca1dc42ff8fea85730c5400b805f0b6a04cc15c80f9070e1ceca4d89cf06aa61ccb1f8273004a00ac78046498ee23fa22b2c5f70bfe498215cc315002e0e1c15c987329350c561f0831486fb115c1069586862b0f94099805f002e3d6ca4d83550e3e55941be81a9139e1cec2da83152afa064c01596a330e513e601b9744862b005c0998f5b29360d5438f83152ac90df615d8315a37e61ca17bc26506f9049e8ef88de8203668c0d44017870e1dac19781330016017c00b85b509b2158c55085e524ca48dc7c3906e802f5d2c1f08016813700a40168192802f526c192871302660d544e7873b1eb6017c2da873507ca0f6c04d81a9334604cc197873500be3d6c1aa949b0e260c941ed809b139e13e400b876b10560c3c12383e507b604041f28f0d07b6136401b84a1024e1f1c17b8065062a128c80081bf1f450bde8dd8fc105ee1eb200bc3e50e6a04cc02f8f5b06aa526c389832507b6026c0d489cf0e7616d42b6856b002d12860aa8153029642fa080c4a502010c560de81c3269d0bde8bf9356802f005c0c9409b89f20aec46993592c2a03bc18a802b01361dacaca869305ee4d149e0844f030615942154383887e10021aec04f207904068238f1b08e64112068d335267a070c0df8f9080bf04cc1ae805f2aea0404a9b80d10e3e12840d9410182021164a598382844b0ef45a741018266017c11281010707017c1ae9575026608940d980b5070e04cc39a949b0e3e1434795840d004a15b4044422584360e0c1aa40d1816604cca9b850709961334704840d00e6049202fc22500be039c099898880bf089402f82251e760f9406895370e3e12861f1949a81a304cc0d8978301a204060f681eb02661cd41f1949b0e3e3cac008808881a30d7400581330e6a0cbc26c825107063d9478883550e3e087c2868f5f01a200d479787cb041a128491981550201128623a84a10c9243c2068c0d101ba3fa27afd06b08ea41b27adc26f04ea0d52797c353024e05548734f1f8e6a0e243b94f119e3e3c447af8f5b1e5e035c7f94f3b844a03b40f58f3b07c604cc39a949b0e3e3cac00b80b69e7704cc39a80871eca0e0c38f83550a1a087cbd94f179e2e03640708f5a9e2f3cec06e91889e1b3c5c7868ff69f1f3e3c7e64f0d81ba035c7864ff79e8203447e64f1781b203840698f16844b3fdc1124013887a004a7fbc07f0266332a112c133044a06ca080d25d0202494a7f9c4470c913e860eb91c69f1f07cc8d44f89837a07047f74f8784ca379a7c2cfa30382406a7c1c159029a40a2793c04f01ca0222112c133035a02641c382249b775814b018fe8916b3f0c85e81d511690896099873506aa526c38f83250a1a08942038f27199512962528dbb1f013d961c1949a9ec33f0c85e81d7231d1dc603c81bd21d50d76099873503f63d841ae81b303623d943b8845d0ada1cecabe83552936273c139871f0a1a07b400b81932d2e67227b2c1331e8654da1aec1330e6a02d41ae877108ba15b4abe8355293609cc38f80890a1a0094b51435d826654dc283871f099658fc1ae4f6182661cd41c38ccf06aa1c7c192850d0c5e679a7a9c45707da0834337842c9e97236c3724327864a0c9c6d48f399b8a0fda799d37f0e4a5822793c06d1b513c8e8239037036e3e226eec2611bcd002e005876d1bb93b960d494c301f11f360a987cc9bbb002c3b5800b02660d54a4d871f1dca16d413989cf0e763774ab2963f004a00ac78081ed316d3c0622b8f0101113c26ad083009e0307acc5b4ddd80161db46ee4e8789463a1a779c0d51f990ae63b5813306aa526c38f8ee5034a09cc38e87190e760ae26eec00b0ed6002c099835529361c7c77281a50e3209cc38e873b05f20ae6ab2862f08ae46fcbd4867905720b0435686df1bb93b963b595368dd71cd4ab286eb0e413b5621c92e29d8b015422580889d5f06f48584e99a18a4d141ae4e8b8266533c0d4400b870e002a704c0531c113a0e15488ee9cc7011c7d043f587ea1432706c1c5037a44ba704cda9006607dc1ae493d838a06f48194815837a3ce23e6c1570296432231ac14d02b640ba252c1bd038640aa175c1bf1f5508de0de81c322290496bfa80b30a8d017e07a88bd026603d4c778506801704cc39a832f09b2002c371805f046e0bac0cc81a529361c7c49e907322a23d8493480ff024a246a175c23700be002c37184a909b204cc839832f2326054c09387cb0f7e52342da873b139e49a4252819f03263d8404582ea894b464c8a887cd064306d487c423780161b8c02f8321094a18d40b781330e6a526c1aa871f1e5608dc06780d501b63fcc7b0804f122e5e4c10d80b6846f18d4099800b0dc6017c190907304c613641ee8845046e49c487c920f06a619241b582d30f8a198c3fa96008c6b04cc00586e300be0c84839803704c60cbc26c9193291a054c09387cb020249ec31a949a820301340804321864203d445e84a5894a54da318c153024e4db40d544a58e3e526a032c15300c90c86a4d871f0949) (q (ReplayFast.packedGroup 6 0x33146a3899d170939ae7358f011ebe40fc83a86e31cf93cce8b781b9258529ee2d58a7a88db59c423644f189e241b2093c153024d28560ba8a1492a70efc4a94b778d723cca580c5cd16012a4e5bb8a9292c316944b04ea18d6e3a828eac6b332a50f6612a83d884a7094cb1247378e6e4c4a31ac1530c6943a633b90e88033013c00c51bf8d6a61da29bc02d0a6d264602589908fdf00e43f74fe7806e644a539c5c114e502b607180ac9bb71d446ed4dcd8e6a37326c4c77f1b113ebe24d8cc69f2f3f9c7cb81cb1f5d46ee13e865f192d01e6c5080791f2e06fc7e14fd9878a3f628d9c3cd1355466e0e081c51f4d460ecdd91d0a2ff06ec0e28fbaa2ef351c2d98cf6a2eb5f0c2e6935a85d73e8411b82eaa2ab45549274fd99fb20e5a8aad847230d44a68948b6d16e216945b551459f32102a8a0d2ef24c61b8c97a47038e06626a89dc6772d4944e63a78709260a152246fc0eb117922d646f88b4a25f3cf41549176a2434484897864521c544c61b2836321c144a689485a10b5e2dfa894cb7d0b522e12884cb1905f62e1a880cf7321ff4bbc7bf847325b101de9cb939f00ed43e60ac814d21fd3cfe961987b249d251e79f89469ee743e47b984711ef543e623a847925a543d6349869b05dd41d68ea918f0dc6471a79fcf3f20e940fe89891410dc644ea10ec21d207d43ce87991270dc644ba876c0df01a63fba851d06f21461b8c84c507fa48e4acc37192a8a0ef06f489541ffae320cb40ff82c4a0af41fc83b833720ad43ae0a9907692932524be250e9843a3b42865c03728b5431e64085ab192142f63668c29214359f4374509b8d621adc4775087a10e43a40dd81c12169421e89e90cb039a4742833c0eb29a540f681e92daa0a3085c31d4e0d9c1a613a7c4d09b2dd93d7e7af90a09ec33d847c4983321e540f624790189e033c04c1e4f3f88ea11c479f4d8b9b1640f2415c001285e20ac21b8ed89f9b16c42d18b7e9f6f2e142d58b7c8cfb1c9c33e4d8ba10e419c19b90508cc319846c54ef381f2255a6ddcdbb1de53e8e1c383569d5f3f347d181b71d5d3e8e7db81b51f4542c612b921aa15f42bc8588fb703aa458a857d0bd215e3e8a85ec1cf03924432840c5a316193e0e89c8f83036e06d47cf5073a25241cc0db81b51f2d41ce7e181c921793f368638fcd039244ea2bec4bd0af90f7e839908107be5172857c1cb200122ee3398088903b22ec40e90af249943a68b981b52255439e0df81c31f3538a607e8e289f57432c0ea8fd09c1b38347d550db813202da83ecdf70b2641f2867c5890b6d42ee9239185038243a247fd36111fe0d52857c2d9240d046638e871b0231429e6d49360a143433c8ea81cd2281426e83d92f8a11f58840685087a07a0cfc19c91d8a10701cc037856e9c4b5054712507d8316164498e87209cc70124731507b88aa606a745c03b006a3a2a839d081216939ae7af8e6b1e0141b622a95109e775fdc7f44f019e7607040da914c916b22d478091d904be48e27c3cf8723891ece8d98e1f0f6636b2835c27706b941a6137835c917722ec40e506582b24dca165c6950d4e0b2a830c4c92fee64a282ac6950d4e0b22827c6992a893cae34998c289433cac2505045889e10c2820ce2b08e635a281fc7372cc940f68ed9231067a41a281bc6e32561304e620849f182526264c497191dad0fae87a926706d64832160c2c107d5406e81b901b20fa0cf48f7503b993a0f9a81bd01b06720cdc82a5035838e0714800502f8d665afc816c72933d9406e8f19073067e49a27a0c31107cd3c8601b803b006a3c8278bcf171e8140560df81bd2001398e0268e629fef06d48b044a1894240940a7903e9fe7128cc544f5984a2093490548b59e0222d2745ce8b1eb13fae025804921753c5e06f8f169e833c5c07180db1e813fa601598429f57408c0e08faa9fab06fc8954fc189f606a27afcf5f036a06ec8974f5fa17207048ba4e7d839a431a735c6e31ebd38e600082c31ade39ac73e8c471c713e867ea8fa1219d3ed60cd80d09f4307548d84a878e0e2a1a7c2cf8524e244341b3921c9f0b3e1487c836321b93e161b2836b241d27661b2836b2421034606889d893cf1c2c4f34f119e223e140de81c5224d133626684c93175046608c8c029f33185ca294f95839644d27afcf5f036a06ec8934f87a31a1b8c8e942b980920ae27c1cfb5037a42ba7bac1c51f2107ce7d181f322193dc60708447285d3d7e8b781c1216120ae01d80e110550c5602483149b77037c6dd49d993b24cd47d681d521493bce7798dba9e77429c0dd90f29e5f06d40df81c122d1263e06f898e9e57054c7c14f1b9f461b8c7d54f11a18e3e847e64ef381c63bca780c26304b6098446f91e89d173dd43718f70916b237c45a498983f208a430c872091bf0944b77920a916b097413291e0905710fca174771854e23ba39dc25d067a379a375c2610c930ce46f34315809a012c86d42b98096011c7ca410180a609a4044405f808e50c200bcff1037e3e62005c0170016017c2da83152c423a2c08041258a2253ca00bc00b002e017c2da83870572526c08087190e260492080c1330e76273c0804403a312452c0da90ec824b013c09980e5012e5854324838b0712022420184cb099a3824092440382661cd437584031b51192609987352936) (ReplayFast.packedGroup 6 0x1e0cae08911288210347b983f90c4a0d443628409193a0b22206c203066e0b0c1f09838874347d4161904f1e564e449aa422b8822361c2f483a1045606cc9e8942108da4f64a87975c874348f4208422b8822361c2f489ff09ae08acb3d83a11a26351c20683cf2aa631041e593d2881b27fcb3d83a119ea351c68987411a4e05d489498e92b890e861d98bd50b522f02115c9ff0822135c0d985e927b2543cbae81890a0e4ce49ec81851b0e436cd37934f307e3edc040807f00fa0f340a18f110e721da41d0893f0996151c2069503049a080411583d72d011da6664899d07662b9a39ccf61041a4cdc91686e30cde383226bc1b30822361c9e894210a0e594c9ec893f0e66132c03a8773114619dcb5144cd998a03043b4441193fe2bdc2f484cd234a10448af87ab0359133620881ad0bd21e642f48411035e13344ff933d1a920e1c26b967b26b20ec46a38d271a26254c62044d78b32165c942846b0e725a0405b9363145268b2266c411035a17a426684d722be46943d5d7b7036a441a266c5e9082213340d68d4928421e6226bc411035a17a426b8799af6e421a26bc9ff0bd2104426690c7269e0ebc90a8798899b06bc0d685990b2e5ec426b84cd070e3732266d3792625104626684110bd21eac39a8133257d1eaea108387139e1eacc5d44cd88222a842f489ff099a508495792f3264e33043d598bb213e043c270912b25b21464be792e4899b104455081750bd227fc26692af245a69bc8638fd9269d13360ba87990f56133449f47ab8212668c9694799b4de431c9a7831b078a0ebc3cc441193fe2bdc3d585e9070e5a14bfb818b1b6236a4853835703360864bfb8411095244023d5c9ff139a17a40ba933d09522bdc95484ed315262c49ad831b0d7e1ca43d549cd8bd227341c381871b9a36ba4e6c9ff15ee2732660cd1318f20ebc5e749cd93fe17a4660817513fe17a4bfb8db1139a1cc410b905130fe3b424e6d7f708222734993920f266a45da907c4a925b24bbc9079894a66b4c9c99a9357096e344a4e6d29f139a4abc26e92aca66b4c9c9ab93351a2634e46a18c910e5e1d0430586cd29b13306a5786990d5612a457b92b124de53cc0cd82c9309a0c2ca5b969916760f4495e8a29244230345af82351981483ec5483af31612bde57b8d150bba331a7d5d20f1f56625a9aec72912452b6658c8acb077e2b629adcd09162941463629050a6b3320464885a918d52cee59d98d919254d5e2d993268ed3344c6a38d4318821b3409d933b0ed207829aad71731de00c403f82268f33349c3cc8d12a69f2f942d58bd4a67b4d3c99e83b328714d3e5f28bad07622ada99ecb17075a32424e6ccf518d6273467b52b5882610440439784a113422495a53358b662f92993ccf518d60ebc5e0531d82a2057485f50fb82b2053487d5313ac422812983d13f03964332982d2610bf6463a78fcccf32d21c4c78f50d3854e3f6e7ed90d3037a45ea971d26324be17d48c652d3af6e3eba840c5b12101377619c84e11bb9228e0cd88a3127e141c22b9680a57f1334284528983fe1c828d6d1ad25114ace3af87530e414ac6264893e84930924cce52ab98521e42947cf5f246128a63a68a28a51b2b441de8ae093ff12a44ff5289aad226b28d6c3cb13591e8e3d183c515bf2b7c1d98bb0a3531ca43938bca8bfb17f48d685f90bf646a2451c19b016a05cc04440938126024445150bda13642f28e9c2fb16e508961128b08a25b16c42d68d0685ef057417b50c9829e43225e1c7270e4a1ca45e15021a3a640840de912c842308441ab528586ae5a5438f87dd0b3517f68d692bf0bfa46aa93dc3c50796301a07cc0b501f127fe2f485ee926b49ec1e28935076627fa8d6d2c5258217fc8d6527b878a0f345ac49838d360bc22f7c5ef1305468e25185ad223946868d091a2a4ef68b4b464fd986363f6280bc1bd202d49c67af8d44a4df1ccca805265a64a1e94983438987160e228e5d87306ad468e95591a30bfe4a9a4c1c98324ca17d42fb92e89307472c8e885f3238917be2f78982a34346842fd85fd254919b612f866ca4cf0a340195265a5de17fc979525d8992470e2f48596930749744c191cc8bdf17b42f885ef238549762fd85fd25d5494e9db96cea49b153428e51a1a34217e48cf523fad263452886c5fd200206f488652399fa607548664f018e6a133c78052338b6216b468152318932335a6bec00108f211c46be522d9a8616ac69252298002488e6c084731dd1487698d9979068d486e895986f22e542d60e781d5216948560be8d268f570a0c3d5521197ea16945ec520fa41e06fc0de9004a41f44440e18fa6a41b449c0df92c29ebb037c06c8f5ca3df098c130928e9dc3000422184371dc1294650183ff14a147a62c48942a3c7500491f51e1a03e06dc8b951db89323aba8c3c6bf0b6212643e1512fa25e461a8ecc72917813b663bb873f29ae4fba1c4c389011128f651e86029cbb1cfc53a8900926f240c49b961c8f470f1465041f1a896000401d8e071db239746be8e45351a023c1f481f10f45466ed358e3497432e8462e503f8d664f8a7d7d83b233644ac0de901e9f2f1acc9ef8a769eeb07447e44f5f89463eba1c2c3851f2d3c06193997295b70fa421b8420942b216c2104a05942a281456d81c11ee939f617d8ae0933b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3684ba689351d81368652a8e3a9b1b36346d085ff1b4544c61e98e2b01c63872513c0010c2627ec1ff8a26a21f013c3304ea982121c5409a819d0e89375e000803b285e41026b7c001007650bc6eb8d6f08e639ca752ce2302b63aa26bac0011d4a11cc6ba50b1a876371a6dcc0011d5236e4b9c8dfe9c77443c000803b27d250bc4488e2d12a250d270cce1904ae387a71bce3734c2096c71d4b61a1622d847164d9d809a011c6ce4ee3800210fc2208ee2a21f5d84bb44d8188e636024a8c00107f25c82419c7ad109625423d7c00100761ebc41983811cce698c9cd4eff9dfe3ba42fb8e2e9c6b385c7118d69188e38d287ece0521f7593c51b50b182ba056c70f4e37b4c2399a6e9c04b0092374a6ebc25b04aa38da3f7c2a90fdd373e6eb8e1f029e373a6ebc14d02b2375a5f9c9ad0c2a186412790b117e543aeb3a80a12f7943262fd927ea16354e44d650ab8a8e1422854c77d26a53e867c786e31f4141c679582c3209e4e4411340a381461ab2822c445273540de81b81cb037e44ca81bd0bf037242a27cad037208a3e548604237a01208dc8d85045837e06e48555037a33a440c0da91569b3336649224ed5888e111476a4fe5a51243ec86491949bdb1aa41644d99a06e4a9a16bc2d71fc90f0e6cc83c3079237b46cc4e7daefa3d4c4a543eba08a0fac8818367242d1fe673e8b5a87b3095416a83d904721fe44094f6d9eda492c15491f6a0bb0994858504b8a8a0834282504587d60d941b190d8a07b1d3c2b1910e93b3276489890fca05340a40ac90eaa053465c0aa904a9c071974701436ba05241741b59070a04b131c2a242d785a60b5a6b2d21724760b547fc4635ac1e474c82241518c6a05422a0c54100aa359260ed09f183a4bca809c0011b8e383cb9c8ef68a6314c4a2a4fbba07a121c24690128f9b17cc8c541518f9a3eec0a89024980b301490a92ed08864b428efcdc5049d30162229270824f049c8ef9284878730141e18c54a513056c98e5285a32a05540ac9048a4e310fc22392d6a45b22ecc0f52158882112496a5091806e00ec848515b8ad2159c04448bb8ce222ea779cef307cd44d608592889fbb44d42ff915a85af0b5c7ee520fa51e49c28ecc4450abd474e2fa85f3233d2ee65dc98a8932303544c851bf899214227f2d6e31fc92ee67f98bb891fb23f49d3500baa12402a47cc5c511f2666a8b8c2830ef61b52822d2a90bfe46927cbc2fb1f2d10ce8228432938b12f42dd89c4a2cf474c57e51658e6219d431984550ee5102633a84090c6536666ad8d991946356c5fb8b93007a31528afc74900f5443e39987728867502c2194ed9966a4cac5524b4b8dbe61d2159c6b705f609fc1594aa985060a1455446738c1a3b62121c2430ce6607a1e1c3c3077e2d2a84bc66f212e540a863c221343542d623086b5275d31b6393872518d922be45786e48a17101c2854a1b8e52286a859c90f121a627453a493b8d6a24ea852c461237d1d163878744a13b4dfc3c386c111dd426639391d8a12f53cc31950878e521c945ef50518e9a1cc4b50501d8e920c7c4764f0984c23c22802c76f07cd3fa6a00890714ed19ee33d926c9fb315b42b58d1685b30b5c16c92089983090417649cd998248ea1facadd266e0fd22c1c9cd0b0646ba7eac769226e0764852499b811a0b5466445eda5c617b44cd4dbf811a36fa7ddc6350f9a41227dcc0372a6627a26a4c03504c20aac6a44fa78e0e1c6cd2f80009af735ec2cd47458e0e1c7438d87449d8b2f0cad5427187da58fa10ec20d043a3b12111c27104453c6678c9005222207248b34f19a16a3eec0e58fa69e2316c46394ed1a12e4a0419c92a69d0727847f490a6951f2a3c741910f0392400a741c1cb039e3e9248dc91b136a072c7d44a29a4b645bc9548f7b213228a49414e5ba5fa0a2cb834d4981c6128c9cd4cc984c25ac2660d29123d63a0c7b34ae584c22b92573c0db04c21eea547cfb922ca0754859491b839e26d23ddc2ab0f76246a514c9e92bce246a4ffc733322127362c19306936b401c8b481c9222526762d889b493374c14931491588ae3d52451c0db01aa3c5240aca8f24b11eae0a8815720551e6680e81b722e11e0e9238ffb05aa48623c0c99b027627ea3b3c767037224523b3d16903863ef22c1c5831e5e42dc0e390ac8eb71d9c3ad4769839a074c8614583837206d48894411927a3e321d0c3d3105e5bfc6d293691b0108ae208822b1b0e2a82115c4110bd208ac1d381ad035e5edcbae8a04845710442f489ff04564bcc8e8815b0742066cbdb8f7f225603640f487e1282e160c1e781bf2591160e8e88f7f01b25edc89592af0b06427496982ab2f02498a2c1cf7f053e02bc04694c3203d0e868e883a1079e4b24aa98fd4874306ccbae93d11f5d08ae2088d8704560e8409994208743104411597b71b0e17a44ff83a10b051ce67a288151e31160e0ba9a6f269e135c2c183b3234a441c0df9299079e531c7db45839a26349c25e84650b06227c4898c411a861b3472d44d7962e16ac583440da00e444c0de91ae874308ac0cd84110bd210347b5847508f24aa41d0929e881b1044115819b099a5edc0c48d87284204c420644cd8efe0f3c185950f07ce0b0c8278f2b25fa0d22206c17513fe3edc06689ff34de0f349a78411051e17a425484cd0f02) (ReplayFast.packedGroup 6 0xec16341f18032046454386130c3207c411493ed20aa04ac0598c0283e301843b5876f0c2a185c08c856315ba1a5400c86a7058a07c46be80610ada158c543819b2c2a04ac1e141f1a262000401d8e2f1e063a3cb9b8edd1c920564026866c823312a434a801900c21dbc3b5800100760fe438e861922625d2408c81f1065e0d5c11398b32b2a5cf403883091bee06bca10882f1c5e3a3c6c890648613000401d96151bee3644a1082c79c5e41947474227a2620a7c82a819b277e50847178e771d1e5cdc5da830902b256820f8c11900c200649bc98132e4e37dc08481e9a8420d3a08cc0610ed600643b7871d0c2618649b081190452089c9f68267053e415400083f90e0e1c749b088b52e9244c401d81ad1bee3784a108dcf1ba639dcb9b939a82331c74030876f26c21a5400c86a70c32185cbb882c503d2332c0d6806d1afe50842f38efe803312a4030876b00020fe4ba491310ede00ec387871b0d4e1c7430986950c321c1c00c84fb033a069c2db82c9310e5c6c08c822926c6565419781292e7a3654038807f117e32d46e7919b01964fa4167883107023a240568e6682331c74383871b0e1e621cb8d80010076184c1ab8e3926f2604c6e7972f2336009c07d83e70cc2033416782e9015a07c200cc0610ed600041fc974922621dbc01d871d0c26185430c86170e0e4d8445a811909b25df456e80190452089c9f68267053e41546ca80b3006603ec3d9996d058e36cc6e5972d1b810f0e0a18660803300041fc80610ed61c1c3b7871d26c222d4ba4869522621a9c3099771058a0f0cb0a81a91c2a38e400c82c72e5e13e43d78dcb0dc637021e1cd9d05962ee416384f91b81046638e80610ede4d84387871b0c26186430b87070b6e0f0c114822727da41540598acd1afe04642979886878701842db86950d4e0b1420f84510b6e0f0c8f481a888a31c3c38d871d0e0e58540cf98870a5e19820f4c0010c2607a220fc5b70e1e1c6c38e86190c2e1c1c8418d7f0bd2621a1e1c6190c2e16dc6bf81a88727184c1e18ec285971c741ad8a4e858f054c0ac8db480c3000438a86130c32185c1658e0500c20b1c20f8a3707261d14b898a51033635fc691441f8e3a020c13983571d510e4e163819d00c10b1e1658e05058e0e4c16590fd058e3e9c77c8060872743ecb8942c79f4e0b2c70280010e3a184c9b097252ee207a65ef83ff1781018603082cb21f9018603093bf0e2a1d141658e050c261864771971303d2107c228811f035e50844698e2f1d1e39241e9934c83d3000430980612e261c543a28a51277e0b2c5b0913128423bdc7178ee903d208ac3f1851128324762030c2cb1c0a184c30a9277058e01842428d690002295470581b907b63b0208fcd9d1bf23652030c2c70d4e1c749dd82cb1c0a184c30c806133ce0d5c1ed933d1c4637fc0dc8e9680c30b2c08f82c7034e3814b868b612eda04a465a8df90726018470c829f0d4e1c749dd81e90fc20f6c18594171636368c6bb4393823e069c000904105963814163841f08a25c3408f81a72eda04a465a8df91b2a00045b0803b07a620aa163cee30d4e1c749dd811f05962d8470286130d2a186489883932e9a12141648d6933ce0d5c71b82c71c56387cd328e173486387448c8d48858f3b8c000803b1c1636840da808f055a0b1c05793790f7a16d43d8892d02fa2472242c1a7023d0e4e16591311dc6047c5b08e0500020fe4353871d0c261a5430c81a70592679c1ab8e371bae24c44bd9a6334ee0cdcd3942c79bca17fc6f4411f8b3e0b2c702811f090a06a208fc2cb1c0a1c749b09725023e25b4163411f8596381438e93612e4a5dc435393bb1f4e047c1ed8d6f1d825d345008df512a20e4c5d4411f8596381417c871d26c25c94bb88fa70cba2d8414f89b9023e36b44a88e1f0e76385a08fcee3000200ec1e9973b1c16368407f811f0f961f1c3f88be104ba5dca5f0d9d90f5926e6309861517be2f845e08be317ca1cac4dc496d9dc60b2c702871d26c25c94bb886a70d2a44c41628e3712da36344bd8e3a92db3e9c7168dad1bea25444b64d8d9c1658540db8d8c9adf1a9c38e93bb267a36e24b6c96d1fcd293e7159701177128060dc8e0a858f0b2c38e835b00021a9c34a82c71c6e28046b48a4f14ab11cc7154a4f80020fe4b9d8e0b1b425cc4239978f1ce61f2c3df8f0e940344c47718fa70c2638ec500893114c6293c627897a859712a416548f580a2443a165c8f500021c5430982cb14aa1d14b89819b14a237dc691d4212445295647a819d05950d3e7178e0f036a37aa165cd2311ea0d3c00086130eda29546b4974d05963854ba08c471b41295647a834f1a461db470a83d305961a9c38e93bb1dc60e1cd4383e1267a29547528d6e9c2b0b2c00086131c69348e47a834f00021a9c38e87150c261db470a87452e264efc9dd94211c1e3924781861f1a4605f46454e15834e23d26d0ce470bfe391247ac4a91b425c4c70a88f5202735f491448f59f4e00043098a511bee23d407d942121623bda70acda1277e3e9ca1090129b433e9c6d08e151df3433c77c4e15870e3e9c0008613033e35d4bb68a511c2a4cf26d0c3e11b41381e29c81449b470004baa84731c0d35a6bbb8d689b433b8c34e86a70e3a1a54898876d070e6a1c1eb97332e7a4eec1778561058a)) (q (ReplayFast.packedGroup 6 0x16fc80540a3aa3a028a4b2d61f259e67d24a8c1af035a5d74abc83de92831d3c39984c70e1d2216442852291c30c944704931ad323bf23c3c6c10f0d1c1638287170a1124b648795c8923b0a44933491b833a281248ccdf11c2238ca151c2a330152426c1f81a891ef09acc0648f58e4e63c2112cb110449160e393872519f10f4ea888ed6864f160c1e9832691c308541ab48d78e6219bc36298e491a71b14aab48bf8da23e5a45ac74f1a961d9a452c5d9332120be30586bb11ad20ae1e68f128003000485440a38002028a298c0010a61203600091348eb700043ad47ff80024aca3f1c0012db50b0600082c08fc300046e147bb80023aea3d9c0011cdd1ebe0008e8c8a77000429d47a18002250215bc001056d1dc600098568ed30004cc54537800214da3b3c00113a11d1600097ae8c530004314462d800218b21a5c00106951c8600096768e3b0004b3c471b800223da38ac00111c1042e000810a8a5b000429646ad80021ab2387c0010e411c1e359993a8d4f237437445d5850a52a2257c5d5095e518a352c80d33391a761f484208d2b0f1c467466d8d9a1b4c6aa4661b1e224ac3938bbe8c3311843fe849b10ce21c424946178dda63c230ac147028a009c03e80c88c2755d4110876d06a9180e7a985448bdb0f2cb684575838643da2b0c25504b6475a27dc5d9058d13e612b906489633824bfa4411882260da242c4851f9e07140e08fa4890b26cc8e644639c1a3d847d086e3206a4832228c2632e11107e406892a864f160c1938fd51e5e42b21f7d3a12f7d0f4e0e38fd487870f0c1e981d3038e076c7d643d387861d9c89f81cf1fa50f0e1e183d31eea44da1e9c1bb038a3eca1e1c767235d0e8661493948727152c2f6437f82ea246a1adcd7b27b9087610e97ce869f169492941718b4205c219ad8ff137d0c9e0dd876886130c7ccb142cb8b8e551a04ec09d07dd090e36f8242858f16ac9cc93e10dda119437b958d0af509663be907c844f1ad495041f18e5a3b2a0f4c71f064d003606b800c82e31cac19a411f9f9a3eda08cc6c1121104262ee911681ef036c3dd4061942a1e8200cc0f708b205c2007c1551f71000600c807300da12c4000801100310006000801900aa014c028800f0e3a184c30a81a30ede1dac9b093ed2ee225fc4c089651af2270c6f1404587621ffa000c061001e1c6c383800107f2644400c8d9b00aa01440008613144e29444ce84628033011400797ab00310116007801901ea0114b468e048033003c1f2811f1bee00041fc86951bf60424007869d0d4e1c74309861903d21dac1ee801902320684164959504524d8c7b282ef284255e4b9b8bf282331a74352871d0e2a184c30c8a8726c250841148e5b2e6e0e4a00cc00f0d2a1a9c16281192842158c54385e31542068400c8eb283d31dbc084411f9bf6003c08483e5001e06940d1859f0a961a9c38e86130d2a1864164876f26c208a4bb88d75001e078c3098615267a15842e68603114e22943d2930327de20dc5f48bf10e4a63c2084c00f008a01846fb83e500021c543a2800f28423bdc7568ee91d1e39dc6ee8dc703423602030c71d008a003c0d19361034a1c6c383800107f2644470297252ee25db40cc865d0b3e1a9438d86130b6e16742dc856100c23b1448188fb28824c0c9f786130c2a2f149c48be880c30004309805f97920ffc5f5404587c6003a00cc0010c263c146c18c471c95003e030805f00da22f400c81f10e3a047c1ab86130c32234c19780610ed6017c029825900aa3b84000803b008a01440078dcf0f5a1f1c084804f0cc206746be8226823f00640f880610ed6017c029825900aa3b84000803b008a01440078dcf0f5a1f1c084972709f65d2c47a819b2025042602a805300a21c7430986151b260d6cbb8896512fe26042ba8de31d263ae477a8dca80bf01843b581f10032000401d83f90e3a184c30c82c702d6047c084835711a609bcd138a7d053e5d240998df7035e50844178e2f1e063a3c6d283a11e1a0564132805e82130b1c08f80611bee0064b0d876b0002184c0f4976d05960424c0985e70ac62a846c18f051c96311c75942cb83d2047c0d741e98032047c163806102d637dc0cd81e90ac615ac64e96152f6e19820f4d37903d1047e03082c702d61dac0f880190a96000401d83f90e1e1c6c353871d0c2a1c1c2cf84fb033a4eec0d382cb065e0d5c4e7826f344e32d453e8df901d25d248ad81830b6e5edc08f9887001e16e41ed830b0ac238945c68b1b2556244c3d38603061209661a7826504b239421a7ce9304ae3992184d065206d0b2e163806109f64de400c81a7033a5d2c00c81f11d92374cb0d80610ed6512c6e7800f1c2a000401d83f92e924fa441883db282a158481b83cb06fd0b1e03080192e9607c400c8d932ee201843b5800107f21a9c34a86150c325d241638a871bee06b46de81b32842378414f91c11c9240a4730800f14810b1e030876b00020fe4ba481f10032364cbb886150c2e0b2cbbe8add058d0b2e030876b00020fe4ba481f10032364cbb8870f0e361c7430c86170e0e16dc6bf98872e360b1e08f871d06b6000401d8bb905963a2472283d304ba41920f8c76f00c10066254801882331a9c34a82c500020fe43098ead1cee3c0c7249a250ee1006608c8019150e04cc0f842278002) (q (ReplayFast.packedGroup 6 0x1b403984ac80470eec33f40218d762f8200fc5b30aed004601f801f0bce004402780510b1213dc75783dd215d007e02a803f003e16e40108023004a264ccce402580a624343d2802531e224aca8f8a770e4e00442da8a0712de2704c2283b1124d008e037801080430044010802300df17944d485b68047167c2da899713a61c9c49140218b3e16e4011802500e201cc2f385e90b1216142da897d10fa102c2a5876b0ec25f8431c8bc3332e253a00fca5d0042007c0118025009e0144d0380110bce01bc2c483dd23b501be010801f004600940278051340e13a424c90af0042007c41a405594ca2a2c01f85b9009e014454d805514222674251911d145a01bc4be854b00223d3c2c483b9215d01be2db801080ab2a6c53289a9145a666c48693b5135228b453288d513ae291201fc969007e14743828489009e015402885cf133e12f453685a519e6227444f886d120a547c03784d90d7e1264cac9a150a7a4b72037ca6d0a2201bc02a804f00e615bc9268a188e0b00fc28e89690f0229b451a87050a9668523c0c03f12d24ee428ec9690a3a284454d8a6518de1d0c4db451d92d214744d48a2c8a3b2a6c244cc6100a7167c008403f80a629144eb89691422299401f801080a7014c24489a9128627f2244c05312d2122428e89d7147119ce1e299a08a3b01540278051143227ec2ed8781133d12264b48011009e0154028859f0912275c5268aa1143a267c9d3849912264b743d38519263112260378055009e01440398a1913f615bc2e4851d133e1464a55405392d201bc02a804f00e6136439389db0b5e33c401f8a4d0b92014c50e856f2499014e02a80530e0a1d3c3b5876f341e5e946a484b5147619cc24489a1244e0d8493e403f89b20094039840b128600fc2e485c3146900fe039806f09b215bc02a804f00a200fc0d1891a93b725a45368a391286288c64693a692d325a44ef49d78b6a00424b4c9f113ee27ac4b489d30e4e16bc6b487c10b7e275c4a189da92d3002c4d4896913ae1ca42d887c09ad31c9c2d787eb0e86265a244c053009e19147f184892455352602a804f25ce408c24492f09a471ca4ae34cf9a9221e2a67bc6bf32b634f267ac6cf328133ce2de940899e33eecd0b4cef835e64240d945f19f9607140e08f9e87270e4c92f92610be2462a3e6d0f1246a0d9c90346d78bee1f32325c6d70c95338e4838764996b1cd46d4870e8713491c92185f5230908460148da9071208424e2c28307623fa41ca48af8e9216944e2464b8e8e08d43254647915e191a654d54b078221cc992935e98d758dc3ff4c478892114260cc22b032a4ac2601c6cf08c2126c2494005800a2f5a461c5e10db203044614bf38b62528448188fb120a21d49818bf18f4e54925f5c5c726012fa655683b117452f8625c846529d92f1618f874334112f06a4785ab270129262df889d122229242bd4bb9878a4c0ccce4bb5a372403c0de911a83e73e3c80a81f2971b098413286e696db46cc1124b61a22a0724804483f907e649a588c2ab19912bd6263904a8e43453c87b81c91fe114d639085352a752b761918fa295af19742a589c8926f24dcb3f455b93c20654ab5434b820e050c2ad834a950f0ba40fb94e694fb0ce43ea8ef494eb056cc8a4a738e6a1cc4b814a5582c24f0a528c2c31e56413c72d434b8a520d2a22dc45b1ea9019626f8064933f267c7d44a4f8bfe4a1a520c5f70bea49fa51bd0172245289e195818529951e3e2d9878e942b1afc5e1878c85bb1d1c16e403f807e424c270851c94074d140fb937b30e9280636f936e85bb1b5c11a82dc9217449c9418367245523ce0de8fd68cff17042d2831f050a23cc37885c10b4a05f4485935f11f620f43c2889f0cfe4fe2390c721270d24c613489308f2b28043ca83b3075e2b5a500cc87161a0eb45ed42b18d821e1cbed82b08e0b0144a3940058ac61d3c399800512821c842ab95791cf9155ea669872800b00142b1877d0e9e144439984d9026639f4be187731e0e3bec6e494cd089203ec9a840058ac61c143be874f0a221ccc26c97c31df6155c44694170f8e280473e8dc90ee6055c00294cc94031dfc0ce81a70346384c6c28eb51c664cf414f97568e0b55e438249c38b661afc393831b075e29d472046238e42051a2bbccf70aee31ac50186230b3e361ca10462399e6270c57a8c190c462db417d827f136632a24e1ccf319ea15dc6358a031832248c84c872506464aec67748c3892621d4cd44623983233dc2bb8c6b07960f3c9fa8ce30bb250842db99308aef270c5e08cf3183233dc3668cf533de4b344868af50f4a15dcc6a8cef2a3e167c31194208aef33dc6798c1933de24343d293250d9a33d49668af51222270c5e0877b16da0a1446688c319de547cc5e859f0aee188c67148c399ee33cc60c99ef1222230c3668cf5259a2bd44e18bc12aea431c32e97ba938733d4be0967f11f64c0c67b83c51385188e67b8c1914060e1c4e78dcd1b5e16e467a97c1063e0efc3a18a010e3e166c0ba818b34122db418598d52fda33bc67982030e4a5b4448894410c46189432f83f919e207a42f44a0194060e1c4e78dcd1b5e1cd42f489d18e9e1dc24e1d9a1195126fe63584b9190126e635a97be93670f2c9be957e930317341e283af085e193447d890d264525fe2d28a7292db) (ReplayFast.packedGroup 6 0x187c103861d00720c6c14f872d0c36182c3bc81f502e21fa426184c50af215cc683846506360ebc140839b12060a2411ec86d0f3e11ec24187bd01ba02ba0b8ca1708ca4f5c37b8d070b560a042c0890302fe0604436847b0906111c06e81712ea907d60908a170082018c0f8810308ca4f5c30f82070c3a00e418d829f0e5a186c3058779097a341c3f485ab0502146c2c089030f6e05fc0c0886d0f3e11ec24187bd01ba5d520b8c7bd10921e7c3db84870c86108a090d3d73121040e18e93d702420a1c144868f0d02010418d81f1053e1cb430d8171142e284c68385ab075e0a0448189012882206c312834706860fec0aa8015020603fc2c04015802a5d7a0b8c60b0ef212e41ff85a702e227ccaf48a09175e1fa42a288b90a2a21bc441847b02ae037418191d88243010430d81f50972048447d82a4824307d425c86bb08ca284c50b84c50986010418d80630e5a182c3bc933111a2341c2d583af14c21e341cd89010302206c515834704ca055409087c50fea1e6c3da864106c60b6c11e41f580820c6c396860b0ef20c740fa87e8863b010430d88b111f657a4152cd07050316ac1d78a14845f0c6c1d7881883eb4f5c39e80630c161de423286bb11a218fc0fa98911a0d07d635d87790c16119446886c900824f5c18d80630cba1cb430d85ab075e28542c08a81120624040bf81812882206caf48625068e0d0c50b8d0107f6055409086570f8a08b40fa879a83e3186c11783fd00820a040f8422f8082186c2b88a7f0b6e08bc10582811a0e0ecc8f882292cde05d45348a1a8503082c35d8c4f02e2351a117cafd03e32ca453d8b18823b174cce84063891625cc2e9848b00820a043bc84b9141a25cc2d387d70e5a119403180dd094611149c488b127ae60ac45c88831442055c1ff811d011e126c726860b0abe224c445888d10a6216ca0b80af03a607340f8822f0fd20c7415284230fce27d43cd42a5a71222c435882a4845f4e242af889311621ac437c88b7045e1d2c152c6cb24920a84c2e422f86f229ac0b341f190b6207c35882a503e20ccc19c92490e96108c1b687e700961e6c117806a89170a0435880410e5a122c68343df835a4de41ef448b8b5663c448188952f7e32ba140cd0509720104396860b0ef211941ff85a70d7628344b993890fae018c45888b9088a17cc9eb8883305628840ab808f023a29ac14088910ba6157a140c0dd006a21843df84a7015e122c24388d10fce0a0400a41578972169c1ff8a2102ae1392020cbcb00822f9a5b5c6232a7655e4b294b5b89462f9a5acc3ff0b4e11944658973113a1b8cc444b578bb217346924b53853606249e64b51b1960f148f14b4187f25df2596c4cf31820042584cc5900162e9a1efd84b07bd29fe2d185a70aed1426bdb953b028e051453f85090a0e00bc042952c817f02fcca64af38b96665a566cb5916b62d4c5ab8acd16a22c244ea890d0f4a002cacd8b2c959b2d645ab8b5b16a61c9c2d7892316812a6e2d488c49397578c2d789ca924f00ac01380b3124d151639594a309c914ee29d8544951755e40d44a77aa524c44b1b834903323d02536d637069209cc566987294d317042bb89f31a752996bf881ae94bb042c31481a8949f225443686b509021ba405582f92b6d293699788ac86070c0c4464a45878a2752520d0470be64132039c073232a464c2f9919894770c6c6544a39821604d246bc74d11ad1bfe1e28118885f627c37f83c52ac10ac61d882830561087e33b821f01850d06676842f068231a22adc3e307ba156a217cceb19d228e42178ce8945b178406095c1122221d4601442f99da28b4579955d16d60bec13f842f079a24444059559194d28e65df872919da10bc48687a5284263c251ac5cb0f8528b66768ceb1caa339421799d5121910be5168576868333ac2bb8341085e23eca1095dc868333ac2bb8981177e0ec45798a2d1222225451a9575218e1974674834119cd28d62bb8ceb145a24343d299d319c928b6bc88c1694473d748c780db1e8928762ff85f320e92866222844925bd1c6e351869b01d61c6a3f0c1650fc128467b886e8940f0c7c1ca49fd8c161ae4c554169821605a2008c01119690846008821093f7004460c49f7802238c248ec011123922d600888b48033004400c416d802205b24f8c011215527ae008922c9177004445d49df8022456a4edc0111de5275e0088fd886b700441ad49d380223a0a4e0c0111e0108ae008822a929300444a449b78022429a12cc01104b126a6008903a83d300440f449a180223b6a13cc01104f11946008865086b300441ac47dd80221f724cfc0111bdd26760088dde932f00446ea4993802237424bec0111b9925be0088db092d300446d449578022367a4a7c0111b0d250e0088d7e814f00440534927802235c248dc0111ad923c60088d66875300441d4483580224bea3c0c0111ac51c160088d608daf00446a5467f8022345a2e7c01119b516160088c9c8acb004462d45478022307a29ec0110a8d147600888f08067004401940898022022227bc01112ad12b60088a688913159492b43bb8aca496a039ca41149e4a0a038c071258e17fc96140718bea676a037c31f138901b68c786d7231101561c383e680a7075485b405183823f22027c6cd214100fe358991e804b4cb43c840118022)))) (q (q (ReplayFast.packedGroup 6 0x26c4017802d004e04440788eb70246051473f89b70fe258343e5812481e357dc288816100c255e46db8037007239a406a8ea301c6183c306860b04c6111c371834b0cd23a9c46385f310b63ac42108e071d3d0186abc80d51d4600e4734860d0c160184afb89b1022203c443c87f1028a3adc13184470dc619a20a2c027005a00bc6db8d5f024639fc4db8261041e583471e40f180c226c40888027005a00bcafb80ef1bfa55e46db8d5f0f9603c475b81231cfe26dcb068125af1e38f2091c4d30eb503c644880612bee1444abc8db7006e00e473480d51d46038c0338263088e0d2c2af8ea680c300e473480671c4201843f281aa80c30354751860f10be0184a9d895d0a2214cc75882051d3d018642f95791b6e388401b80d51d4600e473480670c1e1834753844501e23a7c03084211cfe1444b6040f181aa3a8c753844501de55e40928ea71b6e37f407f936726a103beabc8db7006e00e473480d51d46038c0338a55299e5e0c9e88e211cfe3a9c28885ff04c2111404b889311221fcc426812327d2083c1fd8e9f009638f475b8e5303ee5f5a06ac0d51d4e357c9c38535005e13f4c9c40d588a600e4734806701aa388406f814502a655e46db80f102c639fc13080611d3e0fb4b1597cf1d6213642fa80ef2f3638f422482711d6d018613080df009a10ec03093e90fbe14443e5854d028e03ecbec40618c1e183421d806081e355e404493c301e206a20a9c037006a36dc6b9815f01e202220a2c251010601fc06a8e2108a600e473486110c1e4f0c0a081452af237f401380fb022236dc0a980371cfe09e45f78eb71ca6112402580c91d9e365c04a879a81ab114c01c8e6900ce184430781611b56295407a82511bfa57dc4d89579004e03ec0888db7006e054c73f827917de3adc7298449009603246cb80d5012a4bda0a9cdb7004e0944306860b02a63adc139845b1c7a394c19e9643059e0b540638d9682a736dc01385111bfa114c6af860f0c1a11241fd88c71192216c3e387ed084257ec1078e9f1d5638f42808536828755e46db40f3a7a237f201cd1f5007103be12e820f2c4e5c7204bc0670abd00e60798039012e14447108ea31d4e17fc22280e11d4e3884033888f0abd025e0798e21012e365c0a3810f036e37f204bc0ef1ae603cc710809713763a540a3810f037237f2077d7b701e603bc0a34101a9e63a7a077c0ab0fb100e60798e2107c239fc7518d5f02ca115401c8eb720d6365c077871d028503be297836c8073059407080670c22183c1328447007238f4137808906ba03bc6cb8d73008e00d4b30808d069635743cd403984ca00e41a597952f6e37f46db840f041d03ce1f08e7f01e63a9c22a86510aca09a475b905d04de38f4a9d80390c1a182c0a9834b1b1e218a079c0f302c20f8473f8ea300ce18443068445084604040448e5304a209dc137804b1d6e38f41fd8039118e2194426806b0fea253406b82391ae6365c167973e884711140b0860f0c1a115c2258eb71d3e0fecbee88c6882f11041f7420f8c22182c19e820e87fb09dc41a43fb8c1a182c13284490cd50fbe307860b09c210021b6c1c51d6109a61348564869714cc74f804d00ce054c21e947c82a7183c30685110a663a7c21e8420829b5834018963e820f183c3058401070610d4a598ea280cf0db4710814d1bb2054c6db810702b239fc0ad8ea700ce05246af860f0c1a182cbdb834b2c62144426c84ff1d3e50b474d436d87c639fc0aa814f1b6e55e46ec4343834235ca199c1951bf90c768469039039640ca181d2992206075c7fc42e1894a410a16dc049261e04ec0b342a5936a073615281d1039a3e72152cfb303ae42b2140c77f167508f611e83cb078e2e1a11ecb49079a310a104d6810ecd081e366996083eb0a14b5840258b9216c401286ed29e107c635a85db0e82013c9d38911112a1c1c13184610d9e21d424980d50922105c026886d1cf224343d285b1004a66c43fe85511065060648189110c2e4f820bfc6b507de62ba0abd4e926de4092090c4cf0a765aea081c3ff0d6a2d6492840918782119c2eb817d2b761bec37786f50dfa1a2a031c8db11ca4c0c4388bf08083018c6828063012231d402086bb0e5a040c48188fb10ea4f5c68385ab195e67dc24d81752a820e9c5b941039a0e16ac3c24063808212e42d3806330d60ffc44e812110da1ff46ad406399b207c408180410972169c090982b02ea532c988872d07fe018c0ab84e50a9619740b8c3d730e5055e14785a707fe1aec23284b90cba1cb43058779110221ec43f944110da51ec9eb89012bd25794349982b040602ac0ba82c329964c44b3783170e261fa4170865702ae197c3a38c5482af62bc6ac41038122329472f80410972169c0488ca50242232c1ff872d0c3613ac272815710d621b442c8903020657a20abc5a707fe1aec232847b0be6324a090c3ff0e5a186c44e889b113e510443f89052bd213ac081c33f1429024609088fb10f6219c03181030c3e0104104861d00720c6c0f8829f0e5a186c23282811a0e12e42d395e51442055c272847b01ba0cfc2248a990f5a505cbaa80af01222022090c0630206187c02082070c3a00e40f8829f0c364f5c2328121142e05c468385ab075e0a0450d948b120605fc0c084c3047905c60908a170082018c0f881032662) (q (ReplayFast.packedGroup 6 0x60dc49e8f81038210421f7c3ef0efe253c0d9957907f65084c2a807d0803534c7d743fb8e661c3c279877287df1dfc0c685b70e661c3c2778772870769bcd1c9a4886db08f4206407180e246acd0591ae86d72e042dd8b7a86cf55541da4363a34e3fdc885435d86ba13749a0435da2163ff40de91a686b307cc23a83539e2a3cc40de8f3c869744bc2fd8f6c868747241078ed5146d0c1e0aa8306867b4cfc47d93d712fd0cce769890d264a22b444f842e856f0efc18f874312c909e6305872906361dec25b87e9045d09de2d6995e84e3488492782d5200d09a626a83f684b311843bd82852a961b7434841218efa048212ac77b2039094e3be8b2c8043169c010423b8b6633da11cc6cf0c3108461338a02841f10ec50c42058d521c6a0d5c2c3139905b606d8ae482c31cd412c415fa1d60bb20a9c4b92165051615b8e5a8287009c29b41258efe1da2091c7610f5d041e2b5856d011104160c48032820306a486781b281ff06342f340fb8bd22812079cd53008234d2078c0f301e20ecc1d78ac081eb2b2c1d98b9c81e72b3c60383ad174503c65f48b9681ab295406a40ef967e2e541d98aaa81db0f2c1de8bb281bb0dac06e905f06ce40aa06ec36506c6409a046c9d90119035e38589dc81ab0e9419589b0812f07640ed8f9a812b0b8c9a4408da43e2764888836724e501ae22e8f5480cf277c3a787030a921ecc26882110dad00ee48b97bc80730aa4499401984e618bcb249640802b005400c8e9b08a603b4a598e20802b00e46ec80151c420704758803b00ce6954755406780ce025c6b94067ac420054710803901e6376201dc0151c4200e401d8dd8802b006474d806b1d4e115475180391bb2012403386110c1e05bc0468dfd020a00546b9803501ba023c3ce879b0f8a03546cb80e70112094404a87ad1b6e10e4b1693671d3d035601c81c91bb102563078611007237640468dfd020a00546b980350092023c3ce87f71d46037400c8e9b00d63a9c22a806700fe09443d680ef088e3ada00ac015034236da00ac08d1bfa025426c8014812b006474d806b1d4e06947558455011a41eca88859b2841005601c8dd90092019c3088105006e183c00a80951b2e022cbde409788ea3a8a046c06b1d4e06546db80371d4600e46ec804900ce183430581971ae603743b7876b01aa39fa035c0391bb201ac710808d01fa04141998db6811b01ac71080f51d46111401c8dd90092184430780d701f637f40808d9701fe025c445879b011a03c207fc5f901fd04060358e2101f61f4c6fe40ff83323aaa07dc0391bb2072c1ee8e9481eb00dc01a83431b6d03c60cb8d7280d73a8c22285ff01ea36dc01c8dd901fa00dc03580d726a2136400c8e9b0072376442780f12f9e3a7a07acea3007237640da8dfd033a3aac0cd84751ae5035e00c8e9b0072035c6ec40f18c1e183428c842081af144428c81008033035c00c8ea7082e36dc07a80191d4e182c30780d70882100426e8eab082e36dc0d180ed1c41006600c8ea301e25eac71040f1803203b475140d59d6e0994c0a40198c1e182c06b84731ae600646db838309c63aac06a81a51c410356307860b01ae11cc6b980191b6e0e0c2718eab007237640cf803b836a37f200cc03b0ed63adc22180d51c4203c473f80f50072376402480670c1a182c00c8e6904c6037c31540f181aa3884307860b01ae1dac75b8443080200ec07d8e6901e25d2c75140d5834235cc23c80d481f700e46ec804900ce037c3ef85ad036a3aac0ce8dfc81eb3a8c078c47308e235cc0d38eaa81db00e46ec81b5037a37f4bce8d9681af00ec01c8dd910ae21443fd80d71c4203b421a8069088210fc2218ea71d463adc0788db701de03ac079c1bd1b2d03c601c8dd90092184430780fd0f3606f404597fd1b2d03be01c8dd90c2218340b583591eaa39fc11d8e5281db035c7108847007601ae01c8dd90092019c0da81bd037e37f46cb8e9514a639a406f806b04aa098c12d8e531d6e2a1c71e40d790a200ec07880d71d4e13840778db681af03cc75180d701da11cc6b940d781e63a8c0b788570ff603ec428885b007600e46ec860d01ae3a7c20e8adb1d6214442f440d7908e215c01c8dd90092019c306860b089e060c128806b01ae038c6cb8e6920d6363c75b40f382de215c3fd80fb01e21364428885b109a00e46ec860d0c1603d422c8089237a0944288866b15b63adc74f816d1eaa03ca07dc0391bb21834220843f088610dc7538ea31d6e3a7c0b780f508b605b4079d7b51ca639fc1298e3c81e3211c3e780391bb203c41a98db681e3214401d80ef8072376402486110c1e06840ca8d731bfa023c082879a81ab068c75540398286035452a8dfd01fe00e474d80670c1a57dc28880ef10ba2b6c74f85331d4e1384b28841681df035452a8dfd01fe00e474d803b0c22183c42584171d4e14cc0838e9f09c60134755879d011e06946b940d59c420354753978312ba37f40dd8eb081ab0354abc8db700723a6c033844109c20fbc4258847111a1f3c2ac97a30a2203ca06ad5791b6e00e474d860d01aa3a9c22085f509c20fbc7588851108e216c3e797a32fb237f407d93d118a2144434e8e9e81ab357c030c62d270d00e606a8ea300c200e471085ff0bee3a9c4ae8eb0807303bc6fe95791b6e00e47348d5f2bee) (ReplayFast.packedGroup 6 0x48ec1548f668117068c0ca859a80cf133c292852900ce022c073824f01360f745b682a4849f1c7c384874f0b9e0d0a073c6d70116019c29485270a4a1344267871f096a1c242b3856907ca02240f185630e9e152c3b583dd0f02039c108826b049e13c432a917529661a8c350938d09a602a40d29421090a4aba269c19703324402073c49707ba13dc8ba94b304e244a42db83d4811757d4033c5670ad213dc04480672c420f9404583dd1981019e38f950f0a52149c29284cf0e2e159c27b83e50ac6134c073808b0052026c03344d3899e3a12242d33d0f2a03c4727874312d909061e580f081cf039c2b384cf09ee45d4120406780ce06c2120c5670ad2039c04485290e121c7c38b85310a4a131c26984cf090a1b5c03382410362039ccd183cf30191216167809f0362604ca10832f251644ac95792631efe053c242408b8dae133c8ba82cf0a52149426384cf0116065c2b2408b811616dca10928b255e498c5888f7e8acb0694a10921a891304ec62b43bb9fba4562036c06d077617d4244455f80160d022acc04d0092148a2a2c10b2e321c3a29dcb0115ed14de34993b28a671c4c3ae93608a372f9c2ef8bce891f1f8c9b04255896e1cac12a4401a57a1004800848f2571009624c86d9004910be4a794f5031a161c4784043808663221a3c49f04910ace13f880108de0aca15ac563085e2bd2021c20b0d7a1cb414183ad063620ec41c94411002206c98d9477056a010c1a3844304c2432a28cc65f27125a3c01f442d8d6a10b228bc20b10b2206c90e4017802e42fc7e281d5232114568c990c9250104763bc811c848b642cb5682451b89144e39794d88a0f1dd423093bd0f1d14061e7880289fb00cc36b8f3889df60c48c6439b8f121e2c37886f30d02205c1cd40a5826655940528506823b0c7c1de84bd0d12047425e98cc85af2c2c4ce8d2a85a70b5c6b2427185a609c21eac3d5103a02345a1405386fe0a940298fbc89d7455427581db038e3f0a275cfef0386463a00bc017037a15d2253c4a71f62454c0e29132894f129c7e281bb1fe9129e0db81d123310aee416838084df0aec1378e70892f1d3432c44278ce2021404086df169627ac213824500650eee1dd918e891b0f2c1e28bfc891733d4b119952890f0304631448581b60aac7844475a2d6458c371914888b7312c6248c3b0b62116c3948727173e306c60793b70db2126461980250a965a1222dcbf3181d114e24b82fd0bee17cc82444459e66471a21fc6c32619052e0a5843e871740c40de8f8a85b306541fd42d385b23f8c1698fee86d70e2c09789e086af0dac2e2961084d709ac1338356887f012401b8d5688736034c1744378e1a2504115442faaf25452216c4650b46128cc448a4888472404487950a8823451c2f34401891a121c7ff41d3972a030466c41cd839a07640ed81d31f210fbe14f96e487ab10b467843d387a6104a179c69313050b6e615907085175884176427380fe23da123c28b05921a5c528420d848e4dec179416db43a479419f926a828b01d4147819707ba4f3203ac2c32d7201d410a8167028a05b41ee8a7682db5ae416187550ec205b41a483e7073e3f042db416d851e1dfc9dd816d0e1d05160b382c32d7208541af80750efe05142668a27036606bc677938709e61ccc2b184ff154208341c1811f079a530c206839f0eaa1c3a106d22f24c63dfc9578dbf203e419c87f4145851e01d48278f2b05861dfc10a83dd028a4c44b6c819514aa5ae41af82db0ed6482c0b3829f22ea08341c19421023e13643c183cd24ea19244a2420da51648bc9318f7f1336407a0b3c18d132d01d6b5c82c302ce0d2403a416789520f54139839f07ba083410a84cd02ce4f443a783ee841b12a413983dd07aa5ae41618753041a059c0b6841084e70b0c615951b04e654a21eac2c3051e59bcbf993bb04e741c4139987286870f7498b42db86920f5498b420f8e9a4d12106c2730efe1d9c635416787ce0e7c266877f02ce1d4c3af87ff02da08ac5eb87712842530c7d7416d8b1602942db4167899a059ca61848482cf0b0cb5c821506be100414f8f2b099a0d0c905981f1e2e3f941f383b9041a0b6c211816d041e41d428b816688470b0cb5c821506be13341f383b91e56607c14f8343041a0b6c31a85ef00e60ce40ce8a4085b710049058f171fca0b6c03985f50bfe3dec485803529750b6e905816d0382083c0b3934b0276268c16d420f935a2e0c41b8a571a8a04ecc4288c082db482c0b6820f135a2e0c20ec235106d083e0b3841d21e50836602820d041d107628985df18862e1c6a083190c95059e0b38a1f1d1644e44e4416da1b2435c86e90d521ca3cb422386e3006a05b2200c04b00923fac00390dd21be435487285f50dc6296a1a1c35f0686012c0248feb12f6001c2fa90de86870d7c9058f1707ce0e7c7f283b90722100420e820d256a1364a6183431fca108c31a8073070257ac416442392ee5034242441d9e4230143d893e9108620c41c0807317ce2f8c5f29087173a0ed4be84401833a0fbc3a7822a87f706741154215a09e0b0cbf98215070e48f4aae957908460fec0ce8189116a08aa1fdc3230efe1dac3aa819d0ece0fec20e8189284222d49998400884748f40ca97f2883b4c844ab858b2fed105e07e836688232954abc81b2881f))) (q (ReplayFast.packedGroup 6 0x116422a800f032e06642f4853b220100267bf92c924c64a2c895909f00124aba007c3e508b2113c22a845d086a0f741ad83e307f6003c167953b2c42398c29d85e9212207bc8578385063a0dfc07191ef060e454a007c3fb034a15ac1f183dd08b2113c22a845d06b65d74238953b07ca398c21a80871e3207bc857838501c613b47ac824d135a03741f583cb0e42003c32484e322c113b6c3a86a1228e5082238c3fb2eba06942b583e307ba0f9422c844f08ba021c23898750d3e1f8490790ae88e3078cafb824d08e202340f78d051ab616bc6a243fb8bd20fea238c9ad084f310c6118c2f1396315a1fdc3e307ba15ac1f2835b08ba116422a81b10a76267c51483fb084e483c1e284ec87f73dac239929e836316dc0d842d588e20fea15dd635057503d607a8c4084230b5487141678b72059c550418387c605bc03583550422099c0c1440187ba46b420045c98f46393a26bd08109ad11c64c2847908e23cd22e1c5bf1479169eaa595ef26511666355988a8b2f16d44fd91c2868f17241a3458f83d607b40444509850614221b2d10724da0d9494c458d8b6a4972279c65d09e50c868c9832122a1162e2e393d28af316ac2d88bd48aeb16dc677457381ae16da202c675080a150a2b2c6a52bc5151e2d785a50681151663399c318b907462a2913d1fa207448e84545a2fe4782294c65d09d5144e25b87410bbe144a12ac60b04a914962cf822a8a130efcc83938a89e7152c23a44f1b21e2b5cca944eb9462528226fc64d121a0ebcb0393fd2645137641f88e887131194d0c42d585aa3ea2159c7770da20bec35b932b0e52240ca7f86f5056504fe1c4813f270e42ea269c5cd2971134610199f089670ffccf8847d0406624a258d4cf330a533217ad51b05ea0b6a24bc18d0b6d122638796ed29f618e2242c65d08eb01e43b940c38cee084c061446398720c7c69a98d30abd112e14c982f279a0e94351829b0656376a21bc5c11a89109e79f83d8850304f4140435b83da0d6a205c4891a410fee8928afb22310f66927916924ea2b9c7b7435d8e525b3a1adc76b07c65edc0d0819503460f941ee8c11117a0d6c27985e906b90f0e896917686bb0d742cc9475039a44021aecaa10bca50841ae435b8bd2165c1ad435da5164bd497792af22e63dfc93186e315cd0d6e550910086972c2c58a85a516490d262d28a6e811f0aac0478cc8853b0ff448a82ec83af1c4c3aa843680d301a4324405183ae0142120c2952a39083660883fa821715dc58d810a83fb328418f8c5283df42bc1c286e303de07f47df81cb1e3507f60ea81cf217107be1c290af0dc62d8423a41ab8be22ed20b4c029005a12c203cc38700f1055e2c787dc82a31dd4ac0412181b650ca085c10b02424adc26f90848243138426e908a8217422496240f9896617ba072c54705320d6c1d5846908d6028e195803280f31df41c787630ed2028c2dc83e107c60f5c3ab876f0eda0ddc2f489d10242133c18b80e502a240340b4810b0a8a04d419696f12a02055c0f7844b0c7a607cc8583c3271a03340cd80f91f5601e45b6834b33ca009472795c9121e50741b783d9200617ec7e441698efa46fc0d681b30c525884ce797192de20bb4c0b8b6d2dd617f42bb835d1f5505463b1875707ae0f8c051894f01cb1df41c787690b1216d40b4908f0201028e1c783e307ae1df43ab87630ede1da4b09822b0146162c19340a387c61dbc3ab877d071e1d8c3b4838d07c20f5c3b687e30146039421a80812c2608ac3be89a10b6a63040b480c702a206ac14f84a903fa2db403841fd9b76103c706846309d600dc1318a5b273506ae06394fb016e03e410698ef0c7206ac72789350b9a103207ccb3b267a6792072c0810efa0e3407c900d01ca0bb440196f1032302dc52e40f98102063c0c88439084e4312072c08131820322051c77d0fc60f8c3b78757071e1d8c3b4961304560e341f083d70eda13dc05180e501f207f407589a10b6a05a48a2820d0aee4cf457b8cb2841b18d403882411c9d07f625489da81f33c9c17690c503fa08345a584230855039640180e5048d028e27b877d0fc60f8c1c683e1053a53ec1a486c5014612a407c40a3aeba3cac051429d8efa1f8c1f1876f0eae0e3c3b1876907c20f5c3b6961304561df44d085b5084605a42058639090a06a452e82c30b1a5bc414e86c708561ab424b86e0890b067c19341ab96da06aa211c77d09aa3e621e1d7c52f521a6431b434fa342162431a434387865884545832685a3172c2e68c14855b066c50242a5abc6536c165416d82da415a012cacb159e2b441568ac9004a16d4562872717e62b0a012c2d115822b3c5688ac30ce624343d2802529c22b12012cacf15a20b4456082a5158e0ab45648ac313022ab426795370a960092168c2d1121a1e941528ac7055a2b242678acf29421ca43a7876715590b461568ac915a266d49fa8a9e855b2b4456193b9159d0a965688acf054a2b241a78ac2854b2b442e28741159e0ab41528ac50e4e247c2118887279606fcacc42a58a220a92156c5b1159d0a9656885b5158e2b0c2e186d9274e17a448888750a1223f483b946e84d71694c788903112a21d435985bd093e5b1416886fb12f1093e23088c281cf51a46a385c71a41026e04d80e71eae0a9c7a340e7855a0aac8ee409ba3d6) (q (ReplayFast.packedGroup 6 0x32841e28d4328de02e40db81c906ea08b408886ab0d4211ac2cc83db276504466a18cd50932451c2cf86048213356c06b84cf19aa1b644d6874307964cec6a18911121e21d4a0e81090b3a1aac35084a9093245bca37954b258602e40e48b9107b60f3c17881fd329d04266ad8cd50db226b499d891110ea035c6a181872d6e105452c980713a1035e06b8c5281ef095448740d79ab634743a485df079603dc5c895c5121a4c9406b8ca103fa04249af40d79a3a177c3a480f71722571448788870276035c68184b70222148a06bd2ff01ad03de68e85df0226050c65080f71259050eaae80d68223347466a811108363552089c11301ae03aeaae84c90b6a04cc8e18ccf031625a42f48f3a81af0f2c68e85df02761d245428a8917ea0c640e78d0301ae35543368ecd121e2434a0e8887264a0dc49f58a7106f60de41198b9102c613246a193f5194203ac2cb81750a960c24590851f0a420a240f384bf0982106497b40d79a3a2fd40e78d030796177c3a480d7172257140a1890f121a12f444393251a62350c4fb80eb194205d42ea40d78e9a34745fa81cf1a061ccc1e585df0eee04ec3a486df0486060c08984b50e2a092cc0f91b70cb619746a79637082a093442c88872b961484592854b06160df428298f701ad09362ef892c84972fd418c83cb0bbe08b49f5941d1259060e36f831902761d240c1822d27d6208441388eb1112353c7b48522839f0c641e585df0eee04ec3a484b70e5e56140a18d55172266e40c1822d27d62084a0e9993121e1a0ccd541838e9a1d248db865b1a9e1054475888482c7347469889531942177c09d816317ea557456e833517225a640888d55046a179487141639a3a34c425e814302262e420a1c3190bbe1ddc09d87492b8a243ca0e888722be29c42918d4f1ed23552089cd1d1a62254c65083cb0bbe04ec1e795530bd6444a088c74d0222340c3bf87330c46335468e813b0bba350c2f484a90932449a088c4d91ab626b468e8cd51a0612dc36c851f0a9a350a07bc9ad1a06347466a85dd01ed04266ad817d1a6205d44d68cd52afe243c44380eb1a8503dea0e954f045a221c09d8749096e042412a85231aaa353c20a9a1081d73474165858d1a0503360f39064814303340508ffb03864a62066d19d1f8e076c8d240cb85fa114c84a85f5208d02860e398c6812b27841e8406d88da01a6c1c8339081d016ead78acc80b3253c0c684e9132d015e19c805700d2154c6f94057806e4192000c0010bcd012e55e8abf155a0ed455a87431082559cbdc40398cbe34e2017c2ab082d00b61e583c71555009ea618342800f441c94c81bf2349000e02588a100960ba416780952c42001c001805b0c2a009c9278f6f326a4a62013c00700960ba401c802713620282013c0072af2012c17482e7059e00e4065854b012a5884001802f005a009c087811102260324bde83ab00fe03ac12584450ea22cec03685ff00e604f47a28057199200441f740398196152c02580952c42001c02c805b299e058ca6696c12af22284017802d004e044417382e92dce0324bde83ab0ea203ac9c784452fce00e459d806d0bfe28747a2913f01ee18d201cc02d1d8e493c7b79169235e01c40a1803914e647e2065c0cb00960254b1080070006016c02688a1059e033432792611efa060c98f91fc8307001c026805b0006012cb1080950196228416780cd0c9e49847be96e5053e5ac2066d2551eee5ac414f82a92dca47ea065c04b012a5884003804d0e6a228416780cb1dbe14d497040cb800e000c02d864f24c23df4c9a92ac81430b8c1f3404b8096001c06680cb004e5af2025c04d0096489cb108f510306073cbde802b01420f94177967514024dc491284732455073e0259181030648840e7804b2c423d44167800300b652dc90496b1055648620e7c1b92285060e02582e5241258847a880070306450ca5a807d2785060e167805b1a9a0aac025921880bb1d2433e405780ae016402e8f45231e51843f7917a82df2f6c2d18be481e7354c5948d4717f2336472b8d0681c72ef498a8bdc81bb4dfc8168bec813b1cc407940879922351c1df8c4080d72f946688be317ce0b1c5ea403b99121694652400f96ae10dc6994009af5607b40b7800f011209442b784d907ba0d6c1f283e3001206640d285b50bc62a843b58a2901ba00ec4d683cb241d00ee1ec9298801307b40b7800f011200ec1ee83e500120bb4133806b0ade1ccc1ad824307ea060cafb96f30bd2021c550825109b20f8c2a5991701ba26b441b8365013a0e9c0cb80c2813b078c3ca933d1c9e10042e485c324221b4c6318b5115d5002601d835b001e05bc2b781ed011217a40438aa107ca094426c83e3013a01ac13380dd2a760d6c007816f0ade07b404480871542094426c83dd07ca0f8c07181971e3a0024161834a81c7038c18e873b0c9247ca071d2751fea073c8a940dda0fe4d2c32490a281873c7400482c309ad027601d835b001e05bc2b781ed011217a40438aa107ca0f741f182712a76027408f8008813b003c1f183dd0bd20d6c0b7856f03da02240438aa100761ccca9d87550ed60f9413880c301c6279ca7986590dc209ec04e82c1016e00ac06e40e38e1e132c215865901bb047c1ea40c385023b1a01dc35b0075021e399906112de52bc34c80c2801f) (ReplayFast.packedGroup 6 0x2c4fb8b37023e24aa06dc23d333901664fb80db03e20164007811f20a6060202cc0db03e2003c32e811f058e01645a3935d1669036e0f889f716fe25544ac84d9001e1b34288811f0d6a1194251842d149221b444a84812d3a64f406d826308862d3436683cb29723d3c0f295e083e35b5c5c385cb16cd078619583291b8a4d0a0ecce87095242ba0e7c8951371028e19480a2837f065c12341bb966e2cf45998b2f10aa2cc20d3c2eb046d060e1f29311121105e60db81bb1fdd05be24f85cb0925058e0ca820c82c309d41394113aa360b6a088c3c50665035e2bc816e80a3076402840cf8b460e22010c72b004101362348268808b1df4a10403589524bbc96081b9038611842498873276a67dc022887111b61ad40df912522da043c80c94b500fa0b3496d804d2c423de401a979f25d210ec0ad80cf29860b3ca5b92591dd63b9c98582a108a21b92057c4650db61e5c48693b50af61bec37b843e80b712640f8401d8b120582007c1130222035c00e8d0500b61dfc0228571015e003c97f8bf702c613a45e08d1f1282158c5eb832b2af253342ab977d029a19ea0b1c5e7255d044e02285ab015d016e08880d7008a02bc02d8ca311f605f49eb85ab33ee335a088c0af02220ec41d7804502fa035c2b8801d1a0a2fdc593899d1aa2003ca864111815e01142d5811101ae328c6a280af01ae044cac880448227007406b8d05015e1ca497f8bf68223035c21b8044820b176444c99b481d730ac1f6936f0896061408240d7935a01142ec93e5015d016e0228e81015d01662b18733070e2722022c05b00b20112052c18d0b19016e022805b31ea328c4d695c912261f6c0528c7b0276323c0b191ad0b1a05d40f080d7090e2b3206bc04531ea328c4d695c9121a1e9405280af01d6566c5d8405b82c626b48d68045014a02bc02d858d02ea035ca9f88cd075e2e4c0758bf681af26b4052804502c602bc8d6805b1a3e35142c693d102ea171c09d87490d7e0c7c00e8839107a5004a0e87db120e4fac1b881e103ba095c05c967f17ee379c075813307a2129202dc16300b6029468885df135a1d0c18f8045015e16340ba9a09170603ac55c8be280b726b418f8163235a011405280af0b1a05d429d940707322434992839d00b6035c0758aa880b726b40228163014a163429d9407121a1e949e8805b0bd201142da80af135a02942d899b1225604ec68c405b8d8a43a40b18409015e26b455c8045099202942c6899d02ea165c0888113178a15b4083805b0cfe02d4adb4163935a46b4052801d015e33746388d050aee2ae4bc88bc7121e2434a0e87a524ca553c57c816331aa431c20e8b6e82c700742bb8163015d044e0578ab9056e16c45f140459a4a02bc089959d014a342c2e38113008a34cc2f289ad2f22243ca0e8179190a007497f834082f326b41e580af014a342c09d8749003a0d0418f84df2a9e0dc45ec82570c920cd40999032822726b447d93032f2234ca052c0af022602945ec8729135a34cc69294df2f21029608980a5003a0d04263874f0ecd02960898c85003a044c1a085630e6634cc26389ad015e2ae45ec9537014a167c1fc82b707620e1c16b8e031391044e4d6801d015e044c2bb8d052f220f2c48687a500b231c4932898115f22f1c0a181638b0652820a1c74f099e54c4aba86132f9e1dac1574113899e1d3c399856308ea16d449f926f2af2180a088cbf70b9a2f8a022da57015d007608980af003a335c11d8113015e1c9c088801d0b5e011462a98fb164e0fe41ff95311aa10116089811117ee0e448d68113015e00742d7811106360ebc5488a8d0e4e56e402288730d7e1e3c15f8a61120605dc0bc8687050e21b466b92310b965adca3793292a920fa43dc8ef082270444057801d0b5e1c9c2e683c5022626b2088c9ad0286003c0b181111a65058e057801d0b5e1c9c1e5811282870164057801d0b5e1c9c65191ad0b9a044e3a19598822324a4057401d9a8a04440578727003a2e0c23b8c3e803b050c5f183870226323c08880af0e4e30fc00e83bf0e860c7c58a89c72c160c2cc6a8d25096a5fb42688d36828702bc0898c8f157230fa089c0af315e23ec98183911a8a044c69298f52b9230fa089cd45187e04443a184af198504462d980ae8213082c13c40d795be0ebc1d88aba817b1ccc2b184c70e9e5df4a74880d034e37b2057cd5b01ae32846a180bd015e08fc69840d79a8602f40578d311ab63d24456889f01ae04241d340d781ae356a084c1750afd035e6a180af1a623d245c888ad280a552c66a40bd815e34c42eb8cd4815f350c05785cb19a902be08480af0b2616240ba8d5b01ae335436c8d43099e1df44d683cb26762444486886d10ea4c9405e8ca117a22f141848b2517221a043a796b7082a04440fd8563055d04461858d0324664c249948d4f01563cac97e40bd831a02be0848cd51a86356c05784e901ca451c22f8499135a1d0c41583cf172102be6ad8cd50db2350c4d6933b122221d4057954b172102be6ad80d719aa1b644d6933b121a4c94488886d19420f146a182cf02222f441848b250d021a3c144830b022602f4254849922960c144089417015e4ca423f859f24660fe4cc34113922221d46ad8cd50db251bc6a141119ab6335436c89ad2676244c3d3890f283a244443a874303fa))))) (q (q (q (ReplayFast.packedGroup 6 0x63c0cf819b01f201843b0811f01d103e612683db07ba0e7c0c780b50336067c0c68a270efe08ac3a78941284203fc7d78141010a0f4c07c857722ea3072132c0cd285d063e0c6818e849b09341f280ff0289093612695290e2630ac0c4818d04a606ec3b785670ad226a2129caa10bca005a126d5290a021dfc03080ff0656155c0a093d11856473c5a9832b006607841f986e127225bea00bc017081908ee52a9985136107465c280c11989069e1eb823a82d72eec59e8e4317c903a67d7806d01ad03868ba8cbf125232ba056c59f129e0e0a022cb1d174a0f1c59f4037829e43e48cc40118a7617a40088017932a48e2006c00d068625741a180d1269203a42f4830d13bd003601b800d008a158cbca400da96e5d2c3b787550ed6005c7d581a702b200442b485670ac602b433f858501c2615400689310cb214ac21482532841038600b826502b207cc7d584a105c229f4861910d01c2389a056c32f067261541704037af060674a5b974b0ede1dac00b81a703e6056425082e104ca111c19c8381033e20c41a9850314fa3e72006c3e7296e5d2c197800d033e06747ad8e992f060ae400b81a703e60d4c2508265088e2bc2006c755008a0044256800d0b7245d479d8252801b011400881750eaa1cd420685e70a56274400e831707f20032008c5e90a761032006c76f0eaa01143b5876102ca0034aae894f0ece530c2f3906d035500360e8800d07b652dc7d5400d939e09340c9800d0e3e1644267936102c64b62006c9cf07ce09340c9877d07a20b3c3ee870f00221654a32816b0bd20d349a2852b0366128418a920b2c42595c7c3838b204200dc0069019015a3fb2006c1bd223e44948708645001909360c5809f0bce3eba0b5c355033605ac08d87190a96299400887dd28ca09a405c88df1b3209bc359824d0aee67347a7999d093e243462c926515c5093612688c484df09bc11c8cc484df09bc251881484df2ca46848f4e84d30c5c4a7817504d20f9c4d48fab0cfe2db40e84269862e253c0ba83b907b65fb40e88269152e45e40de90d121e20aa479b4269895234244cc8f8684af2c4c62688ee83a30f0ccce890d264a007c0e899371e9a09462d68f1083a331046488bd1162d007e2d8801e82cb1d540d781ad2c4228142f384110efa055c09140458ec20114bc181af035a5884bdb852f03a101160b280450ed10936480887f09cd092e39a8534821f55e40d6810f3175090eb108fb4847f324c621992f163108de68695d1186d0566cf290e7046d0556abc82ac829f05640a78155219a55e4826423b9fea0ce47c641d5ab6e0b0cc6282f2812f0c0c04b910703aa3fea11bd6c9218108ce79582c325f25c8a0edc261192a5c220e3c051038e076c7c9420d9a8e170469a401b9a8e2f9c58c801b1a750466366800b02320094551872731ae16bc55341fdb1c631020eccb2905f62e520ebc0f733dd06c60c480a2831f179c03a418386be16620b6c7272bc653dcafc415395ae475209ac00b001d047e29685e481bb13242cb40db8e6616342b189c8818f01e4c39405da1ea0a2cadb402d805a0092013cb5318561dfc0078153004e07ac02e80710e661da40539311074a4f3418b871301461a6c06e85630375029e3998199032a07ec00489f080e3017401381f1001e44a4038817503320654119816d01aa5a640468b4f169a40fc5a3407180ba009c0f581ed07ca003c5a98c2b0efe4c441d293cd01aa1c2c18b87130656028c34d86a301ba28e40dd8ddb0ed6277ccb2827b03f261e4bcc81b080bb2d4c01381ed018e063406a81d9001d009e5a983e7004e27dc0c693f3031e060c8da8134804f0f9c0f8800f1856009ca9483a52f5a46d40ba818500ba44a409a8233092e05b202ecc2b16a60e940c28033262e1a6c0ba95290efe1ccc4a0853d0bca037438781d70b3e06741988232804f0f9c17c81f1001e2d4c615877f0e160c5c38980a31ec6047cbd691b50ed207f42f280dd004e0db434d805d279a036c3b580a7046e01c458e8b3e81b7517c39b820d01b62e0211bc76b014e0b64743901a841b1a4ca2f981f0e6e42f406d849f16b907f66158b530efe06ec2b181230b6e36f208fcb530e261c2c1f381f1001e30ac9888313062205d408f81fd13be06ec4e495792dee08342db81b304de05b4119cb3d167e40fc59a420d801e0164bbe8b87167e5834251901a83fb5e04aa9820d020e0b640b981fc841b179408f85b71f5d07f6389870b0ee608ac16c83fd0ae5054e0f8800f16a630ac3bf87570ede1db43b1807907c20e3c1f1876902a60c5c05181bb0bca08ac01381fd2622067c17a41fd801e088c06e805d0e6e1b1a0ddc5e70a8101762f2805d06d9054e03c87630ede1d5c5a98c2b0efe54a41d293170fc61e0411187a105b21a6c48d85e50066037419881ba81bb03745c38b8516922cdc55386cd0ba21acc3a18d2281bb517c1ab805d33c6426c06d8b8116fe2cd45528b750d9a2ce41d9892e81b7036c06e8b4d167a2de45c493cf097a457c48740dd967216943f587c103f9036e5ca8b4f01de2dec06e8b39115d01761ab912901b6054c5ca8b4f01de2dec02e8b7282a708345a68b3d16e21d0c0a993ce841b0834598835d16d108369e3896b03fb1d0c5a240db97022dfc1a0896b16e9016600781f100b22e1406d890d0f4a) (q (ReplayFast.packedGroup 6 0x1843cc405584c2012e3ea89e8805b009c01583d7000e0f3cbae8045008e053c000839102ea06340cf802d1f5e015406f804b054e3f6cb4c8067037a38a47f140678422438c59a80ef167a2cac1b08369138e16943184055a19a3f4c71480fd11e60d9cb7290d2805b00b40034047894e4664be9819f2f06037c94592870bf60192022c027079e5d740158069034e011419c802d094d01160158027079e5d74034904d005f06dc81c802da78601f486d4007804e0f5c01583db079e06a40168963000e069c792802f20de41e46df833720c65a6482c402f86720cfc91b91e71b7e5a649094007804e00ac0d4802d079e4f440d9859f031a0e7c0ba8001000e00bc59a80ef166e4eac59e402f8366167c0d4818d000200bc5fc80af17b500be0d9859f035206340ba86c101c600043bf86db2b7a225c48687a5001e2504330402d805606a40c68175004e0f6c51183d700020e4401b802f005a1ce47b0806d0556012a017d04d231e46647a290cd067200ba016c02b03520854013402b87ba009e013802b031a0f8c2f38b53004e06346158185005606640ca802d0e9e29540dd80a7247a07b41f28067016e477cb6c807122ea09c2016c3e50002178c00481670eb24a6492792750dd64232015c027000200ac02a8b53031a30ac1f380e90eae533c3b6876f005a06ec2f18167235e4a6492791f922264b1c96580df04b6112416c908d067e052a015c02718560114aae83a32a365e0414d802b116a62641294045808a30ac013800101d25eb40c685e722ea005c05091af200e47e49e194cf2af25e0c02380d3029249d484692c704ba015a029c975130e0b1c4c64045a96e009e1d38b53004e320c06a8053008a03942f34045874e2d4c0138c8307ca03541c281ed279a1a6c1d2832b0e16028cab58299262200040d181a5114601141f68f2129c607e404d80530bd2477c29584250572158454784ab0f5642bc6849044808b009c06a83a716a6320c02981eb03da0f949e686ab074a1c7c05183f7008a044c2f385b5050101169e686ab16a6009c1d2871f01460fdc0f698ee804f4f34351869b074a0cac1d393110efe009c0d4975d01a2050403e87ba804f4f34abc824101a1001e55a8ab7157a2afc0828a9c80030ee40138083262255ac1d2832b0002001a016c2232f5a0f9a003c3b904ea00b402283b31f2a0504a66800681070004a61802700020ee404193c3299e0f9c12691b481070ee401380ff002d009e00083b901aa09d42ad8b53008a320c01380e9031a00b41d985e7012d009e00083b916a6320c06a8c2b074a4f34029832b0d46009ccb28ddb0bd1009e00082750ab601141dc9311005a0ecc5a98c8307ca0b4c013402ba99e4f0c003d1b507cd00069fa85e70002001c1d383b907ca52dc00b4001800e0c34185955d2a1e53ec195871f0e261c2c1dc8c2b074e0f8414a877f010606fc9e180850ee600049a197d7031207846c486790a6e18ea000c3a7052a020c615950f0a7206c41d393c3010a55e4a87871f000200ac34c862707ed00ae015830b307e543c38583e52aba678c0804001874e0c2c14a94710d8e1b7c0004083a7a257c2003c0832a1e0c5c1dc8c2b074e001caae8295031a003c05b83e701d212c4111876f2b06059c115859f033e3c7401283cb031e32c45878b190e5222bc49540b798560e9c14a80b7028a55740f684392dca0e9c0cb8199032a0a5411d818d071a45d406140b78fa62d8a041d3f50bcd001e9fa824707720e9c003808327a2094a003c0b7048e0ee49fa83a701d20aa4106808327a2179407581612aba543c00394fb07c22a0a041d3f50bce020a075c3b9048e0e9ca5b83e6816f0ee41d380e901320a5405b983f2c2a01fc6158b628107543c12393f5074e0834aae80eb099a0aa404194b5296e01fca7d8f1c8107543c1dc8247074e0614aae82ad052a003c00b82af2af205042588083046253ec80d40eb877230ac12393f5074e06140c4950f14b203ac38586d7041a067c0cd96210a1a50848c142af98260f2c6a3849f19b1091e9fa8246855b2fe41e58ba2848f0ee41f2955d074e07b40cb8439048e5b94154820d0bce3c72106d46704190aa601283cb165109d613a8c57078e2e52149c07907cd0566bc093c302b10a2ec0293f518e90a0689d88348383251c88081c105a9080614982010b325fba13ac3cd07962d32139c3ff0b6611ea137c5af03df1acc24f8a34839b32b42a68cb6807300e469f41c7893e1b3c43a889509225414ca940cf8d9618340be86b508ca128c067889d10da225474e992332de64f4372828505121994b5841c59e521ce40e081c51e150146aa593f12941005e028801680cf1d3c03385488007011c0018fbc837f1c2c29a418f95664d745824051838e01447ce81c52185044e0f7800e80a7073402940e98efe03a413481130ede1d840c783e7079e0e7cbae80f900ea0ea408f418f851e0f74b6c81970746091a089c0e904d2063c91e811307ba06fcb6c411381d2044c10ac3cf2985044e0748269013e0a3ca948c2b07ce1c4c03c838d096206ec089819f0455063e0748269031e0e7c0ca821484d30c2cbc0421587ce0e340cd8112831f03a4a8794c281f31d543b0870e81d309341eb83db03120634074923d11c2066c45a85e5042903a612683db031a0e7c1eb83dd0efe) (ReplayFast.packedGroup 6 0x1b8c4c5400d8ed601e400689d700124014254800d13ae16340c385b5099214ec2b5856d014a002c3be800901b60ba407c971904f63c9c0d985e918223dcc8a040db801a275c2c681870b6a1324052800b0efa03e4b789719065a17a4100400d801202941e89005001202941e88b6d00190356cd599fd1859034e07b96d0809f128c35a912d0b5a013c3a18c20800b179c00240cf8cba030a065c1af035a55e412140c38e622722057c1fd162d028e25c85bf0b422932050cb190b5e2bf204ec7130e3e1f742cd40938da21acc17d92650d4d01562e0805480ff528447d93311206225443684a30b621acc1de98fb140e54fc343868f327a13ac03f848081231dd425e874929aa523a03fc2631a9901ce23086cf0d661dd4c9189bd012607d202ac17d0b4a0cf41cd40218146008469a84651a8e329435a874f19b216f4c9380cf012222746ac8b950dbe071a01ac7350e660272010c4a91a8e00843a78079099e128c65286b5006a07ac0f683dd19b202845ca80550e6a012c62b88451f09015666c85cb03da07ac0f1807909461ad402a83c31a0e02bc30280c3115501561ee85b513fe1ccc9588475032a0434a3a829c806b351c010874f00f2133c02a803500e6055c2c3807f256249bc06d95791ea6269203fc3c307bd01ce01a8d470042015466c8461040e1d3c03c84cf0946329435a97c71a0e01cc39a84750cba1b94cd788db1aa641440a18d5922e22ca2039d7c71a0e166c2cf8cd908c2081c2dc80211a8e128c54a8a99194a1ad405780cb19ea0be4039807e8197336423088dd11b621a4438848128de02ac05c81d3016f0c2c0ea40af99b2118410386b5165203cc398905108ea356432e91711e9501fe3bd919f254a49a41dd83e7002a49040f281e70aa606dc0ed816f05061a42039cbf91a0e33642dc8d4709462a5454c8ca50d6a393c1d683e7018622ac30086050aaa154c0f380732af20404b108f2309c20ce411c81b722a101ce20181db064100d66a3802100aa081c66c85b90e9e32940ba858900e62fe418d8ca9172a00d439992b124de11d4098819b029a115c1a7867f0586393a01acd470946008403c8515152a2a6465283c31a0e471497481e503ce00d42a983db24b20d3c1d681da80e7351c251802100f2145402a820719b216e454a8a99065e002c1e18d07015e47142a980cd006a09841ed925880ab1d3c03c84cf09461ad402a98c1305a01cc29f85b52af21054be780cb00fe16741a7833917f21cd44e084751ab21974103941f0c8d01fe3ee8cd917f2172c19c92a8804300846a38ca50012078c2a584a30d6a158c66c82070786341c2308609115621b444a80d332b212044dc8cf507f219743198b2931a20aac00a40219a8e028c2b183c30ace15a43a784a30ede1d840108bf900fe15d42db96571dda28e4768407f80fe16e40108bf91a8e1d843b5876f0146158c68383c30e9e152c25184cf0846614c05b8d5301a60ffc44084e7095249e419c929c816f63043be84890c72150c10986991286147203fc0211a8e1d843b580a30ac6341c1e1874f0a96128c30088ab114e034c9da88cb1a6a1df426789d108464034c298633091218e403f8191131100866a387610ed6315c051856307861d3c2a584a3194a008405b95751652037414186012a9a229a05bc0a30ac6341c6a387610ed61dbc62b83c30ad2152c2518ca501aa2ca414180dd0c02229c9da9325119634d43be8769016e0c240ba84a9064103766a385cb19b1008668383c30a96128c6a9988f01a60ffc39585190042220445584e51ab234d430084b532e616e43ee98c103d1035619784a3053e55d41db8d5301a6210c1ff872b110222ac3e484e509ce182425d8c9e81a721b46a9930919b1030e43a886d2a9609dc9948b951aa602ac46940af9a8e0f0c62b80af016f128c65286011156229c4368875112a4c941de80c317a202dc18440c38d6a3364aa58cf5011e4ca205bc4a30d6a1a1c3478285051264f45c696b1090102be6a383c318ae32941de84a30d6a180445588a710da225499293ff2a7e5144343868f050664f45c68d4d0901028e62b8d470946348407380a30786341c2a688a90595028e6a38d2101ce315c65283bd0e920c7c0058bf90146152c06e8d350706649c08e857d11360cec41140a380162fe46a380e71a42315c09d8ca5077a1d242518a9515321ad405188251042209c44a93b5264a1e9c44499272d36181c2908d3503ce07942c6817506122334343993d0dca098c053c43d2e11028e0058bf901ce348462b813b194a0ef43a4831f06e2028c69a8383023a0cec2be40a38992002c2cb856b0e6616d43be8b6b1a42315c09d8ca52a9e08b4073876b01f21d54574842b0cb235642f4912081430f0475e825881371acc64d409781d25fca042c7330e9e0ad2041c3d70ee501c6abc901a80d3404423a4067805e1ba2032c4790355015e4f186e480ab12a42f7404b808e22ec1369345218a3e8a023c773041e472a022c03102d100be25198b0805b0f3c0134007aeba0552001c02b004e0f3c003975d00064134207802f1f19000e01383d7000e01141e7975d00560f6c0018f61231e05e4876914d033e5e0c931839300ca4982001c02707ae001c02283cf2eba00ac3bf8047029e09840168a050006012c89f400384c2037c02a800300ae))) (q (ReplayFast.packedGroup 6 0x19c03e80dd001e039407580e900ee425c614801500d615dc64680818d9a4e5c3c880e30bb62e82035c6cd21d21024083808903d608ac2cf85b5285201ac20f8790802b039403b9097001e03ac36686c5010207b418980b50862555c164904f047a0e8448687a5002a1c44057891d017a04ac2548ee4817b07b42bb93330a4a23d2057c3f7080e62bc2bb401581ca1b1418980b505920a4414686a92aae08f40f68077212e03a400780eb0d9a1cc452e81ff00663b5c21184cb285215dc00a999117a901de074800f01d6039487486b30e622cec05782f90626277c1f090511392197403b40af8e9e03a407290e90d8a1cc405e80af05921aa414682910dae3b5c1968a5d03d607b41f19165011102be07290e9016a02bc20484f7334a0222057c0e9167603ac072800f11ae02ba05ec0e916761d3c00780eb01ca43a4362873107a2645caab8217016a277c041866f2c1a02f4057d099003e02ba074c00f01d6039487486c50e6200b41478a2709f600ac01383db058a5ae410b80b501665d74019840509ee03a4a65871301e6277c82880f5197628b45be40f38efe188c07d40159fbe1acc2bb8015180226fc640827d15360544480401595720ebc3b28c3d1862005472e400d89920032075c0eb1a2a03cc6948be70e52665466340f381d634545f38c4301ca1b140078731212e331c2548f5f1a82106c07a8c93075e03cc951859f08660f0a07ac02d085e1b849c840eb81d60394362800f0e6203d4016842f13ee4e4407bc8d70dc103d6267877d0e9e2f9c6218c93075e03cc2cf83c303f62cec2548f5f101a0f6c94940f3875e1ca4359803d0f1a2e1c481955710da02ac85a8cc681d72f9c0728383000a34a4232872918861dd42bb84b90b6e235c6a0860d0e8e55bc4e1889b19261604016817500562542072c00f0d6603945f38b19076603ac0168b87002a1b4413f80f31a520e0cab88e9d120503ce00a89f70aee141c66340eb81ca2f9c58c800f19262cecb4d940119c50396075800f0d9a039499e80f30e522cecbe840f3956e4b345d640e581d6003c000802d2da224343d280e5156e2cdc13f82fb13662eda072d32b01ca24aa075c00f1886009407a8b9d01d6000401682b3169103ae0078c430d9a1bfc60040e58b3e253c26b400d801a165a06ec07d08b6003c06e8d3b17be019c84398d71572167c645894f06a101f6033800f026a15dc393807d1a76116cc7980dd9a7600041df8c8a80fb037459d807c81c731e41df8c2680fb0374007807d0d9a039c04f81350aee0e1c4e780e32a06414400188a51b8a14ac29398c101c9039e10c83251f45038e06e800f00fa04d42bb87271676038a072cb0718624b3464040dd80fa04d42bb8727070e003c39a877f00020c8c07180dbaa060394828407d80fa027c09a85770e4e0e1c00787351632037406d8d412a064144c0c82030562324c3bf832301cb14c400140db801e0e1c09a85770e4e037458c8c4301b60f6c0138c93063e634cc5f82b116362404101830f061a61f48e589df1a29036e00781350aee2c6436583870e4e037406d86651886299c53586b3047e00040168add06d6156cb4c8b870fa2233c11a87a921aa45f4473813914210376884802d047d036e39386b30dce4e8c46e859f0b521e9469498bf129e324a03ec09f026a15dc393800f0cde036c1b5823f03d604bc03e8b3b015e167c66540db8cde19d433b865d013e04d42bb8727070e003c359808903da036c1f383b901ba038e2d980ae81bb310c6a08b19047e00b44028b8681b70be433f823d00ee2e1c62199031a8101de03b87430e7e30f2057c6b312464f1461e409f870e0884aba90e906aa19d409780890b0a67ca033cd471a72027c033899d2aea635446b865d18822e144608d3e80cf2c5c6a380c91922003c36680af1a8e31043a180c9010e003c9cb8c910d9a2444033802f198a12a475e98d080cf027c0648c911a8e0a0c620800f0d9a238c0be8d270e86021c9cb890f283a244444a886d02ea1adc18f83dd00ce0aac17f80db005e1b9206dc77d026a15dc6a3800f0d9a0e1c39a832f14be298c32e80db1a2627241258165198a167c85a40dbaba20bdc9a340679a8e31043a1800f272e244444a86cd00cd032600780a59a8e000462087430191027e6a38c410e86003c366809f162e029400080c9805a4e5c5c2891105f609fc40581d105bd02966a38c91267a02ba04fccc50d8a1cc46208d47001e1b342f0957f122221d404f955703a2300a04fc89510da1b14055802f21490266998822e80cb1dd44fe40378276308200bc5a50d664e74251995532de05ec302997b03ca0482001c0110bca00440048aa12a76005c1eb83db006e000c7488eb51cf638cc6f8891904c206f46d3962129865e746c282cf027a0aac4c740038012005c1eb8011154254ec01b83db013e00242368a050eaa1d84314806d00ca02640cd819313a603a400140659f5e28140e281b302c60192036d8391ec209842368a05033e067451181c500da103c15582ba813f027c3b588df1cd5027ea61809f005a064c08b811501f1005ea9d8009064e005ca5b9004802300243be8011014a1f8407d40a580220034999800905461dac2f488df064e0f6c7354011801a4ccc0c580c92f2a003499980090ed614ec2f48011117a38341ed8f6120ea) (q (ReplayFast.packedGroup 6 0x75200ac729000a528447d9303002a2604bc8802d17f5005600282cf0e5230540168c67075e01fc00740118e5200140088015003600fc57780ad0d7e528448287a70056009c1ed800729ea003c385871313c63d7c27584f30c01001e00294a1120621b435f80ad0bce32fc070807508ca65fc055800719722d04241403f802a1ca4028800480371ca400282250b62528446c890332d6319a00ac0110e5200145a78b67063200541128acd0c9a0ebc439801b2802241ca50401b872a0e5c3439187036e51ba00ac95b12be1ca400280ad0d7e5284a7884991206241443688950f4e4ca4cac860501b211040f2800f23aa114467a40118e52001400894df2b9100460028011079a537cade401197e62d0a002c00f003600146488c93007e004416393b90a89001600080110086351c620820d0d9a66ac4878015000a2c5a00ac043014900166a38c410e8600b45c2803f0022517c00a809717ca4eb403d8577097a00146894043805a00fc00880150c161c940218c43170e1b44056805d1632025c0208be7063202440028d1480bb00fc232801504fe0192021c4fb007f003c008801b190200ac61880151a4e1c94694861b1246167ca1080850073000c115401b801e005400880391a4e1c9400d8d29077e635ca108ab9026a2f5201cc0110072351c00a817d22ea543201cc0390aee00fc00a8725003604d41df8011001e2ae406b98d6807f00e42bb801b026a1d0c008945f002a182c5318a5f17ca003c35899ef0d9a2444487807b097a13142618e9d05120a1c3ce885d112a21d400a8011198a519c01781cf127200fc3338420807356a400d8d470e860e44043801128be12e418f80150e56182c476890f321a331200dcc410022310c61893b91819004600a801b008600e402e86bd002231046218c27134e1d0408489368023005401c805d0416010c00d80670aee004468a8d1301325f52008c0670aee005401c805d0416006c141801107220cbc99e872d0c161d2425b8279188a351a033c01b00ba0a0c008839100720cbc99e831b002a1cb426485b50e66145c41c93fe80bb004400d839100720cbc99e80150e5a2c5c58c9693004900e6008804300360e4400a80390aee003c033805d1632009456c80d315fd019e00780390aee010c00d80151a8e344c0eb8c4080bb003c00a80390aee1cac008804300360e4430d83b100ba310c613909d0e8223ec981808080bb006c1d88015007215dc395804300ba095491f405d920262fa01cc0110086006c1c88135267a2e745f38bcf156e14245db401180ce003c021801b0722004459d805d0d26002c1c385770e6a005430d80690cba011c8e5981f040667c401c4069802a4e24ce2806a80bb019c02e807703463d0c034407780ba167c00d83911676010c0338335001e004400a800b0aee0ffc39583870c3601dc101991706aa472c1e882d92d4a0d8a03bc0150d621894736806b9162351ca3493030d9a0352034c05d0086019c1c389cf12fa06642f4859c80bb010c007801100ce002c1c389cf12fa238439a801b07221df411581eb03da0f94025892707ba017401984d52fda022c10d848f021620d4c394067801e010c006857700d60054021800d0aee1cac00f8015008600342bb83ff00ce1a3c03580150d62010c00d98af11f64c0c03497e900ee636c530407797ce2d545e7406980d6010c00d83af0a3601a2033c043001a0054358801b0aee01ac9d298af1cda240c101886d090602ac161830b00cd01ae021801b002a182c6a38d1317ca1b342894069b15e0ebc47d8bb917cd019e00a86b1198a331c5db82bd16bd010e0338577002a010c6a38cc7274a003a021c0670aee01a4021801b07221d0c0358cc5002a0ffc35d860b144a11844889925288221b45c295e90616003c10198931ce901ae2bb801516761cac00f98d7001d01a600a80670aee310400793a51819010e00d83911676019c2bb801500d201ac0578077134e2e740128043319501de00d80670aee0e44034806b267a00543958076815f00545f38b1904160264b4d407787225a4c11f406b802a01a435c801b07222cec03385770e561d3c267877b0c36182c39a800f070e1f744e889cf062e08fcc6980250e865b444918911121e167ca2088ed0b36165426d8175031616e4310825734121974122811880d3019c3a78577099e006c3bd80151a8e310458b828300d2003c3ee86cd11c605d42cd802f0b3e20bc6624069962e351c52f8a63003600545f288292afe3312033c4cf00360e443be80150c3616d43a789410ac61ccc8f6968500d1006e033800f002a27dc2bb83ff031a265c2dc894f0b3e0004035801b15ba080c73680c9162d006e00a83ff0c36006ccce8911121a51043d298af17ca4c6c58b406b804e0f6c015801513ee15dc1ff818d132e253c2c3802d0efa186cc348a2729ea1c2c389806b00ee11d4c478535302662d47c14077944e0a3cb3796a5046602ccb1084fd1f065bec092406ba9ea1c4c3858a2730d20634008814714da11d416196a52eba3e0a033c00f1802324c00a8c9100ce67c42bb85b50bda2444a208e3f07f249bc2b1800280cf3004033831919261d0c00a8c910e4a186c59d89230bda5f442cf801f121e0cdc399941d06e2574409b8c790e9e158c57a4067802a32445d6800f026a15dc9d28c5c802b) (ReplayFast.packedGroup 6 0x5dc6a6872319f611fc22896290c3e05741a24079853e004c002803713aa244444a969d0cba40f40f18079000a00dc4ea8911112a5a74366993d04c6128c35a89130f4e21d443685cd03ca079c1808813010e39e424596b6810f27b44f78cad14ea527203cc005006e275448888950d9a64f417c80131c0101260028049159a128c1278c6480931ad40248731000a00dc4ea89130f4e244444a801318ca0d1c278865d0186158c1284049800a00dc4ea8911112a325c35880492376654c63240498e9e001401b89d51222173436f893b18c9004e0098037800249ea009c38706ee001402c89d5121e50740098511006e2f6c11b8319186d00de00985110e8200144ea890f283a0e1c1bb800d234600dc61095d71791004e0098079070e00142e680590d9a2c3403283d7004d004e02c801300f232f2009c059002601e461b4013800a127c009824f00b201e45bf40138e860a7c00289d5121e5074488889510ea0ddc2e686cd059e00b4b4e96b7327a1274027826306020124407801306e502165dd98cb15d9016602c84fb010a021c6324059800a1194000808509f6028c656800113aa244444a80270e6601643a780818ac63f84041405980b20004456886f13aa244401383db005613ec2b886cd0eee179401c8e1b0b3e515c58186b509461204055807480b30004051802b005a13ec3668b7100b202042cf8038810b13ec2338005093e230c042808b005a000402c80a316e1022e0028467010e02142b885e709f617640458c731296105449c85a310ea2922045c00508ce13ec93d80a2810f2e3c0024085800a127c23388c309f61b342d180818222515c63e802d16f101ee61c8b810ca62f7203bcb0505f62dea039c001135501ae5d98ba52ab62afa034c6b331720f0455f95d5177901965ed8b51190d013e24d824f08c2178435a886d10ea225424084930dd202fcc9d4049803e167c02481fb0b3e007c00285a30b620124027800d001d013e61b81fb3235012600285b10b46007c09b8131009207b41f281950342413c16197c7186e646c2638563134a27fcbda821c809312a400285b10b46007c09b859f009217bc27f81c103365ec461b8bd7323501262f3801f025604dc022859f0bd201241858065016e013c0cd97c732ae2522032c30b0efa0114b1082c32e322502027c30b016e066cbe381832c9501262cf83d116da032c12194c306b1007e02780450b3e0014a10801f078616b42e6848d184201243a18065228e32b40e4845f093221da027c06900d60126002825107860f142e6801f14160b3c024829f1842003c09c93cf09461ad40278207195a2444124887504c612740538938806f00dc66f406982ea01a4035c5ad000901a60228065800a007c1288b71179228ec6564063994a16bc63a4045808a04d4a1040458b3e0114007838711c225bc2f48129070e25f4002873513a2133cabc9147069a022c25497ed09460f6c13481f2808b003c2cf8065008a25bc2dc800500c661a41c38ccf30e6197489686b5094616b4246824880cb01144b780630a66055c8a385e9128614ac2b3804d013e104a031c133008a25bc0fd85e88087003c00285cd005a1acc366804300c6002c02e818110da225403298d506165a74c9e826300d22fcc99486ef00e631b2034c00b00d232ac3928923181501a625185cd030221b42b284b3078a317a032c5cd005a01945698ae3078a1592032c5cd03022254359802d059e127c8ea8cf500ca15941e5802480cb1b342e68ad5124a24841e284d31e9e07940f38c4680c700142d8800500c6291448987a7121a1e94488889510ea21b44b083c5007e010c03486b30f0a1c8c0328ab5155e2ac400683470e9e158c24240658d9a00142e682cf06163fccc32969d327a006c302860104c6259c0f281e708925c22031c005007e01a4359802d174e33fc03285b100c63f82034c5cd005a15941e583c5172d010e36686b3000a1734016829f0dfe010c03495e30aca16bc4b58903120a0f2c44a87a701e200b439a838717f613c45ff40698086001436686ff0d661734016803f161201740c0886d112a33d4033c2ab216901965d58ba90efa00344a08563018d01762d880048087001436686ff0b9a00b401f804304fa1cfc2d88d2c80871b3437f85cd005a1b7c3a6805d1222243c486891310ea2254a0e87a50f4e57b43c38b090e461bb4379849f23aa1974c0f94fd045a105424a804307960dbc1ba8377037a663c3b9404380862e5a02ec6cd0dfe173401695c9333227549f086ed0f0e240c43a88950d9a17340328b970b5e010e0058bfc807f001401f805d265623ec98189050f4e240c43a83b30d82010a032cbfb17fe07bc24f91d50386125432e84152d59010e016804280bb00b401f872900ba319cc978c1480bb001401f932b12061b042e588fb266221b41d985b109324ca48c39a4108c24cac48186c1112a21d447d802d07661dd400789390d9e40bc9ed84150cba0a845a586d504f9010e2d887290b9a2604bf1952517f500fe0028015005a00fc2e58729065e16c435f8bf31c9e2b843c6890310ea010ca378687251a2982021c5cb0086070c8c340438b621ca435f878d11f64cc42e594c5036e461a01fcad313022bba00ac6bf000a16c4394832f0616003cc78890310da21d400a801ba652172c60180ab0172)))) (q (q (ReplayFast.packedGroup 6 0x2d6c26e992708ca5434343889d149e1b145f6401b80262ecc002805d0d66012459f830b00a646a43c2890310da21d400d8bbc80a7133c3be874f0e6616d42b191bf0846540423a96451019012602986ef04b22ef2003c0170e9e0014009802d004e001c59f86d100922f744fb91a900a701445de404989461acc00985c132aa24a4d09854b1796237439986e50cba020a003c00509460004016801700ba007400987291256240c48088fb120a21b4a0e93d70f4e3964024800712be07c45a78b810c02181418c939d1196525c0ad997b03ce06d4af0837906e1001e002802707b600ac016801300a2001a024c29f099e0634217859d005f16e40084017800a017400e829f0d66004c5e98a2f1466000c394892b120623ec482886d112a4f5c3d3802f18fe00b40b3802716f61b4425184eb0dd2197413180171a1e05c4a7a402f8e5200740098c2f000a017435983af007a01fa00ec05d0a220074022802f0d6600143c289050f4e2404a0e890310da002c1978013094639642e38beb0c02181450b8c751846153c0f3831f300a553c27c95d0808b48f4bf9800305b1010e4f1993c803b0014021801d005e144435980130f0a240448288870f4e000c022802b0072128c2db8beb29ea2dcc38587130da214a423a4045808a08941e8854d059669ec94a4045979631d4611803d16e5010e00e802f000a00b416780130946528448287a717d62f2c63a8c23075e01fa00ec02f0a221acc0098005001a1e1447d93d72606010c167802d003a2354d0683af00fe30e2021c02f0d6614440028785120a1e9c47d930327ae00340218167144e000c2f28147094600ac013822b0c020f6c1eb855100ea5d7403640438a22001400686b30026235403d9a0c806f01ec644401d89b21444002800d11aa0072017c72500261ca4393801f23521444017800d17b900be00287250e4e007c394801323522fb436286f10d6616ecd0984a311aa237494d889d015621b4aab963b167e0fe436896b53289007e009800b013e33f200ec0130abe2f72009c6cd00b20014009802f003a0a7c2d88037003e1d044b5999b0b8a1f041a08911121e244c37886f300162254a0e88870f4e15644b884a311f25a74c9e860101be2e6c2a8854f05ee11441e495d0803f00dc00280130b6200bc00f86b300b22f3400583411a7a1c9c47d8c25260667bcc6b800118ed00de00280130b6200bc00f80590e5224ac3e088fb260600dc0008a4518ed00de0098729000a16c43e0802f003e0164c6b8c24803b00bc009800500b21b342e6801d0aca27541a0890d00161e940218795006e40b437f8ab48087001400e89d5121a1e94488889500b200bc2e680130aca0d04005801f0d9a00b40158ed90072167c495993f156900de002801d13aa24343d28059005e173400985650682002c3ca902d17550076022801c805f004c0178043003900be02480050946004c2d886cd005e00dc009800511ba236c3d2930329421bb49cb4049800a128c00985b1003e1acc36683b90b9a275426985651e9e0604124890f121a078c0f281e7089221b444a941d110e1e9472c993d0072528449582630b6a1bc437686f300925784132805b2ba2302a024c55913f1007e00980050e9e007c1dc80492da2244448688950f4a16c4251969d2942197439180830a9617347a7404f8bce2f5a024c01f07721d3c009800500b217344ea85651222225402483410e660202024c01f0026012402183d08093133c00f83b9000a275448687a5002617342b2894f031a27dc43e859f12562e6200fc511003e011400284a3002616c435980590d9a173400e84d303023d3c12489d50aca07940f3886d112a11242ae890d06823964c9e88910f4a002c13193e91256014a00fc0130086007a022c0430025007e00286cd003a27544888895003e00de14982f93279007e00284a303c6001400e80130d9a16c4269401d879a01ca009c0050946007c02c8013161a1adc00e8d0d0006001401b89d512261e9c48888950b9a1b3437482fb16fe00b4032800b068215340224013853e007402c801f1a1a290c51f8003000a00dc4ea89130fb61e9c487941d1222225400985cd0d9a128cb4e993d2346011432e844904c60d042a8800b0e662f6c3b98c370e9a0c649f5991b1a5e264453881df03ce5c22022c6070c02078c292402f83c6134a00fc005006e275448888951fc2001400e85e9000600dc4ea8911112a21b42e686cd095200bcc9e92c325d60be41ee907f0456167c2da81cd00ce013a00ec005006e275448888950026173400e802d0056007c267894f031a21f42cf816b005e59bc2548f4f2d3a152c32e80c330e653d4c00822900e23aba00fc01d005a001402c8b7f0946093c65e401d80921d3c002803713aa244444a887510da004c2e686cd0d6a128cb4e993d0cba40f400f84a9008a167ca1099370b5a133c5a88283195a2f244d7879308c25adc3ee8eef055611fc20a859b07f20072022c013000a00dc4ea8911112a5a7432e903d09462434992886d0b9a1b347a7854b1392030c39a8085009e1ff45a8805e803f0a7c0098005006e275448888952d3a197481e86cd327a098c25186b50092144448987db0f4e243c40d887510da173403c86050c0e01142d6801f0a9611245078a0b179232b40ee89c901860c6caa58461093a) (q (ReplayFast.packedGroup 6 0x7e004800700262aac3578ae0803300240098225000a001c00c8abf0142006c39a801e8033004c00c91a9176664bc5d240198012004c11280050e6a00640318c7518120a9463f801f802a274200cc73500120f440098225000e0ec400c89d1062e634c4e291670b3e48ec04e83e5236a056200cc3b100120f440098225000a000c94a80190b5e17e40498b72803300140098023138a153418f8c2e8023002400386b3002600dc0148c88801b00140048013004e0f6c0068019003e00940088b8118720d042a38bdd05f60a9492287051a1d004600280090026253c2cf84a3117e2cfc3828010804b007c00c8005000e004c5878abf00361c144a7401f8012001c009801f161e06340178996803f00348168903112a006401383d7000a00243598013003e253c0c6859f132e16e425188bf19f22dcc2a5854d189e2dec5c580cf00ad007e006902d1206225440588010032009c1ed802b0002001400480131702291c5258c390a8e0bec22699710d2a5f7c75088bf230a097c05d81e530290066006802707b600ac0028009000e004c4fb8b81161e0bec2f3813e801b001c009800d001627dc58783b317b900360028013001a006c1d98019002230e41a082a51a1d006e0038013004a2c141528afc80230014251818d005600e42cf802707b600240038013066a48f4abb811b0022459c8398205080500460028009000e004caf1816d120601dc008401980262f4c5e582a51749003601383d7000a002400380130e9e003400c84cf0ece46a40778051177a0ecc57740198012001c0098b81161e0d042a386d105f60ecc39393a317ba1974104400d804e0f6c015877f000a0024003801300c200345c08b0f0a8e0bec1d98bdd0e0a1d14277400d8a961d3c01383db0056001400480070026133c4a7818d0ece167c2548f5f235203bc579840305f62bba004c4a9000a00b400380130032393c35985b10f1624143d388fb2662128c00f80030012467c31a85e5001a0d3c00d915917d606e45828c7f2d362f4a00fc01f000a158c004802d000e004c00c8e4f006216d425491a08063007c027801f000e00b400980191c9e00240028031207a19743599579021e5df42cf83f90f16128c481886d112a11ec34286e480630f5c2f38bd7299e0d0a00fc013003246a401680071c9e67b447d9331007e01aa00dce4f15fa31d4d208bca801300b400380130032393c0f180050012006c01f8bbd04de2f2a00dc02d000e004c00c8e4f07c607b40f58733207a158c263865d32220fe441a8b770cee00fc5f64009805a001c00980191c9e00141ee83e307ca078c35980090036003429d85e52532491c93692ad003e00ec58f87c2803f09840ae8005000e004c02a83bd1a1e2c3c5258a470a9e0bfc9ba401b805a001c00980191c9e00140f1801b0b5e272c0f78cb88037004c00c91a9005a001c57e8c75325e308a00cc01300160f0c1c3802d000e00641ed83e5061a006c0018335003e333c47f817330e619d433f401f866a000c002800b000e004c08d82d9003e67347ca401d8bca094ccd1834280370014005802d000e004c00d8afd18ea0d241a0828b0045006e39a838700320c3c18689df1392197417c80052bc6240c44a84f4803300140168007002600741dc80232bc61c9c48188950032006c01e8c1515de64bc633401b803600141c38735000e000c00f8047023622cc136866f11fd00a60098463161d006e018802900350066002802d003a0ee401195e3120622543938013003200f4633802d003a0ee40118727000a578c4818895003200f40038013182a64bc577401580461c9c00295e31206225401e800700260c5c00a89c515dd00f600283870e6a054c5794019805a00741dc8023000a001c00c811b003d008e005800700262bf4611806f18e9007e003801302da1c9c5828c7f325e30ba00cc387066a000c4e7800b06aa333c78f871f064a61cc1ee88ff003219bc33a8039024e05cc044801f0b32008c019965507ed008e1c38039066a0014058829701526954580806c803f02240628431006601342db401d870e1cd4016800700260f9c00e884500460d546678713064a007c00187731e3e679c33a858e803f004c003802d070e0f9c00e8845004643d40f681eb02be007a011c1a3032a023460480250762457494b81cb2209007e1c38735199e1c7c00f89c91e3e2c8c4d2401f999e0c5c1c3835504060014005802d000e004c2a589df043e007c392997d15e6197c669401f91de33f422d995d193100761c383e703da07ac39a801d003e0d5413389df0095007e1c383e7032a068c0d08005070e0b3c25184a9254e4964940916d011e3de200ec3870e6a000c025401b870e273c4b4803303ee3e8a00bcbbd18ce62e45b340158026319a003c005003a1acc00980070e6a002c1c3809f002a005c00f8caf0e4a1b3c2e594f115ae13aa00bc007013e001402e829f0d66004caf18727120621b443a88951cb2005c53c8ccd0d9e172ca78805102fe33d424e85550aa6114200bc0052bc6240c43680131ebe017435987750c160ffc259827308fa0be4347868508dd00560098ce11a364e9465c4011912a010a003c05d0d66004c0038017000a0a7c00a80110b960b44633803d16cd005e00980071526005c002805d174a2ecc076801b17ba1704011817d167e) (ReplayFast.packedGroup 4 0x480c9bc819d292a41ca006c0090026001c016877f0e62048c00681d9005a1dfc29a802700560044bae8cef092e06a2008c77f20e63d840c6839f023d00363b58009005a1dfc398828f01ee3e22004c013000e00b45ca802707b60024594827f03b227dc69a86d1000a083411340098e6243a4b5c8409144e0a3c05980b530a20224083853d006604c42854007802200340048013000e2cfc394800529262d9a003c00705f609fc368800d000a1704113400780220034004800700262aac55f8729000a09ac57740118022003400285a5070e002c0048007002600541ed83d1012a279438289932af25a640ba809b22ce1f346114015802e004400680050b4a0e1c00480070026009c1f38225236a30d401187d1002a026c7d1817520d2034200bc00d000a17042d283870012001c00983e50056211411283d10046026c287817d100e2b843fc8acd025a65c2008c005001600342b8800900260cd42f2801b069200440f1802b084e08941e8858b18fd0046002800d0ae22d942f28335070e273c0048011004e0072008c003070e0cd47f2803907b60f440368323300100360028009000e004c00682250022005c00c800b17662afc59f9265100e01a200bc0090026089400386b3065e1ca472799ed120623ec44a9331003e5a6c3fc8cf5002d))) (q (ReplayFast.packedGroup 3 0x560a006c007002600840048d350e9e000430d8d070082009c3b38705041a0f6c1f88102801300040038013004200b40c689f7132e2e540568d070b72336406083ff0471000600380130042001c0098d530e622a6454a877f005a000462b8b9500120cbc1c3809f00fa039c191802716520764cf480db07b609fc0158d5905ba08d4331866523fe03348be400980120f6c01340098026001c0168b95000a00240ec96b9015602b435a85a719b10026002800d0012001c0098bf9005a2e5462b8731004e00ac1eb90511ab208d400893931d7e633ccb293bb1b16272416c4011a40247fc8be9205067217ec2ff905b240e) (q (ReplayFast.packedGroup 2 0x45fc800d1a6a00444a789f718ae167c68380050e920c6425184b70a9a53bc34687008023004c0038020801b001c0098bf900021cb40048d210c16315c00283191ad50026006800509460004003801300162fe43968009070600843bf89410ac634d423280350e9e009c041865d2cce0fe4a3595790bce) (ReplayFast.packedGroup 1 0x3c00980070042001c00980091a4200040058d07000a15341c389cf005a0114013814703b2000c20590ee8003001c00980091a42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37931 : (runProg 6 (evenMask 217) (s37931,get4 s37931 0) p37931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h64 h78 h91 h94 h96 h102 h103 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s37931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7003,(R u1 Z5 1)⟩,⟨Z859,(R Z4563 u112 112),(R Z7568 u94 94),Z859⟩,⟨Z1736,(R (R Z5424 u91 91) u112 112),Z1736,Z1736⟩,⟨(R Z2475 u64 64),(R Z6256 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3712,(R Z7134 u94 94),(R u68 Z170 68)⟩,⟨(R u53 Z1030 53),(R Z4706 u127 127),Z7719,(R u53 Z1030 53)⟩,⟨(R u38 Z1948 38),(R Z5559 u112 112),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2725 53),(R Z6494 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3876,Z7246,(R u1 Z395 1)⟩,⟨(R Z1203 u32 32),Z5159,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2179,(R Z5782 u127 127),Z2179,Z2179⟩,⟨(R u57 Z2929 57),Z6692,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z619,Z4296,Z7420,Z619⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5291 u127 127),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2320,Z6014,Z2320,Z2320⟩,⟨Z3177,Z6884,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,Z7032,(R u65 Z25 65)⟩,⟨Z908,(R Z4594 u112 112),Z7602,Z908⟩,⟨Z1789,(R (R Z5471 u91 91) u126 126),Z1789,Z1789⟩,⟨Z2581,(R Z6309 u94 94),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3741,Z7168,(R u65 Z213 65)⟩,⟨Z1079,Z5059,(R Z7746 u94 94),Z1079⟩,⟨(R u38 Z2042 38),(R (R Z5582 u120 120) u126 126),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2744 117),(R Z6542 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4149,Z7275,(R Z462 u14 14)⟩,⟨(R u57 Z1251 57),(R Z5183 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2214,(R (R Z5816 u126 126) u127 127),Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z6740,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4340 u91 91),(R Z7448 u94 94),(R u78 Z689 78)⟩,⟨Z1487,(R (R Z5323 u91 91) u120 120),Z1487,Z1487⟩,⟨Z2349,Z6078,Z2349,Z2349⟩,⟨Z3323,Z6910,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3599,(R Z7072 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z944,(R Z4642 u126 126),(R Z7646 u94 94),Z944⟩,⟨(R u4 Z1833 4),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2620,Z6370,Z2620,Z2620⟩⟩,⟨⟨(R u15 Z301 15),Z3787,(R Z7192 u94 94),(R u15 Z301 15)⟩,⟨Z1121,(R Z5088 u91 91),Z7783,Z1121⟩,⟨(R u57 Z2099 57),(R (R Z5733 u103 103) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2762 53),Z6582,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4194 u91 91),Z7305,(R (R Z540 u79 79) u91 91)⟩,⟨Z1307,(R Z5208 u91 91),Z1307,Z1307⟩,⟨Z2237,(R (R Z5846 u112 112) u127 127),Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z6787,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4384,Z7472,(R u15 Z712 15)⟩,⟨(R u15 Z1567 15),(R Z5375 u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2405 15),Z6146,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3378,Z6933,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,Z7101,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R (R Z4666 u112 112) u126 126),Z7679,(R u4 Z987 4)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5537 u103 103),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2669,Z6434,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z352 4),Z3829,Z7223,(R u4 Z352 4)⟩,⟨Z1160,(R Z5114 u127 127),Z7824,Z1160⟩,⟨Z2151,(R Z5760 u127 127),Z2151,Z2151⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6646,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4252 u127 127),Z7362,(R u68 Z577 68)⟩,⟨Z1343,(R Z5262 u103 103),Z1343,Z1343⟩,⟨(R Z2268 u60 60),Z5954,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6833,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4530 u103 103),Z7510,(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5398 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u15 Z2421 15),Z6202,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3470,Z6967,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,Z7007,(R u1 Z12 1)⟩,⟨Z879,(R Z4574 u120 120),Z7575,Z879⟩,⟨Z1752,(R (R Z5430 u91 91) u127 127),Z1752,Z1752⟩,⟨(R Z2480 u64 64),Z6272,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3722,Z7140,(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),(R (R Z4715 u120 120) u126 126),Z7725,(R u53 Z1043 53)⟩,⟨Z1984,(R Z5565 u127 127),Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6510,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R Z7255 u94 94),(R u65 Z418 65)⟩,⟨(R Z1208 u32 32),Z5166,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2185,(R Z5789 u112 112),Z2185,Z2185⟩,⟨(R u121 Z2933 121),Z6713,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4309 u127 127),Z7428,(R u78 Z633 78)⟩,⟨(R u124 Z1435 124),(R Z5301 u126 126),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2325,Z6034,Z2325,Z2325⟩,⟨(R Z3181 u64 64),Z6895,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7042,(R u65 Z29 65)⟩,⟨Z915,(R Z4606 u120 120),Z7616,Z915⟩,⟨Z1805,(R Z5476 u91 91),Z1805,Z1805⟩,⟨Z2599,Z6322,Z2599,Z2599⟩⟩,⟨⟨Z225,Z3760,Z7177,Z225⟩,⟨Z1088,(R Z5069 u120 120),(R Z7756 u94 94),Z1088⟩,⟨(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R Z5710 u103 103) u112 112),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u102 102) u103 103) u112 112) u120 120)⟩,⟨(R u117 Z2750 117),(R Z6550 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4154,Z7284,(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R (R Z5192 u126 126) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R (R Z5822 u112 112) u127 127),Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6749,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4344 u91 91) u112 112),Z7455,(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5330,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2354,Z6094,Z2354,Z2354⟩,⟨Z3339,Z6914,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,Z7077,(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R Z4646 u127 127),(R Z7650 u94 94),Z966⟩,⟨(R u4 Z1838 4),(R (R Z5497 u91 91) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,Z6386,Z2635,Z2635⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3794,Z7197,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1126 u94 94),(R Z5094 u91 91),Z7791,(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5738 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2806,Z6594,Z2806,Z2806⟩⟩,⟨⟨Z546,(R Z4212 u103 103),Z7334,Z546⟩,⟨Z1316,(R (R Z5215 u91 91) u112 112),Z1316,Z1316⟩,⟨Z2241,(R Z5853 u120 120),Z2241,Z2241⟩,⟨(R u57 Z3015 57),Z6798,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4402,Z7477,(R u15 Z716 15)⟩,⟨Z1571,(R Z5380 u126 126),Z1571,Z1571⟩,⟨Z2409,Z6160,Z2409,Z2409⟩,⟨Z3415,Z6937,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3672,(R Z7108 u94 94),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R (R Z4670 u112 112) u127 127),(R Z7691 u94 94),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z5543,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2689,(R Z6453 u94 94),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R Z7228 u94 94),(R u68 Z366 68)⟩,⟨Z1172,(R Z5142 u103 103),Z7833,Z1172⟩,⟨Z2159,(R Z5764 u120 120),Z2159,Z2159⟩,⟨(R Z2883 u64 64),Z6658,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4272 u103 103),Z7367,(R u68 Z586 68)⟩,⟨Z1350,Z5268,Z1350,Z1350⟩,⟨(R u124 Z2278 124),Z5970,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3094 124),(R Z6842 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4538 u103 103) u120 120),Z7520,(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),Z5403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z6214,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,⟨Z3483,Z6976,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7016,(R u1 Z16 1)⟩,⟨Z892,(R Z4584 u126 126),Z7584,Z892⟩,⟨(R Z1763 u102 102),(R (R (R Z5460 u91 91) u103 103) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6280,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3729,Z7149,(R u1 Z181 1)⟩,⟨(R u117 Z1059 117),(R (R Z4719 u120 120) u127 127),(R Z7733 u94 94),(R u117 Z1059 117)⟩,⟨Z1998,(R (R Z5570 u112 112) u126 126),Z1998,Z1998⟩,⟨(R u53 Z2736 53),Z6524,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,Z7261,(R u65 Z427 65)⟩,⟨(R u96 Z1219 96),(R Z5172 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,(R (R Z5798 u112 112) u120 120),Z2189,Z2189⟩,⟨(R u121 Z2937 121),Z6719,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z645,(R Z4314 u91 91),Z7435,Z645⟩,⟨Z1447,(R (R Z5308 u120 120) u126 126),Z1447,Z1447⟩,⟨Z2334,Z6050,Z2334,Z2334⟩,⟨(R Z3232 u64 64),Z6901,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7049,(R u65 Z33 65)⟩,⟨Z922,(R Z4618 u127 127),(R Z7633 u94 94),Z922⟩,⟨(R Z1816 u103 103),(R (R Z5481 u91 91) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2605,Z6338,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z256 78),Z3775,Z7182,(R u78 Z256 78)⟩,⟨Z1098,Z5078,(R Z7764 u94 94),Z1098⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5717 u103 103),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u53 Z2754 53),(R Z6557 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4163 u112 112),Z7295,(R u78 Z479 78)⟩,⟨Z1293,Z5198,Z1293,Z1293⟩,⟨Z2223,(R (R Z5833 u120 120) u126 126),Z2223,Z2223⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6755,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4355 u91 91) u120 120),Z7459,(R (R u78 Z703 78) u94 94)⟩,⟨Z1509,(R Z5336 u120 120),Z1509,Z1509⟩,⟨(R u38 Z2362 38),Z6118,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,Z7083,(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R Z4652 u112 112),Z7663,Z970⟩,⟨(R u68 Z1854 68),(R (R Z5502 u91 91) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z6406,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3801,Z7211,(R u4 Z335 4)⟩,⟨Z1132,(R (R Z5101 u91 91) u127 127),Z7803,Z1132⟩,⟨(R u121 Z2123 121),(R (R Z5745 u103 103) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),Z6614,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4230,Z7347,(R u4 Z555 4)⟩,⟨Z1330,Z5225,Z1330,Z1330⟩,⟨Z2249,(R (R Z5859 u120 120) u127 127),Z2249,Z2249⟩,⟨(R u121 Z3039 121),Z6815,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4514 u103 103),Z7483,(R u15 Z720 15)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5386 u120 120),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨Z2413,Z6178,Z2413,Z2413⟩,⟨Z3422,Z6942,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3680,Z7119,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z4678 u120 120),Z7699,(R u68 Z1010 68)⟩,⟨(R u38 Z1935 38),(R Z5547 u120 120),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u124 Z2700 124),Z6466,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,Z7234,(R u68 Z373 68)⟩,⟨Z1178,Z5148,Z7840,Z1178⟩,⟨Z2164,(R Z5769 u112 112),Z2164,Z2164⟩,⟨(R u57 Z2917 57),Z6662,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4281,Z7389,(R u68 Z592 68)⟩,⟨Z1364,(R Z5275 u126 126),Z1364,Z1364⟩,⟨Z2295,Z5986,Z2295,Z2295⟩,⟨(R u124 Z3098 124),Z6857,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4548 u103 103) u126 126),(R Z7527 u94 94),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5410 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2458,Z6224,Z2458,Z2458⟩,⟨Z3493,Z6983,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7023,(R u65 Z21 65)⟩,⟨Z899,(R Z4588 u127 127),(R Z7594 u94 94),Z899⟩,⟨Z1773,(R (R Z5466 u91 91) u112 112),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3735,Z7160,(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),(R (R Z4731 u126 126) u127 127),(R Z7738 u94 94),(R u117 Z1067 117)⟩,⟨(R u38 Z2032 38),(R Z5576 u127 127),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2740 117),(R Z6536 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,Z4127,Z7268,Z436⟩,⟨(R u57 Z1239 57),(R (R Z5177 u112 112) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z5803 u120 120),Z2198,Z2198⟩,⟨(R u121 Z2941 121),Z6728,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4330 u91 91),Z7441,(R u78 Z682 78)⟩,⟨Z1471,(R Z5317 u91 91),Z1471,Z1471⟩,⟨Z2345,(R Z6062 u94 94),Z2345,Z2345⟩,⟨Z3237,Z6906,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,Z7065,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4624 u112 112),Z7641,Z940⟩,⟨(R u4 Z1825 4),(R (R Z5487 u91 91) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,Z6354,Z2610,Z2610⟩⟩,⟨⟨Z281,Z3782,Z7186,Z281⟩,⟨Z1108,Z5082,Z7776,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5724 u103 103) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2758 53),(R Z6562 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4175 u120 120),Z7299,(R u15 Z499 15)⟩,⟨Z1300,Z5202,Z1300,Z1300⟩,⟨Z2233,(R (R Z5841 u112 112) u126 126),Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z6761,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4366 u91 91) u127 127),Z7465,(R u15 Z708 15)⟩,⟨Z1553,(R (R Z5369 u103 103) u120 120),Z1553,Z1553⟩,⟨Z2401,(R Z6130 u94 94),Z2401,Z2401⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3641,Z7092,(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R (R Z4658 u112 112) u120 120),Z7674,(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R Z5532 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6418,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z345 4),Z3823,(R Z7217 u94 94),(R u4 Z345 4)⟩,⟨Z1146,(R Z5108 u112 112),Z7812,Z1146⟩,⟨Z2136,(R (R (R Z5752 u103 103) u126 126) u127 127),Z2136,Z2136⟩,⟨(R u53 Z2820 53),Z6630,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4247 u126 126),(R Z7356 u94 94),(R u4 Z563 4)⟩,⟨(R Z1337 u94 94),(R Z5233 u126 126),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2264,(R (R Z5868 u126 126) u127 127),Z2264,Z2264⟩,⟨(R u124 Z3086 124),Z6821,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4522 u103 103),Z7501,(R u15 Z724 15)⟩,⟨(R u96 Z1640 96),(R Z5393 u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2417 15),(R Z6193 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3441,(R Z6949 u94 94),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,Z7125,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4691 u127 127),Z7706,(R u68 Z1016 68)⟩,⟨(R u38 Z1942 38),(R Z5552 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2715 u120 120),Z6481,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z384,Z3868,Z7242,Z384⟩,⟨Z1182,(R Z5153 u120 120),Z1182,Z1182⟩,⟨Z2173,(R Z5775 u120 120),Z2173,Z2173⟩,⟨(R u57 Z2922 57),Z6678,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4286 u112 112),Z7407,(R u15 Z613 15)⟩,⟨Z1396,(R Z5283 u126 126),Z1396,Z1396⟩,⟨Z2308,Z5998,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6870,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4555,Z7536,(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5417 u126 126) u127 127),Z1712,Z1712⟩,⟨Z2465,Z6242,Z2465,Z2465⟩,⟨Z3501,(R Z6992 u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3534,Z7004,(R u1 Z8 1)⟩,⟨Z864,(R Z4564 u112 112),Z7572,Z864⟩,⟨Z1740,(R Z5426 u91 91),Z1740,Z1740⟩,⟨(R Z2477 u64 64),Z6262,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3713,(R Z7135 u94 94),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R Z4708 u127 127),Z7720,(R u53 Z1032 53)⟩,⟨(R u38 Z1949 38),Z5561,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u53 Z2726 53),Z6498,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3877,(R Z7248 u94 94),(R u1 Z396 1)⟩,⟨Z1205,(R Z5163 u126 126),Z1205,Z1205⟩,⟨Z2180,(R (R Z5784 u120 120) u126 126),Z2180,Z2180⟩,⟨(R u121 Z2930 121),Z6694,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4298 u120 120),Z7421,(R Z624 u14 14)⟩,⟨(R u96 Z1431 96),(R (R Z5294 u112 112) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2321,Z6018,Z2321,Z2321⟩,⟨Z3178,Z6886,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,Z7034,(R u65 Z26 65)⟩,⟨Z911,(R Z4596 u112 112),Z7603,Z911⟩,⟨Z1790,(R (R Z5472 u91 91) u127 127),Z1790,Z1790⟩,⟨Z2582,(R Z6310 u94 94),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7170,(R u65 Z214 65)⟩,⟨Z1082,Z5063,(R Z7748 u94 94),Z1082⟩,⟨(R u38 Z2044 38),(R (R Z5583 u120 120) u127 127),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2745 117),(R Z6545 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z464,Z4150,Z7278,Z464⟩,⟨(R u121 Z1268 121),(R Z5186 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R Z5817 u112 112),Z2215,Z2215⟩,⟨Z2946,Z6742,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4341 u91 91) u112 112),(R Z7449 u94 94),(R u78 Z691 78)⟩,⟨(R Z1495 u94 94),(R (R Z5325 u91 91) u126 126),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u38 Z2350 38),Z6082,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3325,Z6911,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3601,Z7073,(R u68 (R u65 Z65 65) 68)⟩,⟨Z950,(R Z4643 u126 126),(R Z7647 u94 94),Z950⟩,⟨(R u4 Z1834 4),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2621,Z6374,Z2621,Z2621⟩⟩,⟨⟨Z304,Z3789,Z7193,Z304⟩,⟨(R Z1123 u94 94),(R (R Z5091 u91 91) u103 103),Z7784,(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z6586,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4196 u91 91),Z7329,(R Z543 u91 91)⟩,⟨Z1310,(R (R Z5211 u91 91) u103 103),Z1310,Z1310⟩,⟨Z2238,(R (R (R Z5848 u112 112) u120 120) u126 126),Z2238,Z2238⟩,⟨(R u57 Z3012 57),Z6789,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4393 u112 112),Z7474,(R u15 Z713 15)⟩,⟨Z1568,Z5376,Z1568,Z1568⟩,⟨Z2406,Z6148,Z2406,Z2406⟩,⟨Z3385,Z6934,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,Z7104,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R Z4667 u112 112) u126 126),Z7682,(R u4 Z989 4)⟩,⟨(R u53 (R u38 Z1877 38) 53),(R (R Z5538 u103 103) u120 120),(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨Z2672,Z6440,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z353 4),Z3830,Z7224,(R u4 Z353 4)⟩,⟨Z1161,(R Z5138 u103 103),Z7825,Z1161⟩,⟨Z2154,(R Z5761 u112 112),Z2154,Z2154⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),(R Z4254 u91 91),Z7364,(R u68 Z580 68)⟩,⟨Z1346,(R Z5263 u103 103),Z1346,Z1346⟩,⟨(R u124 Z2271 124),Z5958,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6836,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z758,(R Z4532 u103 103),Z7516,Z758⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5399 u112 112) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6206,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3471,Z6968,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,Z7009,(R u1 Z13 1)⟩,⟨Z882,(R Z4581 u126 126),Z7576,Z882⟩,⟨(R Z1760 u102 102),(R (R Z5454 u91 91) u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6274,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3725,Z7141,Z175⟩,⟨(R u117 Z1053 117),(R (R Z4716 u120 120) u126 126),Z7727,(R u117 Z1053 117)⟩,⟨Z1985,(R Z5566 u112 112),Z1985,Z1985⟩,⟨(R u53 Z2732 53),Z6512,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,Z7257,(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R Z5168 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2186,(R Z5792 u120 120),Z2186,Z2186⟩,⟨(R u121 Z2934 121),Z6714,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4310 u127 127),Z7429,(R u78 Z634 78)⟩,⟨(R u124 Z1436 124),(R Z5302 u127 127),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2328,Z6038,Z2328,Z2328⟩,⟨(R Z3182 u64 64),Z6897,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7044,(R u65 Z30 65)⟩,⟨Z916,(R Z4614 u126 126),Z7620,Z916⟩,⟨(R Z1813 u103 103),(R (R Z5477 u91 91) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2600,Z6326,Z2600,Z2600⟩⟩,⟨⟨Z228,Z3761,(R Z7178 u94 94),Z228⟩,⟨Z1090,(R Z5072 u127 127),(R Z7759 u94 94),Z1090⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5711 u103 103),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2751 117),(R Z6553 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4158,Z7287,(R u78 Z473 78)⟩,⟨(R u121 Z1280 121),(R Z5193 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z5824 u120 120),Z2220,Z2220⟩,⟨(R u57 Z2954 57),Z6750,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4346 u91 91),Z7456,(R u78 Z700 78)⟩,⟨Z1499,Z5332,Z1499,Z1499⟩,⟨(R u38 Z2356 38),Z6102,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3621,Z7078,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z4647 u127 127),Z7655,(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R (R Z5498 u91 91) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z6390,Z2639,Z2639⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3797,Z7198,(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1127 u94 94),(R (R Z5095 u91 91) u112 112),Z7794,(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),(R (R Z5741 u103 103) u126 126),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2807 53),Z6602,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4214,Z7337,(R u4 Z548 4)⟩,⟨Z1317,(R (R Z5218 u91 91) u120 120),Z1317,Z1317⟩,⟨Z2242,(R Z5855 u126 126),Z2242,Z2242⟩,⟨(R Z3024 u60 60),Z6799,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u15 Z717 15),Z4404,Z7479,(R u15 Z717 15)⟩,⟨(R u15 Z1572 15),(R Z5381 u127 127),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u15 Z2410 15),Z6162,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3674,Z7112,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R Z4671 u112 112) u127 127),(R Z7693 u94 94),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z5544 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2690 u60 60),(R Z6454 u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z367 68),Z3835,Z7229,(R u68 Z367 68)⟩,⟨Z1174,(R (R Z5144 u103 103) u120 120),Z7834,Z1174⟩,⟨Z2161,(R Z5766 u126 126),Z2161,Z2161⟩,⟨(R Z2885 u64 64),Z6659,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4274,Z7368,(R u68 Z587 68)⟩,⟨Z1358,Z5269,Z1358,Z1358⟩,⟨(R u124 Z2282 124),Z5974,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6845 u94 94),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4540 u103 103) u120 120),(R Z7522 u94 94),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1680,(R Z5406 u126 126),Z1680,Z1680⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6218,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3488,Z6977,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,Z7018,(R u1 Z17 1)⟩,⟨Z894,(R Z4585 u127 127),Z7585,Z894⟩,⟨(R Z1764 u102 102),(R (R (R Z5462 u91 91) u103 103) u126 126),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6284,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3730,Z7155,(R u1 Z182 1)⟩,⟨(R u117 Z1062 117),(R (R Z4720 u120 120) u127 127),(R Z7735 u94 94),(R u117 Z1062 117)⟩,⟨Z2001,(R (R Z5571 u112 112) u127 127),Z2001,Z2001⟩,⟨(R u117 Z2737 117),Z6526,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3885,Z7262,(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),(R Z5173 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2194,(R (R Z5800 u112 112) u126 126),Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z6721 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4316 u91 91),Z7438,(R Z651 u79 79)⟩,⟨Z1450,(R (R Z5309 u120 120) u127 127),Z1450,Z1450⟩,⟨Z2336,Z6054,Z2336,Z2336⟩,⟨(R Z3233 u64 64),Z6902,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7050,(R u65 Z34 65)⟩,⟨Z932,(R Z4619 u127 127),Z7637,Z932⟩,⟨(R Z1817 u103 103),(R Z5482 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2606,Z6340,Z2606,Z2606⟩⟩,⟨⟨(R u78 Z262 78),Z3776,Z7183,(R u78 Z262 78)⟩,⟨Z1100,Z5079,(R Z7766 u94 94),Z1100⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R Z5718 u103 103) u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u53 Z2755 53),(R Z6558 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4166,Z7296,(R u78 Z485 78)⟩,⟨Z1294,Z5199,Z1294,Z1294⟩,⟨Z2224,(R (R Z5834 u120 120) u127 127),Z2224,Z2224⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6756,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4356 u91 91) u120 120),Z7461,(R (R u78 Z704 78) u94 94)⟩,⟨Z1518,(R Z5339 u127 127),Z1518,Z1518⟩,⟨(R u38 Z2365 38),Z6122,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3355,Z6923,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,Z7086,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R Z4653 u112 112),Z7667,(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,(R Z6409 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z339 4),Z3803,Z7212,(R u4 Z339 4)⟩,⟨Z1134,(R Z5104 u103 103),Z7805,Z1134⟩,⟨(R u121 Z2125 121),(R (R Z5746 u103 103) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z6618,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4238 u120 120),Z7350,(R u4 Z557 4)⟩,⟨Z1334,(R Z5228 u112 112),Z1334,Z1334⟩,⟨Z2253,(R (R Z5862 u126 126) u127 127),Z2253,Z2253⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6816,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4516 u103 103),Z7484,(R u15 Z721 15)⟩,⟨(R u96 Z1637 96),(R Z5389 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2414 15),Z6182,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3424,Z6943,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3682,Z7122,(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R Z4679 u120 120),Z7701,(R u68 Z1012 68)⟩,⟨(R u38 Z1937 38),(R Z5549 u126 126),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u124 Z2701 124),Z6470,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z377 68),Z3856,Z7235,(R u68 Z377 68)⟩,⟨Z1179,Z5149,Z7843,Z1179⟩,⟨Z2166,(R (R Z5770 u112 112) u120 120),Z2166,Z2166⟩,⟨(R u57 Z2918 57),Z6664,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z595,Z4282,Z7392,Z595⟩,⟨Z1366,(R Z5276 u127 127),Z1366,Z1366⟩,⟨Z2296,(R Z5989 u94 94),Z2296,Z2296⟩,⟨(R u124 Z3102 124),Z6860,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4550 u103 103) u127 127),(R Z7528 u94 94),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5411 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6226,Z2459,Z2459⟩,⟨Z3495,Z6986,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7024,(R u65 Z22 65)⟩,⟨Z901,Z4590,(R Z7595 u94 94),Z901⟩,⟨Z1782,(R Z5467 u91 91),Z1782,Z1782⟩,⟨Z2560,Z6301,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z207 65),Z3737,Z7161,(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z4732 u126 126) u127 127),(R Z7739 u94 94),(R u117 Z1069 117)⟩,⟨(R u38 Z2033 38),(R Z5577 u120 120),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2741 117),(R Z6537 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z4128,Z7269,Z440⟩,⟨(R u57 Z1242 57),(R Z5179 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,(R Z5806 u127 127),Z2206,Z2206⟩,⟨(R u121 Z2942 121),Z6733,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4332 u91 91),Z7442,(R u78 Z683 78)⟩,⟨Z1472,(R Z5319 u91 91),Z1472,Z1472⟩,⟨Z2346,Z6070,Z2346,Z2346⟩,⟨Z3317,(R Z6907 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,Z7066,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,Z4632,(R Z7643 u94 94),Z941⟩,⟨(R u4 Z1827 4),(R (R Z5488 u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6358,Z2611,Z2611⟩⟩,⟨⟨(R u15 Z289 15),Z3783,Z7189,(R u15 Z289 15)⟩,⟨Z1114,(R Z5084 u120 120),Z7778,Z1114⟩,⟨(R u57 Z2093 57),(R (R Z5725 u103 103) u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6570,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4182 u126 126),Z7301,(R u15 Z512 15)⟩,⟨Z1301,(R Z5204 u120 120),Z1301,Z1301⟩,⟨Z2234,(R (R Z5842 u112 112) u127 127),Z2234,Z2234⟩,⟨(R u121 Z2982 121),Z6781,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4368 u91 91) u127 127),Z7466,(R u15 Z709 15)⟩,⟨Z1564,(R (R Z5371 u103 103) u126 126),Z1564,Z1564⟩,⟨Z2402,Z6136,Z2402,Z2402⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3642,Z7095,(R u4 Z146 4)⟩,⟨(R u4 Z982 4),(R (R Z4659 u112 112) u120 120),Z7675,(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R Z5534 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z346 4),Z3826,Z7220,(R u4 Z346 4)⟩,⟨Z1147,Z5109,Z7819,Z1147⟩,⟨Z2141,Z5753,Z2141,Z2141⟩,⟨(R u53 Z2821 53),Z6634,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4249 u127 127),(R Z7357 u94 94),(R u4 Z564 4)⟩,⟨Z1338,(R Z5234 u127 127),Z1338,Z1338⟩,⟨(R Z2265 u60 60),(R (R (R Z5871 u120 120) u126 126) u127 127),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3087 124),Z6823,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4524 u103 103),(R Z7502 u94 94),(R u15 Z725 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5395 u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2418,(R Z6194 u94 94),Z2418,Z2418⟩,⟨Z3465,Z6956,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3707,Z7126,(R u68 Z167 68)⟩,⟨Z1018,(R Z4692 u127 127),Z7712,Z1018⟩,⟨(R u38 Z1945 38),(R Z5555 u120 120),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 Z2721 53),Z6484,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z387,Z3873,Z7243,Z387⟩,⟨Z1186,(R Z5155 u126 126),Z1186,Z1186⟩,⟨Z2175,(R Z5777 u126 126),Z2175,Z2175⟩,⟨(R u57 Z2926 57),Z6680,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4287 u112 112),Z7408,(R u15 Z614 15)⟩,⟨Z1397,(R Z5284 u127 127),Z1397,Z1397⟩,⟨Z2316,Z6002,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6871,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4556,Z7549,(R u65 Z849 65)⟩,⟨(R u38 Z1718 38),(R (R Z5420 u91 91) u103 103),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2467,Z6250,Z2467,Z2467⟩,⟨Z3505,(R Z6998 u94 94),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7005,(R u1 Z9 1)⟩,⟨Z869,Z4566,Z7573,Z869⟩,⟨Z1741,(R (R Z5427 u91 91) u120 120),Z1741,Z1741⟩,⟨(R Z2478 u64 64),Z6266,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3718,Z7137,(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R (R Z4713 u120 120) u126 126),Z7721,(R u53 Z1038 53)⟩,⟨(R u38 Z1950 38),(R Z5562 u120 120),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2728 53),Z6500,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R Z7253 u94 94),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R Z5164 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2183,(R (R Z5785 u120 120) u127 127),Z2183,Z2183⟩,⟨(R u121 Z2931 121),Z6702,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4306 u126 126),(R Z7424 u94 94),(R u78 Z631 78)⟩,⟨(R u96 Z1432 96),(R (R Z5296 u112 112) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2322,Z6020,Z2322,Z2322⟩,⟨(R Z3179 u64 64),(R Z6891 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,Z7038,(R u65 Z27 65)⟩,⟨Z913,Z4598,Z7609,Z913⟩,⟨Z1793,(R Z5473 u91 91),Z1793,Z1793⟩,⟨Z2585,Z6314,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3758,Z7173,(R u65 Z218 65)⟩,⟨Z1084,Z5065,(R Z7754 u94 94),Z1084⟩,⟨Z2047,(R (R Z5586 u126 126) u127 127),Z2047,Z2047⟩,⟨(R u117 Z2747 117),(R Z6546 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4151,Z7279,(R Z465 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5188 u120 120) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R (R Z5819 u112 112) u120 120),Z2216,Z2216⟩,⟨(R u57 Z2951 57),Z6745,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4342 u91 91) u112 112),(R Z7450 u94 94),(R u78 Z693 78)⟩,⟨(R Z1496 u94 94),(R (R Z5326 u91 91) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2351,Z6086,Z2351,Z2351⟩,⟨Z3331,Z6912,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z7074,Z88⟩,⟨Z956,(R Z4644 u126 126),(R Z7648 u94 94),Z956⟩,⟨(R u4 Z1836 4),(R Z5494 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩⟩,⟨⟨Z310,Z3792,Z7194,Z310⟩,⟨(R Z1124 u94 94),(R Z5092 u91 91),Z7787,(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2786 117),Z6588,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4198,Z7330,(R (R Z544 u79 79) u91 91)⟩,⟨Z1312,(R Z5213 u91 91),Z1312,Z1312⟩,⟨Z2239,(R (R (R Z5849 u112 112) u120 120) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6790,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4394 u112 112),Z7475,(R u15 Z714 15)⟩,⟨(R u15 Z1569 15),Z5377,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2407,Z6150,Z2407,Z2407⟩,⟨Z3412,Z6935,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,Z7105,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R (R Z4668 u112 112) u126 126),Z7685,(R u4 Z990 4)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5540 u103 103) u126 126),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2673,Z6442,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z361 68),Z3831,Z7225,(R u68 Z361 68)⟩,⟨Z1163,(R Z5140 u103 103),Z7827,Z1163⟩,⟨Z2157,Z5762,Z2157,Z2157⟩,⟨(R Z2880 u64 64),Z6656,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4256 u91 91),Z7365,(R u68 Z581 68)⟩,⟨Z1347,(R (R Z5264 u103 103) u120 120),Z1347,Z1347⟩,⟨Z2272,Z5962,Z2272,Z2272⟩,⟨(R u124 Z3092 124),Z6837,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4534 u103 103),Z7518,(R u15 Z765 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5401 u112 112) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6210,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3472,(R Z6972 u94 94),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3543,Z7010,(R u1 Z14 1)⟩,⟨Z885,(R Z4582 u126 126),(R Z7578 u94 94),Z885⟩,⟨(R Z1761 u102 102),(R (R (R Z5457 u91 91) u103 103) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6276,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3726,Z7142,(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),(R (R Z4717 u120 120) u127 127),Z7728,(R u117 Z1056 117)⟩,⟨Z1986,(R Z5567 u112 112),Z1986,Z1986⟩,⟨(R u53 Z2733 53),Z6514,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3882,Z7259,(R u65 Z422 65)⟩,⟨(R u96 Z1213 96),(R Z5170 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2187,(R Z5794 u126 126),Z2187,Z2187⟩,⟨(R u121 Z2935 121),Z6716,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4311 u127 127),Z7430,(R u78 Z635 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5303 u120 120),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨Z3183,Z6898,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,Z7047,(R u65 Z31 65)⟩,⟨Z917,(R Z4616 u126 126),Z7621,Z917⟩,⟨(R Z1814 u103 103),(R (R Z5479 u91 91) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2601,Z6330,Z2601,Z2601⟩⟩,⟨⟨(R u38 Z244 38),Z3762,Z7179,(R u38 Z244 38)⟩,⟨Z1093,(R Z5073 u91 91),(R Z7760 u94 94),Z1093⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z5715 u103 103) u126 126),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u117 Z2752 117),(R Z6554 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z476,Z4159,Z7288,Z476⟩,⟨(R Z1282 u91 91),Z5194,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R Z5828 u120 120),Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z6751,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4353 u91 91) u120 120),Z7457,(R (R u78 Z701 78) u94 94)⟩,⟨Z1505,(R Z5333 u112 112),Z1505,Z1505⟩,⟨(R u38 Z2359 38),Z6110,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3351,Z6917,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3625,Z7079,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),(R Z4648 u127 127),Z7656,(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5499 u91 91) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,Z6394,Z2647,Z2647⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3799,Z7199,(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1128 u94 94),(R Z5096 u91 91),Z7797,(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R (R Z5742 u103 103) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2808 53),Z6606,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4218,Z7340,(R u4 Z551 4)⟩,⟨Z1322,(R (R Z5220 u91 91) u126 126),Z1322,Z1322⟩,⟨Z2243,(R Z5856 u127 127),Z2243,Z2243⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6800,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4406 u120 120),Z7480,(R u15 Z718 15)⟩,⟨(R u15 Z1573 15),Z5382,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2411 15),Z6170,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,Z7114,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R (R Z4672 u112 112) u127 127),(R Z7694 u94 94),(R u68 Z1006 68)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5545,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2692 u60 60),(R Z6456 u94 94),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,Z7232,(R u68 Z371 68)⟩,⟨Z1176,(R (R Z5146 u103 103) u126 126),Z7835,Z1176⟩,⟨Z2162,(R Z5767 u127 127),Z2162,Z2162⟩,⟨(R u57 Z2914 57),Z6660,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4275,Z7384,(R u68 Z589 68)⟩,⟨Z1362,(R Z5270 u112 112),Z1362,Z1362⟩,⟨(R u124 Z2284 124),Z5978,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6851,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4545 u103 103) u126 126),(R Z7523 u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1689 65),(R Z5407 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2455,Z6220,Z2455,Z2455⟩,⟨Z3489,Z6978,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,Z7019,(R u1 Z18 1)⟩,⟨Z895,(R Z4586 u127 127),Z7586,Z895⟩,⟨Z1765,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6286,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3732,Z7158,(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),(R (R Z4729 u126 126) u127 127),(R Z7736 u94 94),(R u117 Z1064 117)⟩,⟨Z2002,Z5572,Z2002,Z2002⟩,⟨(R u117 Z2738 117),(R Z6533 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,Z7263,(R u65 Z430 65)⟩,⟨(R Z1231 u120 120),(R (R Z5174 u112 112) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2195,(R (R Z5801 u112 112) u127 127),Z2195,Z2195⟩,⟨(R u121 Z2939 121),Z6722,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4326 u91 91) u103 103),Z7439,(R u78 Z679 78)⟩,⟨Z1469,(R (R Z5312 u126 126) u127 127),Z1469,Z1469⟩,⟨Z2342,Z6058,Z2342,Z2342⟩,⟨(R Z3234 u64 64),Z6904,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,Z7051,(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R Z4620 u127 127),Z7639,Z935⟩,⟨Z1818,(R (R Z5484 u91 91) u120 120),Z1818,Z1818⟩,⟨Z2607,Z6342,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z268 78),Z3778,Z7184,(R u78 Z268 78)⟩,⟨Z1101,Z5080,Z7771,Z1101⟩,⟨Z2083,(R (R Z5721 u103 103) u120 120),Z2083,Z2083⟩,⟨(R u53 (R u38 Z2756 38) 53),(R Z6560 u94 94),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨Z490,Z4168,(R Z7297 u94 94),Z490⟩,⟨Z1296,Z5200,Z1296,Z1296⟩,⟨Z2225,(R (R Z5837 u126 126) u127 127),Z2225,Z2225⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6758,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4362 u91 91) u126 126),Z7462,(R u15 Z706 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5365 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2381 78),Z6126,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,Z7089,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),(R Z4655 u112 112),Z7670,(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,(R Z6410 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z340 4),Z3806,Z7215,(R u4 Z340 4)⟩,⟨Z1135,Z5105,Z7806,Z1135⟩,⟨(R u121 Z2126 121),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2818 53),Z6620,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4245 u126 126),Z7351,(R u4 Z560 4)⟩,⟨(R Z1335 u94 94),Z5230,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2255,(R (R Z5864 u120 120) u126 126),Z2255,Z2255⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6819 u94 94),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4518 u103 103),Z7486,(R u15 Z722 15)⟩,⟨(R u96 Z1638 96),(R Z5390 u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2415,Z6186,Z2415,Z2415⟩,⟨Z3427,Z6944,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3684,Z7123,(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z4686 u126 126),Z7702,(R u68 Z1013 68)⟩,⟨(R u38 Z1939 38),(R Z5550 u127 127),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u124 Z2706 124),Z6474,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,(R Z7238 u94 94),(R u68 Z378 68)⟩,⟨Z1180,(R Z5150 u112 112),Z7849,Z1180⟩,⟨Z2167,(R (R Z5772 u112 112) u126 126),Z2167,Z2167⟩,⟨(R u57 Z2920 57),Z6666,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z599,Z4283,Z7395,Z599⟩,⟨Z1367,Z5277,Z1367,Z1367⟩,⟨Z2299,(R Z5990 u94 94),Z2299,Z2299⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6861,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z833,(R (R Z4551 u103 103) u127 127),Z7531,Z833⟩,⟨(R u65 Z1700 65),(R (R Z5413 u120 120) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6234,Z2461,Z2461⟩,⟨Z3498,Z6989,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7028,(R u65 Z23 65)⟩,⟨Z903,Z4592,Z7599,Z903⟩,⟨Z1787,(R Z5468 u91 91),Z1787,Z1787⟩,⟨Z2573,Z6302,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z208 65),Z3738,Z7164,(R u65 Z208 65)⟩,⟨Z1070,Z5057,(R Z7742 u94 94),Z1070⟩,⟨(R u38 Z2034 38),(R Z5579 u126 126),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2742 117),(R Z6538 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z450,Z4135,Z7272,Z450⟩,⟨(R u57 Z1244 57),(R Z5181 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R (R Z5812 u120 120) u126 126),Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6734,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4334 u91 91),(R Z7444 u94 94),(R u78 Z685 78)⟩,⟨Z1473,(R (R Z5320 u91 91) u112 112),Z1473,Z1473⟩,⟨Z2347,Z6074,Z2347,Z2347⟩,⟨Z3319,Z6908,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,Z7069,(R u68 (R u65 Z62 65) 68)⟩,⟨Z942,(R Z4634 u120 120),(R Z7644 u94 94),Z942⟩,⟨(R u4 Z1828 4),(R (R Z5489 u91 91) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,(R Z6361 u94 94),Z2613,Z2613⟩⟩,⟨⟨(R u15 Z290 15),Z3784,Z7190,(R u15 Z290 15)⟩,⟨Z1115,(R Z5086 u126 126),Z7779,Z1115⟩,⟨(R u57 Z2095 57),(R (R Z5730 u103 103) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2760 53),Z6577,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z517,(R Z4186 u127 127),Z7303,Z517⟩,⟨Z1302,(R Z5206 u126 126),Z1302,Z1302⟩,⟨Z2235,(R (R Z5843 u112 112) u120 120),Z2235,Z2235⟩,⟨Z2999,Z6784,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z710 15),(R Z4380 u103 103),Z7470,(R u15 Z710 15)⟩,⟨(R u15 Z1565 15),(R (R Z5372 u103 103) u127 127),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2403,Z6138,Z2403,Z2403⟩,⟨Z3375,Z6929,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3644,Z7096,(R u4 Z147 4)⟩,⟨(R u4 Z984 4),(R (R Z4660 u112 112) u120 120),Z7676,(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R (R Z5535 u103 103) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6426,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3827,Z7221,(R u4 Z347 4)⟩,⟨Z1151,Z5110,Z7820,Z1151⟩,⟨Z2147,(R Z5757 u120 120),Z2147,Z2147⟩,⟨(R u53 Z2822 53),Z6638,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4250 u127 127),(R Z7358 u94 94),(R u4 Z566 4)⟩,⟨(R Z1339 u94 94),(R Z5260 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2266 u60 60),Z5895,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3088 124),Z6826,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4526 u103 103) u112 112),Z7503,(R u15 Z728 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5396 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u15 Z2419 15),(R Z6196 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3467,(R Z6961 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3708,(R Z7131 u94 94),(R u68 Z168 68)⟩,⟨Z1023,(R Z4702 u126 126),Z7715,Z1023⟩,⟨(R u38 Z1946 38),(R Z5557 u126 126),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 Z2722 53),Z6486,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,Z7244,(R u1 Z389 1)⟩,⟨Z1195,(R Z5156 u127 127),Z1195,Z1195⟩,⟨Z2176,(R Z5778 u127 127),Z2176,Z2176⟩,⟨(R u57 Z2927 57),Z6682,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4290,Z7411,(R u15 Z615 15)⟩,⟨(R Z1415 u32 32),(R Z5285 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,Z6006,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6875,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4560,Z7558,(R u65 Z851 65)⟩,⟨(R u38 Z1724 38),(R Z5421 u91 91),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2469,(R Z6253 u94 94),Z2469,Z2469⟩,⟨Z3506,Z7001,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3538,Z7006,(R u1 Z10 1)⟩,⟨Z873,Z4568,Z7574,Z873⟩,⟨Z1746,(R (R Z5429 u91 91) u126 126),Z1746,Z1746⟩,⟨(R Z2479 u64 64),Z6270,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3719,Z7139,(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),(R (R Z4714 u120 120) u126 126),Z7724,(R u53 Z1041 53)⟩,⟨Z1982,(R Z5564 u126 126),Z1982,Z1982⟩,⟨(R u53 Z2729 53),Z6502,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R Z7254 u94 94),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R Z5165 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2184,(R (R Z5788 u126 126) u127 127),Z2184,Z2184⟩,⟨(R u121 Z2932 121),Z6704,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4307 u126 126),Z7425,(R u78 Z632 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z5297 u112 112) u127 127),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2323,Z6022,Z2323,Z2323⟩,⟨(R Z3180 u64 64),Z6892,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,Z7040,(R u65 Z28 65)⟩,⟨Z914,Z4600,Z7615,Z914⟩,⟨Z1794,(R (R Z5474 u91 91) u112 112),Z1794,Z1794⟩,⟨Z2598,Z6318,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z219 65),Z3759,Z7176,(R u65 Z219 65)⟩,⟨Z1087,(R Z5066 u112 112),(R Z7755 u94 94),Z1087⟩,⟨Z2055,(R Z5709 u103 103),Z2055,Z2055⟩,⟨(R u117 Z2748 117),(R Z6549 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4152,Z7280,(R Z466 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5189 u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,(R (R Z5821 u112 112) u126 126),Z2217,Z2217⟩,⟨(R u57 Z2952 57),Z6746,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4343 u91 91) u112 112),Z7453,(R u78 Z696 78)⟩,⟨(R Z1497 u94 94),(R Z5329 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u38 Z2353 38),Z6092,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3337,Z6913,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,Z7076,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),(R Z4645 u127 127),(R Z7649 u94 94),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5495 u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z6382,Z2634,Z2634⟩⟩,⟨⟨(R Z328 u79 79),Z3793,Z7196,(R Z328 u79 79)⟩,⟨Z1125,(R Z5093 u91 91),Z7788,Z1125⟩,⟨(R u121 Z2112 121),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z6592,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4210 u103 103),(R Z7333 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨Z1313,(R Z5214 u91 91),Z1313,Z1313⟩,⟨Z2240,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2240,Z2240⟩,⟨(R u57 Z3014 57),Z6797,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4398,Z7476,(R u15 Z715 15)⟩,⟨(R u15 Z1570 15),(R Z5378 u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u15 Z2408 15),Z6154,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3413,(R Z6936 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3671,Z7107,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R (R Z4669 u112 112) u127 127),(R Z7688 u94 94),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),(R (R Z5541 u103 103) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2678,Z6450,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z365 68),Z3832,Z7227,(R u68 Z365 68)⟩,⟨Z1167,(R (R Z5141 u103 103) u112 112),Z7830,Z1167⟩,⟨Z2158,Z5763,Z2158,Z2158⟩,⟨(R Z2881 u64 64),Z6657,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4271 u103 103),Z7366,(R u68 Z583 68)⟩,⟨Z1349,(R (R Z5267 u103 103) u127 127),Z1349,Z1349⟩,⟨(R u124 Z2276 124),Z5966,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3093 124),(R Z6839 u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4536 u103 103),Z7519,(R u15 Z767 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5402 u112 112) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z6212,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,⟨Z3477,Z6973,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,Z7013,(R u1 Z15 1)⟩,⟨Z888,(R Z4583 u126 126),Z7582,Z888⟩,⟨Z1762,(R (R Z5458 u91 91) u103 103),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6278,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3727,Z7143,(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),(R (R Z4718 u120 120) u127 127),Z7730,(R u117 Z1058 117)⟩,⟨Z1995,(R (R Z5568 u112 112) u120 120),Z1995,Z1995⟩,⟨(R u53 Z2735 53),Z6518,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,Z7260,(R u65 Z424 65)⟩,⟨(R u96 Z1216 96),(R Z5171 u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2188,(R Z5795 u127 127),Z2188,Z2188⟩,⟨(R u121 Z2936 121),Z6717,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z644,(R Z4312 u127 127),Z7431,Z644⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5306 u127 127),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨(R Z3184 u64 64),Z6899,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,Z7048,(R u65 Z32 65)⟩,⟨Z919,(R Z4617 u127 127),Z7627,Z919⟩,⟨Z1815,(R (R Z5480 u91 91) u127 127),Z1815,Z1815⟩,⟨Z2602,Z6334,Z2602,Z2602⟩⟩,⟨⟨(R Z249 u14 14),Z3763,Z7180,(R Z249 u14 14)⟩,⟨Z1095,(R Z5077 u103 103),(R Z7763 u94 94),Z1095⟩,⟨(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R Z5716 u103 103) u127 127),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u102 102) u103 103) u112 112) u120 120)⟩,⟨Z2753,(R Z6556 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),(R Z4162 u112 112),Z7290,(R u78 Z478 78)⟩,⟨Z1288,(R Z5197 u103 103),Z1288,Z1288⟩,⟨Z2222,(R Z5830 u126 126),Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z6752,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4354 u91 91) u120 120),Z7458,(R (R u78 Z702 78) u94 94)⟩,⟨Z1507,Z5335,Z1507,Z1507⟩,⟨Z2360,Z6114,Z2360,Z2360⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3629,Z7080,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),(R Z4651 u112 112),Z7657,(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5501 u91 91) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2648,Z6402,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3800,Z7200,Z334⟩,⟨Z1129,(R (R Z5100 u91 91) u126 126),Z7800,Z1129⟩,⟨(R u121 Z2121 121),(R (R Z5743 u103 103) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2809 53),Z6610,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4228 u112 112),Z7344,(R u4 Z554 4)⟩,⟨Z1328,(R (R Z5221 u91 91) u127 127),Z1328,Z1328⟩,⟨Z2247,(R (R Z5858 u120 120) u126 126),Z2247,Z2247⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6803,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4414 u126 126),Z7481,(R u15 Z719 15)⟩,⟨(R u96 Z1581 96),(R Z5383 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2412,Z6174,Z2412,Z2412⟩,⟨Z3420,Z6941,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,Z7115,(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z4674,(R Z7695 u94 94),(R u68 Z1008 68)⟩,⟨(R u38 Z1928 38),Z5546,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u124 Z2694 124),Z6462,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,Z7233,(R u68 Z372 68)⟩,⟨Z1177,(R (R Z5147 u103 103) u127 127),Z7837,Z1177⟩,⟨Z2163,(R Z5768 u112 112),Z2163,Z2163⟩,⟨(R u57 Z2916 57),Z6661,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4276,Z7385,(R u68 Z590 68)⟩,⟨Z1363,(R Z5273 u120 120),Z1363,Z1363⟩,⟨(R Z2290 u112 112),Z5982,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6853,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z811,(R (R Z4547 u103 103) u126 126),(R Z7525 u94 94),Z811⟩,⟨(R u65 Z1692 65),(R Z5408 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2456,Z6222,Z2456,Z2456⟩,⟨Z3491,Z6979,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7022,(R u65 Z20 65)⟩,⟨Z897,(R Z4587 u127 127),(R Z7588 u94 94),Z897⟩,⟨Z1770,(R Z5465 u91 91),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6294,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3733,Z7159,(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R (R Z4730 u126 126) u127 127),(R Z7737 u94 94),(R u117 Z1065 117)⟩,⟨Z2030,(R Z5575 u126 126),Z2030,Z2030⟩,⟨(R u117 Z2739 117),(R Z6534 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4126,Z7266,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5176 u112 112) u126 126),Z1235,Z1235⟩,⟨Z2196,Z5802,Z2196,Z2196⟩,⟨(R u121 Z2940 121),Z6725,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4328 u91 91) u103 103),Z7440,(R u78 Z680 78)⟩,⟨Z1470,(R Z5313 u91 91),Z1470,Z1470⟩,⟨Z2344,(R Z6061 u94 94),Z2344,Z2344⟩,⟨(R Z3235 u64 64),Z6905,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z7062,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R Z4622 u112 112),Z7640,Z938⟩,⟨(R u4 Z1822 4),(R (R Z5486 u91 91) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,Z6350,Z2608,Z2608⟩⟩,⟨⟨(R Z277 u102 102),Z3780,Z7185,(R Z277 u102 102)⟩,⟨Z1103,(R Z5081 u112 112),Z7772,Z1103⟩,⟨(R u57 Z2086 57),(R (R Z5723 u103 103) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2757 53),(R Z6561 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,(R Z4174 u120 120),Z7298,Z493⟩,⟨Z1299,(R Z5201 u112 112),Z1299,Z1299⟩,⟨Z2230,(R (R Z5839 u112 112) u120 120),Z2230,Z2230⟩,⟨(R u121 Z2980 121),Z6760,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4364 u91 91) u126 126),Z7464,(R u15 Z707 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5366 u103 103) u112 112),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z6129 u94 94),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,Z7091,(R u4 Z144 4)⟩,⟨(R u4 Z978 4),(R (R Z4657 u112 112) u120 120),Z7673,(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6414,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z341 4),Z3808,Z7216,(R u4 Z341 4)⟩,⟨Z1137,Z5107,Z7810,Z1137⟩,⟨(R u121 Z2128 121),(R (R (R Z5749 u103 103) u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2819 53),Z6622,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4246 u126 126),(R Z7353 u94 94),(R u4 Z561 4)⟩,⟨(R Z1336 u94 94),(R Z5231 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2263 u60 60),(R (R Z5865 u120 120) u127 127),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6820,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4520 u103 103),Z7492,(R u15 Z723 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5391,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u15 Z2416 15),Z6190,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3430,Z6947,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3686,Z7124,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R Z4690 u127 127),Z7703,(R u68 Z1015 68)⟩,⟨(R u38 Z1941 38),Z5551,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u124 Z2707 124),Z6478,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3866,Z7239,(R u68 Z379 68)⟩,⟨Z1181,Z5151,Z1181,Z1181⟩,⟨Z2169,(R (R Z5773 u112 112) u127 127),Z2169,Z2169⟩,⟨(R u57 Z2921 57),Z6674,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4285 u112 112),Z7402,(R u15 Z611 15)⟩,⟨Z1394,(R Z5278 u112 112),Z1394,Z1394⟩,⟨Z2304,Z5994,Z2304,Z2304⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6866,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4552 u103 103) u127 127),Z7534,(R u65 Z840 65)⟩,⟨Z1706,(R (R Z5414 u120 120) u127 127),Z1706,Z1706⟩,⟨Z2463,Z6238,Z2463,Z2463⟩,⟨Z3500,Z6990,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7031,(R u65 Z24 65)⟩,⟨Z905,(R Z4593 u112 112),Z7601,Z905⟩,⟨Z1788,(R (R Z5469 u91 91) u120 120),Z1788,Z1788⟩,⟨Z2576,Z6306,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3739,Z7167,(R u65 Z212 65)⟩,⟨Z1076,(R Z5058 u91 91),(R Z7745 u94 94),Z1076⟩,⟨Z2038,(R Z5580 u127 127),Z2038,Z2038⟩,⟨(R u117 Z2743 117),(R Z6541 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4148 u103 103),Z7274,(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5182 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R (R Z5813 u120 120) u127 127),Z2212,Z2212⟩,⟨(R u121 Z2944 121),Z6736,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4338 u91 91),(R Z7447 u94 94),(R u78 Z687 78)⟩,⟨Z1485,(R Z5321 u91 91),Z1485,Z1485⟩,⟨Z2348,Z6077,Z2348,Z2348⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,Z7071,(R u68 (R u65 Z63 65) 68)⟩,⟨Z943,(R Z4641 u126 126),(R Z7645 u94 94),Z943⟩,⟨(R u4 Z1831 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2618,(R Z6362 u94 94),Z2618,Z2618⟩⟩,⟨⟨(R u15 Z296 15),Z3786,Z7191,(R u15 Z296 15)⟩,⟨Z1118,(R Z5087 u127 127),Z7782,Z1118⟩,⟨(R u57 Z2097 57),(R (R Z5731 u103 103) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z6578,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨Z523,(R Z4188 u127 127),Z7304,Z523⟩,⟨Z1305,(R Z5207 u127 127),Z1305,Z1305⟩,⟨Z2236,(R (R Z5845 u112 112) u126 126),Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z6785,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4382,Z7471,(R u15 Z711 15)⟩,⟨Z1566,Z5374,Z1566,Z1566⟩,⟨Z2404,Z6142,Z2404,Z2404⟩,⟨Z3376,Z6930,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,Z7098,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R (R Z4665 u112 112) u126 126),Z7678,(R u4 Z986 4)⟩,⟨Z1871,(R Z5536 u103 103),Z1871,Z1871⟩,⟨Z2667,Z6430,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z351 4),Z3828,Z7222,(R u4 Z351 4)⟩,⟨Z1153,(R Z5111 u120 120),Z7821,Z1153⟩,⟨Z2149,(R Z5759 u126 126),Z2149,Z2149⟩,⟨(R u117 Z2845 117),Z6644,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4251 u127 127),(R Z7359 u94 94),(R u68 Z574 68)⟩,⟨(R Z1340 u94 94),(R (R Z5261 u103 103) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2267 u60 60),(R Z5914 u94 94),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6827,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4528 u103 103) u112 112),Z7509,(R u15 Z730 15)⟩,⟨(R u96 Z1649 96),(R Z5397 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2420 15),Z6198,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3469,Z6965,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3710,(R Z7133 u94 94),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R Z4704 u126 126),Z7718,(R u53 Z1027 53)⟩,⟨(R u38 Z1947 38),(R Z5558 u127 127),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 Z2724 53),(R Z6493 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,Z7245,(R u1 Z392 1)⟩,⟨Z1198,(R Z5158 u112 112),Z1198,Z1198⟩,⟨Z2177,(R Z5779 u120 120),Z2177,Z2177⟩,⟨(R u57 Z2928 57),Z6690,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z618,Z4292,Z7412,Z618⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5290 u126 126),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2319,Z6010,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6878,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4562 u112 112),Z7567,(R u65 Z854 65)⟩,⟨(R u38 Z1729 38),(R Z5422 u91 91),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2472,(R Z6254 u94 94),Z2472,Z2472⟩,⟨Z3530,Z7002,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37931 ok37931)
