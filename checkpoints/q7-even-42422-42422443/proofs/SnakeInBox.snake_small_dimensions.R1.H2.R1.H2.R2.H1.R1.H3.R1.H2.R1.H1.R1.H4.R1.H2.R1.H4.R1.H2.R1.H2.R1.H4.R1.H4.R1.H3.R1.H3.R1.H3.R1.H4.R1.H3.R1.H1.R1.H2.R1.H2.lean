import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37114 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 6936804530807277813808) (lf 155653)) (node (lf 1384489) (lf 1080958476085461022) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 138552290541646) (lf 5973286983) (lf 5973286983)) (node (lf 16711983273) (lf 6125039685380314759180) (lf 16711983273) (lf 16711983273))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 102266124582956) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 1022435872064864268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210993) (lf 6493974567954688507918) (lf 7584210993) (lf 7584210993))) (node (node (lf 1482905) (lf 1135006070465789957) (lf 1482905) (lf 1482905)) (node (lf 11437512781245968695318) (lf 8855464071760653877294) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 52232641470535) (lf 999883786316136474) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130777) (lf 7305658333195195957270) (lf 16712130777) (lf 16712130777))) (node (node (lf 18144022454295) (lf 131948911771676) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107373) (lf 131953610063926) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605853) (lf 1022438074040942648) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227927) (lf 8191246166121964421146) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3260753) (lf 7969930285327948841008) (lf 1335435)) (node (lf 1515689) (lf 1144016568389681182) (lf 1515689) (lf 1515689)) (node (lf 6107553867) (lf 9372081014206750490710) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 6936768482219049484300) (lf 909355) (lf 909355))) (node (node (lf 112161729937549) (lf 3277185) (lf 112161729937549) (lf 112161729937549)) (node (lf 132503030849709) (lf 9298140892434703007788) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125297862) (lf 1022420479036063758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 7674638246268285353998) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 981896874993221637) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 8412553066105004310580) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 1022438072430329888) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566557) (lf 8117414151631694954518) (lf 8389566557) (lf 8389566557))) (node (node (lf 18144022470673) (lf 1080959575597105180) (lf 18144022470673) (lf 18144022470673)) (node (lf 17114292399) (lf 119859250413626) (lf 17114292399) (lf 17114292399)) (node (lf 69825364418639) (lf 1022431477776384068) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293473) (lf 7674638256163890004000) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1630343) (lf 3342685) (lf 7969885255928744820796) (lf 1630343)) (node (lf 1417261) (lf 16912449566) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 139653278580836) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 8191201122429109239820) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 139647037456412) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 6863008546213539004462) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595473) (lf 1022408384944848918) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131061) (lf 7674737325460087685134) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 1135026961187028997) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 126455917625396) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 1130525563267301412) (lf 14564384969) (lf 14564384969)) (node (lf 8523849849) (lf 6789122479731647971354) (lf 8523849849) (lf 8523849849))) (node (node (lf 8338730055520019054755) (lf 927853678659469340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 113263388508236) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022439175700070488) (lf 843875) (lf 843875)) (node (lf 3506479) (lf 8117450185926272122912) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1646745) (lf 3359083) (lf 8191345279398627213400) (lf 1646745)) (node (lf 103915460010125) (lf 7600869300864496861228) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 1022399588180606988) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 7674521152677973508110) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027071633) (lf 1035922481355735084) (lf 14027071633) (lf 14027071633)) (node (lf 11363716799950966136882) (lf 113261375242286) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569923) (lf 1130491477735243802) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 7969687076654419230742) (lf 16712130791) (lf 16712130791))) (node (node (lf 119859250946186) (lf 1135032459483644004) (lf 119859250946186) (lf 119859250946186)) (node (lf 12550824107) (lf 8412553067204515938358) (lf 12550824107) (lf 12550824107)) (node (lf 104576584825607806998102042) (lf 1130506872374657072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 7969786158045244817434) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682631049378) (lf 15301640220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 139651667968076) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 5903633720499123699724) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 8117414159328276348964) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 8191183127821809025072) (lf 548871)) (node (lf 3288670245) (lf 1035923578652311582) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 9372081009808703979598) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664420122792) (lf 7231844329804901122060) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 9371783753541599313964) (lf 11745452199) (lf 11745452199)) (node (lf 131405666967751) (lf 1130525561656688652) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 7674566188674247294990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 12214919222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 9372062977818008420398) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 1130493677161185312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708208312) (lf 7305703369191469744150) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 52229017165847) (lf 783720896249823260) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100906021037) (lf 8855464076158700388406) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832853197) (lf 1130511271226540092) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 8117540254620284813338) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597603) (lf 3473751) (lf 8191345257408394657840) (lf 1597603)) (node (lf 3959808043) (lf 1135020364117164062) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 136354072559706) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 7969786150348663422988) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370651179753903570950) (lf 94560953008133) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030849681) (lf 138550008840236) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092566125265038) (lf 1022431474152505358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 6936804512115580141582) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750364200) (lf 112162266251316) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389369917) (lf 8191237156723686408214) (lf 8389369917) (lf 8389369917))) (node (node (lf 1297054836638056464) (lf 1026919677798285340) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1548449) (lf 125356808634426) (lf 1548449) (lf 1548449)) (node (lf 12913148743045081579550) (lf 1130525565414785092) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227943) (lf 6936804522011184791584) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335897) (lf 3375461) (lf 8191291220809935880252) (lf 335897)) (node (lf 33538124849165) (lf 1135033558256893982) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 139653412798566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 8117459182130410602508) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 245765) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 9297978763947629002798) (lf 12550840499) (lf 12550840499)) (node (lf 941365585509941392) (lf 1022420479572934678) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 8117540248023215046670) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 15436144742) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 139650057355316) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043033) (lf 1130504672680280102) (lf 136903762043033) (lf 136903762043033)) (node (lf 1729451534465302640) (lf 7969714100451206758426) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 55528894308389) (lf 963883575726948380) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 117661435084876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 5682236762817187397644) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 8117459193125526880288) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006739467) (lf 3539307) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 8486313016404165951532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 1130491476795719692) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175194343) (lf 5903651735997144842254) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 963865986829303854) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 117659421818926) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810643) (lf 1022418280818081818) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 6493974572352735019030) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537319477275) (lf 1135043454599921784) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 8043699250522946633782) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 1022435874480783408) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 7674674281662374150170) (lf 3178765) (lf 3178765))) (node (node (lf 56628540153895) (lf 16912449564) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 9372081008709192351820) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175128805) (lf 7674521151578461880332) (lf 16175128805) (lf 16175128805)) (node (lf 3309881) (lf 7674638259462424887334) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 7969840213335401267248) (lf 286739)) (node (lf 11879653543) (lf 1080962874132037662) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 125358687682646) (lf 14027399365) (lf 14027399365)) (node (lf 1117024664285675688) (lf 8191075021639542636556) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 8486421102795223040044) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 1130488178395004942) (lf 131405666967695) (lf 131405666967695)) (node (lf 958563) (lf 8117306060842591354894) (lf 958563) (lf 958563))) (node (node (lf 118209782161559) (lf 12483354682) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 100067638165556) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1130500274231050272) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 6936804516513626652694) (lf 1007707) (lf 1007707))) (node (node (lf 52228882915343) (lf 981879282806915100) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 8412634134196832010298) (lf 139100905971885) (lf 139100905971885)) (node (lf 138553297944780) (lf 1130517868296405052) (lf 138553297944780) (lf 138553297944780)) (node (lf 3408159) (lf 6789140497428692369440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 565253) (lf 3277145) (lf 7674737348549831868472) (lf 565253)) (node (lf 12550774955) (lf 14630469662) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 9371972930014716657754) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 7674674273965792755724) (lf 1958059) (lf 1958059))) (node (node (lf 783705509597364358) (lf 113258757996572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686381) (lf 9371981911925203976236) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 999877189246369806) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 8191183109130111352846) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1135020364855738446) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9298086853637220974644) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 1130506871569350692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104999932092) (lf 7969930271034297679894) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1335331) (lf 981884780365135900) (lf 1335331) (lf 1335331)) (node (lf 12685090993) (lf 138550948364346) (lf 12685090993) (lf 12685090993)) (node (lf 140202699579599) (lf 1130524466037358662) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375405) (lf 8191183119025716002848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187975) (lf 3506533) (lf 7674737355146901635140) (lf 1187975)) (node (lf 97318390292645) (lf 1144052852273938462) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 138555109113976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 5682272792713718054926) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 138547525812254) (lf 9731956877) (lf 9731956877)) (node (lf 12282388643) (lf 8855274920576303972398) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1022431474689376278) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 6051225692985136201750) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673615371) (lf 16643981317) (lf 32437673615371) (lf 32437673615371)) (node (lf 11585104750433446281242) (lf 9298194940028278063156) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1794139) (lf 1022425978204897318) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 7969732114849716273178) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499043) (lf 14362001436) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 8412697194487219961932) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 6789041407241773760524) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 8191291205416773091360) (lf 3375413) (lf 3375413)))) (node (node (node (lf 5033287691) (lf 3391859) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 6863008545114027376684) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 1022413881831981068) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 6936669404126758780942) (lf 17114718439) (lf 17114718439))) (node (node (lf 1728659) (lf 1135002772669693998) (lf 1728659) (lf 1728659)) (node (lf 12685090997) (lf 8412697177994545545262) (lf 12685090997) (lf 12685090997)) (node (lf 1777861) (lf 1022424877887946778) (lf 1777861) (lf 1777861)) (node (lf 16577650871) (lf 7305631311597431685142) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569883) (lf 95660598870044) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 8043744286519220420662) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956933029675210) (lf 1022439173015715888) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 7231970438291049119770) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120682653817520134) (lf 1144040757645852700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 119860592590926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128777) (lf 5903651734897633214476) (lf 16175128777) (lf 16175128777)) (node (lf 3473723) (lf 7969822193439333613606) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 7674728336952530599984) (lf 1204359)) (node (lf 12416524453) (lf 12482723870) (lf 12416524453) (lf 12416524453)) (node (lf 1777865) (lf 139652339056726) (lf 1777865) (lf 1777865)) (node (lf 893003) (lf 6936723446222775697420) (lf 893003) (lf 893003))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795094032) (lf 117659287601196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131406606491847) (lf 1022408384407977998) (lf 131406606491847) (lf 131406606491847)) (node (lf 974931) (lf 7305658328797149446158) (lf 974931) (lf 974931))) (node (node (lf 7896026202252887867526) (lf 1135009369739460666) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282290327) (lf 7600896326860307644468) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415303) (lf 1022424878290599968) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056411) (lf 8191183113528157863958) (lf 2056411) (lf 2056411))) (node (node (lf 10551960966121102950414) (lf 1144008871808172060) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 2089147) (lf 8412643141396086767674) (lf 2089147) (lf 2089147)) (node (lf 52232909938719) (lf 1022438074309378108) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178785) (lf 8117315077937450762272) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3440987) (lf 8191327247407931654200) (lf 581639)) (node (lf 11745452171) (lf 15301640222) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 126459138850916) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 7305757406889440149516) (lf 2056363) (lf 2056363))) (node (node (lf 927837190347636870) (lf 1105948) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8855234388183685070992) (lf 6715425586424339398702) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716465226405969936) (lf 1130488178931875862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1728691) (lf 8191201123528620867598) (lf 1728691) (lf 1728691))) (node (node (lf 1777817) (lf 1144031962157006934) (lf 1777817) (lf 1777817)) (node (lf 12416639129) (lf 8412697181293080428596) (lf 12416639129) (lf 12416639129)) (node (lf 1549287205854838808) (lf 1022435873675477028) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114783983) (lf 8191327228716233981974) (lf 17114783983) (lf 17114783983))) (node (node (lf 12013838499) (lf 918836583665713180) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9372026955618059157562) (lf 1597507) (lf 1597507)) (node (lf 139652943790286) (lf 1022438075651555408) (lf 139652943790286) (lf 139652943790286)) (node (lf 3522861) (lf 8191201133424225517600) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3424615) (lf 8191327255104513048646) (lf 1253521)) (node (lf 103915460059277) (lf 9371729710346070769708) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 9372063007504822370404) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 6789077437138304417806) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 837764097751072812) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 112161863598126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 999881587292880918) (lf 1728659) (lf 1728659)) (node (lf 7986798679) (lf 6936669408524805292054) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868939) (lf 16912449543) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107379) (lf 7527109351664846848054) (lf 12685107379) (lf 12685107379)) (node (lf 104576584825608357357961290) (lf 1022439172344627238) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 8117315074638915878938) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1080983764853276700) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963909) (lf 126457528238156) (lf 13758963909) (lf 13758963909)) (node (lf 13208400242012121219110) (lf 7969633027961332547596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408183) (lf 6936768495413189017636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 11142328842320922066958) (lf 7527109346167288709164) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 52232104501263) (lf 1130506869958737932) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718383) (lf 7969687072256372719630) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 981883680853491717) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 131953073193006) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 1022435873004388378) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131065) (lf 8191075027137100775446) (lf 8121131065) (lf 8121131065))) (node (node (lf 51131384569869) (lf 113254932398108) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 8412697182392592056374) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956382669815962) (lf 1022424879901212728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 8191201130125690634266) (lf 3260687) (lf 3260687))) (node (node (lf 8486285992611741450374) (lf 810742494416699422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 125358150811726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081637) (lf 7674539165976971395084) (lf 16712081637) (lf 16712081637)) (node (lf 3547567) (lf 8191201136722760400934) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7305739412282139934768) (lf 286725)) (node (lf 2751782949) (lf 1135001672419213342) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 139651802185806) (lf 5436416069) (lf 5436416069)) (node (lf 16712081609) (lf 6493974566855176880140) (lf 16712081609) (lf 16712081609))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 11879702671) (lf 8412553061706957799468) (lf 11879702671) (lf 11879702671)) (node (lf 122609573945547) (lf 1022438071088152588) (lf 122609573945547) (lf 122609573945547)) (node (lf 7583965233) (lf 6789122473134578204686) (lf 7583965233) (lf 7583965233))) (node (node (lf 12080840850) (lf 1135006071204577332) (lf 12080840850) (lf 12080840850)) (node (lf 11437512781245968597014) (lf 9150666020136072118318) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 52232641372183) (lf 1022439171539320858) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 7674593214670058078230) (lf 16712130745) (lf 16712130745))) (node (node (lf 18144022454287) (lf 136347495153692) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091067) (lf 136351656640566) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 1022439173552586808) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277079) (lf 7969930273233320935450) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3293521) (lf 8117504237917893689392) (lf 1597579)) (node (lf 1400875) (lf 13690830878) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 125358956118106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811083) (lf 7231916387398939181068) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3309953) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 125355869110316) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 1130506870092955662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 679987) (lf 7969786151448175050766) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 13690830853) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 8855274923874838855732) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 1130524463487221792) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566525) (lf 8191201127926667378710) (lf 8389566525) (lf 8389566525))) (node (node (lf 10625473221738958618640) (lf 1144009971319816220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139650460467374) (lf 8855419042361449857082) (lf 139650460467374) (lf 139650460467374)) (node (lf 52232641437727) (lf 1022435875822960708) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195173) (lf 7969786161343779700768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3277151) (lf 8117459208518689669180) (lf 204817)) (node (lf 33538393350181) (lf 17046683678) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 131956831289446) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 8117450174931155845132) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 98959536406533) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 7527091332868290822190) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579145) (lf 1130494776001740822) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566565) (lf 8191246159524894654478) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044376608787) (lf 1135026961925505114) (lf 17044376608787) (lf 17044376608787)) (node (lf 12416622745) (lf 131953475846196) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 1022413883576811558) (lf 16711885015) (lf 16711885015)) (node (lf 8523849841) (lf 6936696432321592819738) (lf 8523849841) (lf 8523849841))) (node (node (lf 1351717) (lf 13690830876) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8486430127586663841868) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 1022439175968505948) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 8191237162221244547104) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646761) (lf 3391851) (lf 1646761) (lf 1646761)) (node (lf 846773498580123812) (lf 7896017206044386557996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 1022401787203895308) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 7969669057857863204878) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 1135001673158066220) (lf 14027202705) (lf 14027202705)) (node (lf 11363716799950764785700) (lf 8486430111093989425198) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14698569875) (lf 1022407285701640218) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 8117261029244364079126) (lf 16712130775) (lf 16712130775))) (node (node (lf 981886983751221386) (lf 1080990363466727526) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12550824091) (lf 9297996782744185028662) (lf 12550824091) (lf 12550824091)) (node (lf 122610379350227) (lf 1022424879364341808) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 8117360110635189665818) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682631073957) (lf 15435874332) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56630687948871) (lf 9298185946023162839116) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 6124994649384040972300) (lf 16577781927) (lf 16577781927)) (node (lf 3178809) (lf 8191201135623248773156) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 7231970450385677025328) (lf 155659)) (node (lf 3825541157) (lf 1080959575597105182) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 119861129461846) (lf 14027399367) (lf 14027399367)) (node (lf 1080990369708572840) (lf 7674566187574735667212) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452175) (lf 7600977387255553949740) (lf 11745452175) (lf 11745452175)) (node (lf 114912858267791) (lf 1022399588314824718) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174948529) (lf 7969714093854136991758) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517438318590189256710) (lf 1135007170716205110) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639127) (lf 9372080992216517935150) (lf 12416639127) (lf 12416639127)) (node (lf 103367511432038389123694614) (lf 1022408385615937568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056315) (lf 7674638250666331865110) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 819749693805658140) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 9298239977124063477814) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 1022425979681292348) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 8191327230915257237530) (lf 3440925) (lf 3440925)))) (node (node (node (lf 873787397950750854) (lf 3490135) (lf 7305757431078695960632) (lf 873787397950750854)) (node (lf 90067113590792198824411146) (lf 14362001438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 138553095848026) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 8117360102938608271372) (lf 1958115) (lf 1958115))) (node (node (lf 81605370723237347941498886) (lf 95666571690012) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 139649520484396) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 1022435872199081998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023635) (lf 7305739393590442262542) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 981897977524863054) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750364184) (lf 7896134304032744914996) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8191327264458147414166) (lf 1022413883442593828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852565098911132447113276) (lf 7674737329858134196246) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297054836638023696) (lf 1080962874132037660) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1515697) (lf 126456320278586) (lf 1515697) (lf 1515697)) (node (lf 122610245099727) (lf 1022431477910601798) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260711) (lf 7674674284960909033504) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598041) (lf 3391845) (lf 8117540273311982485564) (lf 598041)) (node (lf 90673421238059478307651620) (lf 1135039055815114782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 136355548954736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 8117504218126684389388) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 1105950) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 7896044228741662457902) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360118928) (lf 1130506870629826582) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523817079) (lf 8191327224318187470862) (lf 8523817079) (lf 8523817079))) (node (node (lf 50029725442067) (lf 16107044869) (lf 50029725442067) (lf 50029725442067)) (node (lf 9150418326558640242840) (lf 9298185932829023305780) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 1022420480646676518) (lf 16711885001) (lf 16711885001)) (node (lf 211114689233008) (lf 8117288053041151606810) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 55528894341157) (lf 13825064988) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 8412679180088710447180) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 5903597691702104670220) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 8191246169420499304480) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 846773498580074636) (lf 8855247897879028072492) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 1022407284762116108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 6125012664882062114830) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237139) (lf 11677319173) (lf 1237139) (lf 1237139)) (node (lf 12685058227) (lf 8855401021365870575662) (lf 12685058227) (lf 12685058227)) (node (lf 1728709) (lf 846761398985261082) (lf 1728709) (lf 1728709)) (node (lf 17114783927) (lf 6789122477532624715798) (lf 17114783927) (lf 17114783927))) (node (node (lf 51129505521691) (lf 1144050653854679160) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504365) (lf 112162400469046) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733373595) (lf 1130522265537675312) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 7969822186842263846938) (lf 3195149) (lf 3195149))) (node (node (lf 30239724199971) (lf 17046683676) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486173379) (lf 117661569302606) (lf 127007486173379) (lf 127007486173379)) (node (lf 16711999717) (lf 7969669056758351577100) (lf 16711999717) (lf 16711999717)) (node (lf 3359035) (lf 8191147093527231856678) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 8117414165925346115632) (lf 548883)) (node (lf 12416524455) (lf 1135006070465789982) (lf 12416524455) (lf 12416524455)) (node (lf 1646789) (lf 131955757547606) (lf 1646789) (lf 1646789)) (node (lf 909421) (lf 7231862344203410636812) (lf 909421) (lf 909421))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 8855355984270085161004) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 1022405085873045518) (lf 122609439695047) (lf 122609439695047)) (node (lf 958547) (lf 6494001589552452780046) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 1026922978682372154) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 9297978767246163886132) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1022418281220735008) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 7674674279463350894614) (lf 1007675) (lf 1007675))) (node (node (lf 52228882882575) (lf 11543085084) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135011022429913260) (lf 8855355991966666555450) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826911) (lf 1022435875286089788) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 8117306070738196004896) (lf 3473695) (lf 3473695)))) (node (node (node (lf 122887) (lf 3293529) (lf 7969885253729721565240) (lf 122887)) (node (lf 11611234443) (lf 1080983764853276702) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 9298194960918998990938) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 7969822179145682452492) (lf 1859787) (lf 1859787))) (node (node (lf 927820697673220230) (lf 119852807454725) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 9298239971626505338924) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396576851988690042896) (lf 1022439170734014478) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 7674692289463813898254) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 14362402902) (lf 14563877015) (lf 14563877015)) (node (lf 12416639157) (lf 117659824472116) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 1022424878559035428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 8117504223624242528278) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 12214255644) (lf 2617548835) (lf 2617548835)) (node (lf 12685090977) (lf 139650460008506) (lf 12685090977) (lf 12685090977)) (node (lf 1144036915530088654) (lf 1022439174492110918) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3440941) (lf 7674692299359418548256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3539301) (lf 8191246189211708604484) (lf 1253511)) (node (lf 97318390292621) (lf 6641611587432091074604) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 139654620758136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 5903633721598635327502) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 139647037456414) (lf 10805715087) (lf 10805715087)) (node (lf 12282388627) (lf 9371783754641110941742) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 1022435872735952918) (lf 1761491) (lf 1761491)) (node (lf 8523800679) (lf 6125012669280108625942) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 16643981319) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104750433446215706) (lf 9371981916323250487348) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 52233044189211) (lf 1022431475763118118) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326211) (lf 8117306067439661121562) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565667) (lf 1080981565829988380) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931139) (lf 8486484170782192386124) (lf 13758931139) (lf 13758931139)) (node (lf 15369543845) (lf 6936615359831718608908) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 8117540257918819696672) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 7527091331768779194412) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 7231817309306648477710) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 1144009971924451374) (lf 10403111059) (lf 10403111059)) (node (lf 12416622757) (lf 9298140893534214635566) (lf 12416622757) (lf 12416622757)) (node (lf 1810629) (lf 1022425977399590938) (lf 1810629) (lf 1810629)) (node (lf 9372063017957162926262) (lf 7674566193072293806102) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 33537319477261) (lf 98959536406556) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 117659958689846) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 1130525564072607792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 7674692296060883664922) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952419553286) (lf 1135039055815114780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 8412697195586731589710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128745) (lf 6493947545257412608012) (lf 16175128745) (lf 16175128745)) (node (lf 3506491) (lf 7305757421183091310630) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 8117450194722365145136) (lf 1335431)) (node (lf 1384613) (lf 1080966172666970142) (lf 1384613) (lf 1384613)) (node (lf 1663051) (lf 8855473100950141190230) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7305658327697637818380) (lf 892971) (lf 892971))) (node (node (lf 94567664820362) (lf 3506559) (lf 94567664820362) (lf 94567664820362)) (node (lf 11216124826914660876304) (lf 9298122878036193493036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439662223) (lf 1130494775464869902) (lf 122609439662223) (lf 122609439662223)) (node (lf 974899) (lf 6789194530728616263694) (lf 974899) (lf 974899))) (node (node (lf 963870386017198214) (lf 1144016568389681157) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16577388711) (lf 7896044232040197341236) (lf 16577388711) (lf 16577388711)) (node (lf 119311441649815) (lf 1022425977802244128) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 7305757412386998288406) (lf 2056379) (lf 2056379))) (node (node (lf 10551960965571011592206) (lf 927837185984806940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1499311) (lf 117660227125306) (lf 1499311) (lf 1499311)) (node (lf 69825364451407) (lf 1130524465366270012) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 8191102054232423186464) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3473755) (lf 8191345261806441168952) (lf 1171591)) (node (lf 12550758563) (lf 15435874334) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688581) (lf 131956697071716) (lf 51132458688581) (lf 51132458688581)) (node (lf 1663147) (lf 7674692288364302270476) (lf 1663147) (lf 1663147))) (node (node (lf 1187857) (lf 125353386082332) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 6862999539014284247086) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1022405086409916438) (lf 132505178595533) (lf 132505178595533)) (node (lf 1126035161941164210) (lf 7305793436785970806798) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416458905) (lf 14630469637) (lf 12416458905) (lf 12416458905)) (node (lf 16711622839) (lf 8855419039062914973748) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486510616) (lf 1130522264732368932) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17114783967) (lf 8191345243114743496726) (lf 17114783967) (lf 17114783967))) (node (node (lf 11476983971) (lf 12482723868) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9372062984415078187066) (lf 4765294659) (lf 4765294659)) (node (lf 139652943757518) (lf 1022439175163199568) (lf 139652943757518) (lf 139652943757518)) (node (lf 3408175) (lf 7305793446681575456800) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3457383) (lf 8191345269503022563398) (lf 1384593)) (node (lf 103915728511141) (lf 6715425585324827770924) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 9298276032309361573990) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 6936651389728249266190) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 981879282806915077) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 8412634127599762243630) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1022439171270885398) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7231817313704694988822) (lf 7986798647) (lf 7986798647))) (node (node (lf 102264984453258) (lf 16912539772) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107371) (lf 7896044233139708969014) (lf 12685107371) (lf 12685107371)) (node (lf 104576584825608357357961242) (lf 1130525563401519142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 8191102050933888303130) (lf 3383707) (lf 3383707))) (node (node (lf 810742502202319010) (lf 1117012562409111580) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15369609413) (lf 131955086458956) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563297027211302) (lf 8117206980551277395980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 8117360116132747804708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 11879702699) (lf 7600896322462261133356) (lf 11879702699) (lf 11879702699)) (node (lf 100949364644900102929465414) (lf 1022424876948422668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 8117261024846317568014) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 12080021509) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 136351119769646) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775721031) (lf 1130522264061280282) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528305946681) (lf 8117306065240637866006) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478164998020239958042) (lf 245788) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 9298140897932261146678) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 1022425979412856888) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 7969876230037792391194) (lf 3293455) (lf 3293455))) (node (node (lf 8486322021408760414342) (lf 837764092583575582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 126457662455886) (lf 1646665) (lf 1646665)) (node (lf 16175112393) (lf 7969687071156861091852) (lf 16175112393) (lf 16175112393)) (node (lf 3178821) (lf 8191291208715307974694) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 7674674293757002055728) (lf 548869)) (node (lf 3288670247) (lf 1144008871808172062) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 9298239990318203011150) (lf 5973286981) (lf 5973286981)) (node (lf 16712081577) (lf 6789122472035066576908) (lf 16712081577) (lf 16712081577))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468655) (lf 8855274919476792344620) (lf 16040468655) (lf 16040468655)) (node (lf 114912858300559) (lf 1130524462145044492) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 6936696425724523053070) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 1144013269854748679) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 9298239972726016966702) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 1130525562596212762) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775325369) (lf 8191102048734865047574) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52229017165851) (lf 138546786844700) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665325) (lf 138550679928886) (lf 103916399665325) (lf 103916399665325)) (node (lf 1567303803656044572) (lf 1130525564609478712) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3293463) (lf 8117504225823265783834) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3408215) (lf 8191291214212866113584) (lf 1335443)) (node (lf 3154485291) (lf 13825064990) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 126458467762266) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 7305703363693911605260) (lf 811051) (lf 811051))) (node (node (lf 43433863667727) (lf 3342721) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 131952938975276) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 1022424877082640398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 8117360104038119899150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 13691314252) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136297) (lf 9297996781644673400884) (lf 66524279136297) (lf 66524279136297)) (node (lf 122609976533143) (lf 1022439171941974048) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389501021) (lf 7674728322658879438870) (lf 8389501021) (lf 8389501021))) (node (node (lf 10625473221738958618640) (lf 981883680853491740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1548473) (lf 9150566947541339553850) (lf 1548473) (lf 1548473)) (node (lf 69825364418591) (lf 1022438074846249028) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227941) (lf 8117360113933724549152) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3318163) (lf 8191246184813662093372) (lf 335889)) (node (lf 26941055082509) (lf 1144039658134208542) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 136354877866086) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194605) (lf 7674737324360576057356) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 113258757996574) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 8043600166933097791534) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579089) (lf 1022413882503069718) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566517) (lf 8117504219226196017166) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044376608779) (lf 15301640197) (lf 17044376608779) (lf 17044376608779)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 1130500274633703462) (lf 14564384921) (lf 14564384921)) (node (lf 8523817073) (lf 7231844337501482516506) (lf 8523817073) (lf 8523817073))) (node (node (lf 55528894275619) (lf 1026932871938015260) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 8855365009061525962828) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1130525567025397852) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 7674737335355692335136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 900812294652559494) (lf 3457387) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 792728653582860428) (lf 8043591158634331406380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 1130488178260787212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523735087) (lf 8117243010447808053262) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638256168252850316) (lf 819750793317302277) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 8855364992568851546158) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836819) (lf 1022408385213284378) (lf 14832836819) (lf 14832836819)) (node (lf 16712130743) (lf 8191048005539336503318) (lf 16712130743) (lf 16712130743))) (node (node (lf 981886983751221386) (lf 1135033558995271782) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12550758555) (lf 9371783759039157452854) (lf 12550758555) (lf 12550758555)) (node (lf 122610379350219) (lf 1022425978875985968) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 8191147086930162090010) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 16107044892) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9298194953222417596492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 6936651388628737638412) (lf 15503777959) (lf 15503777959)) (node (lf 3227961) (lf 6936768496512700645414) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 7305757426680649449520) (lf 286731)) (node (lf 3825606697) (lf 837768490630152222) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 8412697199984778100822) (lf 14564270279) (lf 14564270279)) (node (lf 1117019166727536808) (lf 7969714092754625363980) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745419407) (lf 7896125292435443646508) (lf 11745419407) (lf 11745419407)) (node (lf 131406606508239) (lf 1130485979371716622) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507124760752) (lf 8117288046444081840142) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517546404981246148614) (lf 1144014369970962486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16577405111) (lf 6863008549512073887796) (lf 16577405111) (lf 16577405111)) (node (lf 122610110882003) (lf 1130494776672829472) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 8117360108436166410262) (lf 1024123) (lf 1024123))) (node (node (lf 17044242358287) (lf 837764092583575580) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 7896125300132025040954) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 1130512370738184252) (lf 139103053766861) (lf 139103053766861)) (node (lf 3473693) (lf 8191345245313766752282) (lf 3473693) (lf 3473693)))) (node (node (node (lf 106501) (lf 3178841) (lf 7674692312553558081592) (lf 106501)) (node (lf 11745468587) (lf 1080981565829988382) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 139652607492186) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 6936804511016068513804) (lf 2056431) (lf 2056431))) (node (node (lf 81605370723245044590043142) (lf 112155286536197) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 132503030833321) (lf 9371972904725949218860) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 1130522263255973902) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7969822180245194080270) (lf 2023603) (lf 2023603))) (node (node (lf 1253527) (lf 13825531982) (lf 1253527) (lf 1253527)) (node (lf 94300641405253634983526424) (lf 113261777895476) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061571222) (lf 1022418281489170468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980590812) (lf 8117459187627968741398) (lf 16980590812) (lf 16980590812))) (node (node (lf 1297054836503805968) (lf 1144013269854748700) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1515681) (lf 131953878499386) (lf 1515681) (lf 1515681)) (node (lf 140202699612375) (lf 1022435875957178438) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 7969822190140798730272) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3424613) (lf 8191327249606954909756) (lf 598057)) (node (lf 90673421238059478307651596) (lf 1144046255204073502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 138554572243056) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 8117540246923703418892) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 136348502523934) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 102266258800686) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 1022424877619511318) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147495) (lf 8191345238716696985614) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 16107044871) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9371972909123995729972) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1130506871703568422) (lf 16711884953) (lf 16711884953)) (node (lf 211114555015280) (lf 8191075029336124031002) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 88253503491431971867082756) (lf 1035941170838618140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 8855401037858544992332) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426180) (lf 6124958620587021942796) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309873) (lf 7969930276531855818784) (lf 3309873) (lf 3309873)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 1022408384273760268) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16175194319) (lf 6493947546356924235790) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269907) (lf 11678048302) (lf 1269907) (lf 1269907)) (node (lf 12148170917) (lf 9298122879135705120814) (lf 12148170917) (lf 12148170917)) (node (lf 14832836805) (lf 1022420479841370138) (lf 14832836805) (lf 14832836805)) (node (lf 16577781975) (lf 6936696430122569564182) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025421) (lf 1144052852877934716) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 9298077847537477845046) (lf 33539064504349) (lf 33539064504349)) (node (lf 122610245066907) (lf 1022438073504071728) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8117396139432208695322) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 1035953265466703900) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 9150548944137946316878) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023753) (lf 8117243009348296425484) (lf 15504023753) (lf 15504023753)) (node (lf 3391803) (lf 7305739406784581795878) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 8191201142220318539824) (lf 77978150488493595035746308)) (node (lf 1384615) (lf 1144013269854748702) (lf 1384615) (lf 1384615)) (node (lf 14564335817) (lf 136353804124246) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 7674584201973245181964) (lf 893027) (lf 893027))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688749) (lf 113261241024556) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813078204559) (lf 1130491476929937422) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 6789149494732342476814) (lf 958515) (lf 958515))) (node (node (lf 819738705199775878) (lf 1116994971229945914) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388647) (lf 9371765743541136310324) (lf 12282388647) (lf 12282388647)) (node (lf 135804653084887) (lf 1022420480244023328) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 7969822184643240591382) (lf 2072827) (lf 2072827))) (node (node (lf 10551960966121102983190) (lf 1026915279751708700) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1532087) (lf 8043708259921224646714) (lf 1532087) (lf 1532087)) (node (lf 52232909938767) (lf 1130522266342981692) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490079) (lf 6789149504627947126816) (lf 3490079) (lf 3490079)))) (node (node (node (lf 188423) (lf 3359067) (lf 7969930289725995352120) (lf 188423)) (node (lf 11745452195) (lf 1117012562409111582) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 9298239996915272777818) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 8117396131735627300876) (lf 1859755) (lf 1859755))) (node (node (lf 7600842263877932630150) (lf 229381) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 9372062976718496792620) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 1130525561790906382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7969840194643703595022) (lf 1859795) (lf 1859795))) (node (node (lf 1319065) (lf 1080981567373705302) (lf 1319065) (lf 1319065)) (node (lf 136901614297269) (lf 8855401024664405458996) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 1022425978070679588) (lf 1777753) (lf 1777753)) (node (lf 8523735135) (lf 8191291199919214952470) (lf 8523735135) (lf 8523735135))) (node (node (lf 11208532131) (lf 1026920777309929500) (lf 11208532131) (lf 11208532131)) (node (lf 12685025441) (lf 9371972912422530613306) (lf 12685025441) (lf 12685025441)) (node (lf 122610177982670) (lf 1130525565549002822) (lf 122610177982670) (lf 122610177982670)) (node (lf 3457325) (lf 7969840204539308245024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384583) (lf 3359079) (lf 8191291225207982391364) (lf 1384583)) (node (lf 103915460059301) (lf 6862972516317008347180) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 139654889193596) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211047) (lf 6124994650483552600078) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 810742494416699397) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 7600977388355065577518) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 1022438071759241238) (lf 1794259) (lf 1794259)) (node (lf 8523800663) (lf 6493947550754970746902) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 16644104312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178115550791936065562) (lf 9298239976024551850036) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398212635) (lf 1022435873809694758) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 6789149501329412243482) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 14630469660) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 9298140910026889052236) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 7305550241306580729868) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473717) (lf 8191327234213792120864) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10403029131) (lf 3506547) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842871013457958) (lf 100067101294636) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 52232238784527) (lf 846753702403866636) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911023) (lf 7305604285601620901902) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 837768495797583924) (lf 12013723795) (lf 12013723795)) (node (lf 12685058213) (lf 125356003328046) (lf 12685058213) (lf 12685058213)) (node (lf 120960776290500) (lf 1022431474957811738) (lf 120960776290500) (lf 120960776290500)) (node (lf 2039929) (lf 7969714098252183502870) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 100059182252060) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 8486466144289054965814) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1022420481854636088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 7969840201240773361690) (lf 3211535) (lf 3211535))) (node (node (lf 127005875364007) (lf 1144046255204073500) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 8855419053356566134862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999689) (lf 6789095450437302304780) (lf 16711999689) (lf 16711999689)) (node (lf 3522875) (lf 7969840207837843128358) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 7674737344151785357360) (lf 1597575)) (node (lf 12416589993) (lf 1116994970222805022) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 9298239994716249522262) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 7969741114352389636108) (lf 909411) (lf 909411))) (node (node (lf 112159850864778) (lf 3539327) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879702701) (lf 119858310889516) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 1022413881966198798) (lf 131405532684431) (lf 131405532684431)) (node (lf 1007667) (lf 6936768483318561112078) (lf 1007667) (lf 1007667))) (node (node (lf 963870385950048390) (lf 1144016568389681159) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16577388695) (lf 8043618184630142189620) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415255) (lf 1022431475360464928) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 7674692293861860409366) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 11677319196) (lf 1318945) (lf 1318945)) (node (lf 2089143) (lf 8412679170193105797178) (lf 2089143) (lf 2089143)) (node (lf 52232909873183) (lf 1130525564877914172) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244321) (lf 6789194540624220913696) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3490139) (lf 7969876248729490063420) (lf 1237127)) (node (lf 12550758539) (lf 16107044894) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 136354743648356) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030763894587562) (lf 7969840193544191967244) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1140973581) (lf 126452897726492) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 98967723868206) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 1130491477466808342) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389599349) (lf 7674728318260832927758) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 14630838362) (lf 14563942553) (lf 14563942553)) (node (lf 136901614297257) (lf 9298140896832749518900) (lf 136901614297257) (lf 136901614297257)) (node (lf 12691900403601495359512) (lf 1022438072698765348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114718431) (lf 6125039693076896153626) (lf 17114718431) (lf 17114718431))) (node (node (lf 12013854883) (lf 1080966172666970140) (lf 12013854883) (lf 12013854883)) (node (lf 5570601027) (lf 9372080998813587701818) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 1022438076188426328) (lf 1859683) (lf 1859683)) (node (lf 3440943) (lf 7674728328156437577760) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3506535) (lf 8191327260602071187536) (lf 1646737)) (node (lf 97318390243469) (lf 6862999537914772619308) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 9372081023002843512934) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735143) (lf 7231799294908138962958) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 11543085061) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 8855355985369596788782) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1130525562327777302) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 7305604289999667413014) (lf 7986667575) (lf 7986667575))) (node (node (lf 119857170497674) (lf 17046757502) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685107355) (lf 8043618185729653817398) (lf 12685107355) (lf 12685107355)) (node (lf 104576584825608357357895706) (lf 1022418282294476848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 6789194537325686030362) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284316102818) (lf 1135026961187029020) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026932878649893058) (lf 136353133035596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 8190993956846249820172) (lf 16577847527) (lf 16577847527)) (node (lf 3473719) (lf 8117396144929766834212) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 7896044227642150830124) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 1022425976460066828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762097385646) (lf 8191048001141289992206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253523) (lf 12080701492) (lf 1253523) (lf 1253523)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1022438072027676698) (lf 52232775720983) (lf 52232775720983)) (node (lf 8120901689) (lf 6789149499130388987926) (lf 8120901689) (lf 8120901689))) (node (node (lf 85837127663781805736280076) (lf 125351036698652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 125356540198966) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605901) (lf 1022431476971077688) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162391) (lf 8117450182627737239578) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707362447494) (lf 918828887084204062) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4899528773) (lf 131955220676686) (lf 4899528773) (lf 4899528773)) (node (lf 16175112361) (lf 8117261023746805940236) (lf 16175112361) (lf 16175112361)) (node (lf 3195205) (lf 8191327237512327004198) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 8117396151526836600880) (lf 90119)) (node (lf 3825541159) (lf 11677319198) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 9298276019115222040654) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664420122824) (lf 6936696424625011425292) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 9297996777246626889772) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945543) (lf 1022439170599796748) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194289) (lf 7231844330904412749838) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447049751) (lf 927841587856785462) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639155) (lf 9298276001523035996206) (lf 12416639155) (lf 12416639155)) (node (lf 103367511432038939215151126) (lf 1022407286104293408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 6936768487716607623190) (lf 16711884985) (lf 16711884985))) (node (node (lf 18144022421519) (lf 139646432690204) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021045) (lf 139650191573046) (lf 139100906021045) (lf 139100906021045)) (node (lf 1567320846287601692) (lf 1022424880169648188) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3195163) (lf 8191291202118238208026) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8191327243009885143088) (lf 1597587)) (node (lf 3959791659) (lf 1080977167783411742) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 131956025983066) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443))) (node (node (lf 81604190059559036492267526) (lf 2013495301) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686383) (lf 136350985551916) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 1022425976594284558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056439) (lf 8191147080333092323342) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 1135019265344110668) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 9371783757939645825076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068439) (lf 1130525562998865952) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389500989) (lf 8117450180428713984022) (lf 8389500989) (lf 8389500989))) (node (node (lf 1297054836638056472) (lf 12080021532) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1548465) (lf 9371927876426256826426) (lf 1548465) (lf 1548465)) (node (lf 69825364353055) (lf 1022439174357893188) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162407) (lf 8191147090228696973344) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3514795) (lf 8117504244514963456060) (lf 598033)) (node (lf 33538393350157) (lf 1080990361923141662) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 138553901154406) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 7969885229540465754124) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 119855827861534) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 100067235512366) (lf 12282405043) (lf 12282405043)) (node (lf 1080978823360118984) (lf 1022418280549646358) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852564533) (lf 8191291195521168441358) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 15301927012) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 138550545711156) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043081) (lf 1022418281623388198) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389599345) (lf 7674566195271317061658) (lf 8389599345) (lf 8389599345))) (node (node (lf 55528357437477) (lf 1080976068271767580) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 9298086866831360507980) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 5534662810227242549260) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 7969885240535582031904) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138699) (lf 3506539) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 98967589650476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 1022405085738827788) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449731119) (lf 8191029986742780477454) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 819750798753185838) (lf 1204243) (lf 1204243)) (node (lf 12416622771) (lf 8043744282121173909550) (lf 12416622771) (lf 12416622771)) (node (lf 1777875) (lf 1022413882771505178) (lf 1777875) (lf 1777875)) (node (lf 17114783975) (lf 6125039690877872898070) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236557) (lf 1144040758250029158) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 7600977392753112088630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350171) (lf 1022431476434206768) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 6936804518712649908250) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 16643981340) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 9372026965513663807564) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 7305586270103599759372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277113) (lf 7305703377987562766374) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 7674692308155511570480) (lf 548875)) (node (lf 11342766245) (lf 12080021534) (lf 11342766245) (lf 11342766245)) (node (lf 1646791) (lf 9298140915524447191126) (lf 1646791) (lf 1646791)) (node (lf 1117024664419893416) (lf 8117288045344570212364) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452239) (lf 112161729380396) (lf 16040452239) (lf 16040452239)) (node (lf 122609573945487) (lf 1022401787338113038) (lf 122609573945487) (lf 122609573945487)) (node (lf 974965) (lf 8191075022739054264334) (lf 974965) (lf 974965))) (node (node (lf 84023517546408279848181766) (lf 12482723845) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 8043600170231632674868) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1022413883174158368) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 8191147084731138834454) (lf 1040507) (lf 1040507))) (node (node (lf 52228882915351) (lf 918828887084204060) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091053) (lf 112162668904506) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1022431477239513148) (lf 16980353229) (lf 16980353229)) (node (lf 3490077) (lf 6493992592248802672672) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3227993) (lf 8117414170323392626744) (lf 303109)) (node (lf 11611234467) (lf 1135024762163740702) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 8486529214475047567450) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 7305739392490930634764) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 112159246352412) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686289) (lf 9298194935630231552044) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 1022438071222370318) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056419) (lf 8117396132835138928654) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 1080977169327194190) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 8855364995867386429492) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 1022420480512458788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980590780) (lf 8191246163922941165590) (lf 16980590780) (lf 16980590780))) (node (node (lf 10805772432) (lf 837769590141796380) (lf 10805772432) (lf 10805772432)) (node (lf 1450145) (lf 136351925076026) (lf 1450145) (lf 1450145)) (node (lf 140202699612367) (lf 1022438074980466758) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 8117396142730743578656) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 8191345264005464424508) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1144050653250650142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 139654083887216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 8191345237617185357836) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 138546786844677) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8412553062806469427246) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823225868432) (lf 1022425977131155478) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147479) (lf 5903651740395191353366) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673615379) (lf 16107233392) (lf 32437673615379) (lf 32437673615379)) (node (lf 11585104750433446281258) (lf 8855473082258443518004) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1117012018962432152) (lf 1022424878693253158) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227907) (lf 6789140494130157486106) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 1080977167783411740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 119860458373196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13134604257418382426148) (lf 6493893502061884063756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326257) (lf 8117504229121800667168) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 9371756731943835041836) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 6789095451536813932558) (lf 16175194287) (lf 16175194287))) (node (node (lf 1466515) (lf 1080959577141149742) (lf 1466515) (lf 1466515)) (node (lf 103916265447589) (lf 119858445107246) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810649) (lf 1130506870898262042) (lf 1810649) (lf 1810649)) (node (lf 16577781943) (lf 7231844335302459260950) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237069837) (lf 94560953024540) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 113261912113206) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245001371) (lf 1130524464560963632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 8191183115727181119514) (lf 3293453) (lf 3293453))) (node (node (lf 88858040197222780681601030) (lf 1144039658134208540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081639) (lf 8191029985643268849676) (lf 16712081639) (lf 16712081639)) (node (lf 3440955) (lf 7674674288259443916838) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 7305793455477668479024) (lf 1138823)) (node (lf 11879653541) (lf 12214255646) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 138552827412566) (lf 1712329) (lf 1712329)) (node (lf 1007725) (lf 8117306059743079727116) (lf 1007725) (lf 1007725))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 9298086849239174463532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609439694991) (lf 1022407284896333838) (lf 122609439694991) (lf 122609439694991)) (node (lf 974947) (lf 6936723447322287325198) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 1135009369000722437) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282388631) (lf 7527109350565335220276) (lf 12282388631) (lf 12282388631)) (node (lf 122610110881943) (lf 1130506871300915232) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 8117396137233185439766) (lf 2089211) (lf 2089211))) (node (node (lf 10551960966121102983182) (lf 1080958476085461020) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1532079) (lf 113262180548666) (lf 1532079) (lf 1532079)) (node (lf 69825364451415) (lf 990895278759051324) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522847) (lf 7969741125347505913888) (lf 3522847) (lf 3522847)))) (node (node (node (lf 319495) (lf 3391835) (lf 8191291218610912624696) (lf 319495)) (node (lf 12550791339) (lf 1144034160575987742) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 9372081016405773746266) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056395) (lf 7231970430594467725324) (lf 2056395) (lf 2056395))) (node (node (lf 927837190414786694) (lf 229383) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16174686353) (lf 9372080991117006307372) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226540187664) (lf 1022401787874983958) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 8117414147233648443406) (lf 1859763) (lf 1859763))) (node (node (lf 1515673) (lf 1135024762902249558) (lf 1515673) (lf 1515673)) (node (lf 12416639145) (lf 119858847760436) (lf 12416639145) (lf 12416639145)) (node (lf 1549304248486510664) (lf 1022431475628900388) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14093884496544902529118) (lf 8117540252421261557782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476967587) (lf 1135007169977434140) (lf 11476967587) (lf 11476967587)) (node (lf 103366442483872) (lf 9298239979323086733370) (lf 103366442483872) (lf 103366442483872)) (node (lf 139652943790294) (lf 1022435876628267088) (lf 139652943790294) (lf 139652943790294)) (node (lf 3506477) (lf 8117414157129253093408) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646727) (lf 3408231) (lf 8191345268403510935620) (lf 1646727)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9371981942711529554020) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 6493929531958414721038) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 810742499986800684) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 8043699246124900122670) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1130524462816133142) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 6789095455934860443670) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073868947) (lf 16912449541) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104749883086422042) (lf 9372080995515052818484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905995) (lf 1022438072832983078) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 6936723453919357091866) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 1026940568519524380) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369543875) (lf 125358016593996) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219142) (lf 7674485122781442850828) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522869) (lf 8191345248612301635616) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 11142328842871013457934) (lf 9297978762848117375020) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 52232104534087) (lf 1022420478901846028) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114718415) (lf 7674539167076483022862) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 918833285130780677) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571364) (lf 126455514972206) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 1130517866014703642) (lf 1761367) (lf 1761367)) (node (lf 8121131097) (lf 8117288050842128351254) (lf 8121131097) (lf 8121131097))) (node (node (lf 51131384602653) (lf 102258473943068) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661785629) (lf 119858981978166) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224362949183415074970) (lf 1130506872911527992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 8117414153830718210074) (lf 3244303) (lf 3244303))) (node (node (lf 6715398561535624495238) (lf 1144052852273938460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489772093574) (lf 9298140911126400680014) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711999657) (lf 6936669403027247153164) (lf 16711999657) (lf 16711999657)) (node (lf 3350935) (lf 8117414160427787976742) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 7969885249331675054128) (lf 1204363)) (node (lf 1450153) (lf 1135009369000722462) (lf 1450153) (lf 1450153)) (node (lf 6107537483) (lf 9298276023513268551766) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 8117315066942334484492) (lf 909387) (lf 909387))) (node (node (lf 112161729912970) (lf 3178881) (lf 112161729912970) (lf 112161729912970)) (node (lf 97318524526737) (lf 8855419034664868462636) (lf 97318524526737) (lf 97318524526737)) (node (lf 131406606491791) (lf 1022418280012775438) (lf 131406606491791) (lf 131406606491791)) (node (lf 811091) (lf 7305703364793423233038) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 1144016568994218042) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 102266661453876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1022435873407041568) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566573) (lf 7969840199041750106134) (lf 8389566573) (lf 8389566573))) (node (node (lf 18144022470681) (lf 1026916379263352860) (lf 18144022470681) (lf 18144022470681)) (node (lf 2089135) (lf 8855401027962940342330) (lf 2089135) (lf 2089135)) (node (lf 69825364451359) (lf 1022425980218163268) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 6936768493214165762080) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3539291) (lf 7674737350748855124028) (lf 1368199)) (node (lf 6862972516324592599178) (lf 16643981342) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688525) (lf 138553766936676) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194661) (lf 8117414146134136815628) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 138546786828293) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9371756733043346669614) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595529) (lf 1022407285433204758) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121131109) (lf 8191237152325639897102) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 1026940570868416602) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 125356405981236) (lf 136901614297241) (lf 136901614297241)) (node (lf 1549304248486395928) (lf 1022439172210409508) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1148555360443678942) (lf 6493974574551758274586) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013887651) (lf 1144016568389681180) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8043708269816829296716) (lf 5033746499) (lf 5033746499)) (node (lf 827491) (lf 1130524467245318232) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 7969876233336327274528) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3539303) (lf 8191345275000580702288) (lf 1384601)) (node (lf 103915728511117) (lf 7527082324569524437036) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 1022395190134030348) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 7305586271203111387150) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 9298077843139431333934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022405086678351898) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 7674539171474529533974) (lf 17114800375) (lf 17114800375))) (node (node (lf 119859250946194) (lf 1135032458745249797) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399648923) (lf 102266795671606) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 1022420481317765168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 6936768489915630878746) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682362613922) (lf 1144034160575987740) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 5682272791614206427148) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 7674692301558441803812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929432590) (lf 1022431474018287628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 6125039686479826386958) (lf 1974385) (lf 1974385))) (node (node (lf 1482899) (lf 1026919680147488820) (lf 1482899) (lf 1482899)) (node (lf 11437512781245968695334) (lf 139649654702126) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 48934106488855) (lf 1130524463084568602) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 6936723451720333836310) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020038606860) (lf 126450682544156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685107381) (lf 126456051843126) (lf 12685107381) (lf 12685107381)) (node (lf 51133398229021) (lf 1022435875017654328) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211543) (lf 8117459189826991996954) (lf 3211543) (lf 3211543))) (node (node (lf 8486322024707295297670) (lf 11543085086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 136353267253326) (lf 5436416071) (lf 5436416071)) (node (lf 16711983305) (lf 8191048000041778364428) (lf 16711983305) (lf 16711983305)) (node (lf 3227973) (lf 8191345251910836518950) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p37114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ac38385ef0c06311c54185490266305c2cb86d30cba1c6c5d882930e161acc35382b1054e2aa457e8227222a07940f6831f17092a0e4ad9192928f0bf48844913827a23fe06f8064917717e4301860511760eac45d91b5175218e4316871b0d1a30fc4a388ff01ba099c1a2891315062c82489c36f236d23fe1a2834712260dbc47f496181c2019245dc6a70c0a180c38491ab11762ea48da86050c0618b434691af12c126560ce83b692c325844ca806491772ea48da86050c0622ec316871b122646a48dc8064917718b445d896100ca464c8dcc68d132b03841db48bb86e60dd44ca862d05621a341db80e1117601928dbcb4b06ea26a2541c379150546d63538349236704e438451b18d160eda8d7c6030c0a251e38b8947188146b62a185b297530e942fc8c3f0e2e310435386030c0a1c241b4862d23561a342a689478e321c6c5d489471846019426084c517f22f5c2cd84210c9a15f485a8153147146ae2a682b7128e01928d4c9132325469e83d87d8a34b14fc3b1c04f0ec620c28ced19d0ec1468e20381290a7e468625c919f905e467643b881ea3370acc03247a590ee1e928ccc0d700c9465e1d3868ca32b1c6438d815e907b150c29641618daa165c268855b107a211c3f9889b06a6188439b415f82c2007c0af4bef8b362fba8c9c2b7056a01928c8c22706e60d4a8c3c353230e15828c7c4db078e0fc20e6c20903994636119822f0055462e16b82d50855462638882c102a6422c2ad91878fea1fe441f51718dba45c2887c719221d209e43d88268c1313543044819908e20628c2c0e300c942be389814d0afe42ba8c1c7f90fe946063ee885b90da216a8bfd17b03da19843f887bf223145f68508882a2f70b048bcc713069d45de891863ca22f170488b517581aa02ca8b9c6330d6a15da8b8c107060945be1f185d6a2db0b548b5c4f522d30f4c0155167897612928b2c42508c9458e2098064a0d310a426a85890aed419e38d906706ce41a416a82d7225945863cf915f8ec6013a833c71b0c7608ec11e9066a2bb1e748adc8770fc9456610d860ea2af20cc3f4c8450fd145562688506a2a71794306475b8eb61ec28a8c66f0d1921964328628a29f19ac39f514d885e44f28a5c3e31d8544a638d86b905aa0b5c8948578910b101c88447558eaa221211bc2370c7945261ed8464a27744ec4134835912620d28a3c6652155427638d8159086a42748a2c71b047a05641b3514380ba01840d7506387de418a8a0c66d21c5441e0279107066144fe079811c89af135c26c802a8a630b5c35d452b8a621aac295513d8cda18f289dc87b112d44e6218842d0055176e2e085daa26f109487151358dd21cfa899c5c50b9207e2430c75b10c218a2898c813108e1eda3abc757107944be4438836a25b10d4894512b8106055c894c433005510ae21584270055132e2658836a24f009c0ae5125a23a225a891c5c70b9200aa408c86d10211cbe38d83830e5d1f0e2e190e28eb31d643e151218c9618a288fc7bd223b21ec42c511b845209d288cc225052a09d2837d06f0c51445e1f185daa22b1cdc8858274a2270ac413150998e2208a40a690990e6d444611482c106ad443e2c5872ca21b20d444988828f7f21b43df510b8f7e21b444c5109865e013c883c7e70ec721ac3b1510587820fca881c20f036a077a880c03f042209fc0fb50ff84be026a87ec8810f3543ee26d8572a1f303140d150f781e203bc35d50f5822a1bc408b50f38cde026c03c82390c7943c616382d30205418e3779062a1df1ab435c85288a1b143428a86baa1db04dc03250eb836a0772874c041078a10941f84fbb9f760ffc1fe8fbc9f773f142018fbaa1cf124c1e283f0a1cb10242058464a1c71c6c118863ca1c319cc86fc4250c79433601f90cca1bb03b408150db82b605741b290d98ade18f286bc0ed21ab04dc08150d38e32026c04e90d1845a433e214863ca19b07ec01483f4a197148c28f86baa193102c24384cca18f01042078064a18b03ec26a815ca187171438b86e70d754306130809aa17f03b41798102a17b098c04d47a391021e8a85dc20f007e06d40fd50b984fe00fc10881fca16f0d5c0cd87ed110e1e4285ac70d216615741a888350d2a1d6c441872aa1671c343f587f30eb61d5c441883d0ab6157434986190e5542c60528196a15f0d54351855ea15b1c543974347868e0d2403250ab8e1e1b5c39b50a9882e0192853c6150c361a941a790a590e621ec3f750a38e1e423483e87368f671ecc40790790c4e1142838c4db0e3241c42bc843307e5428644987eaa13f1c6426a857089971d5444a44c7898e0174265509d8d7215e2832d0650af141e63289078a1370e3c1335099a0fa0d4a83ac5bf0d8e192c83a50978e2a0e3c39750958f0221dc3bb50938de21aea848c4d5211f1c6421485768e631c54398508d8e1e051c1b8822706a5422e0a98356a113041c0ca508783ae0192842c71909b616ac2178570a1071c6426d85ab085e15e2840c1d920ff170c1ed85d4a0fb225483dc8870fd941e6045824ea0ef0afc1a7507583961742839c77310fe206a838c42f09b615e2837c88710c541b61608354a0d71c440a983529123224c44850698aee1ae41b350678aee419627084e30055418e2e2867503ea179a304c58b0ae1181e30380630c11) (ReplayFast.packedGroup 6 0x6347464c8d802e00640ae4c6f8cda12ec3464c378cda13043464c098b82198436d8c0898430c8416f4c0983da17623f5c2b104d51d6e3ad87ea97df16fc42485ce8fb71fbc43d87db06011ed643687b497d308a483b4a83852609d2524c4d10b2e156a40bc86d102d143e28786ba92730b6435d434f8e2608a41a7492985be213e427886d0fa9241e318868c91ff1efc3f848f5a14a1a92474c70f0e6d216642c887b102923662a1852891af21b44274773806621fc3b980a8917719742eb48a3896e06ac410886b0f3d1d8643b8761009d227e25b8749a33a013a385c84d10f62222137c8bb0e9209bc385862d0d1a180c35382b723260d1c8d9427f84fe07e2438c871196a32442928181191921c60c3818319721494682480f9226203c38448639a4e338464a8525031a32f2417c82d0efb21fc3be480f827623fa385c62d0d1a0e9c38547ed910e21c4352470b8c6e00ec3168041094a00fc01e86050b961acc35383ab063e1c2c6c88d77194635346c68ccb05fa11cc483470b80361acc38d82b103ba0bdc407444d88e613fc494426f91761d2430285cb0c061a9c31c871b0d1609bc384844d0fda006c1a281df074a098c385880f901e23641bc88f4901f0dbc1b988d68e171ac401e86a7008214bc316803f0c7200ec1488d95194635346b08d8d0e16332a3f6c6a7068e1c223b5c1a518421e02385c27109fe23a2226c60311761d24137868b095a17bc30280510176037407080d70982131437a86a70e120c8436186470b9616fc35886390e361c2c2bd872909ea0f2c1ee91050b9a00a4426884f10f621b440787d5089a34446348d1705e2077c6848265105d113639483210e361bd42268b8f068a1fb4594444d8e3215f42c18bf10ed6107422647e58afa2f823b5c76b1ad604a43f28c3703591dae19086390e361dac0948d9505e2077c1328d3b105f09145338a810fdb0afc170476b805a06b43cd879d110221dc3b5882f0fca32b46ca806905e202340ef82451a751f9638c87170a7614fc27b84010fc91c2e36186470b7e1c2c35887ed1b7e13d46918c8502520f2c88285cd1b622134200887b0a7e2224417872b10ee05cc17d47ed8e3216423f2c5b30fda36d22abc36f15010bee3ce81ac84df1a2c2f786050b9619fc37a870704de037407080d7098213142a180bb00a21c6438b85b307ee1fb46448d851ae636d46938cb5005a01a41068039024e0bec66e81870fca09b413885571ab51f9614c80a70f9a21143bd4557807207f40fc82f9005244241ee83fd1b510bee02882fb04da09c46ad831903f90bee10680bb00b2014414c87c910ee1f9419782f9023509be383868b0bde181436186470b7e1c5c38586b30d4e18e431685430a9a019401e803b007e227c148831f11da24244a486610db607b42ec8c9b1a923514661885710b209bc17d888710f6218c43888970c521a9426885570e6e24e244fc71912791fb638b87ed113e300c2ca8c18913f165c2cd8bea8fdb1c6438b8c2d17e2168460547498bde181445d86030c5a2a0c34687ed0d4e1c2431686390e2e1c644ad86b10c6e1c6c3a4839b14920a440fd80290042009445183f302ca16e444f8b5182660452524c6a714921c2259ed15b0f911d26353870912b62bf43a48a4981ae15340324a2f834628a687e876a8e931a9c38487170e32256c5148749145e153403284c1149209c48d68d7294931c6438b91ad196928be353870914521c5c359871b0a862fbc260806502660c7c1d14a298e321c5c35886a70c6e18b438d81fd063207e40148021004a059445185b907e6227e44f853317dd228e26080650a9216dc1fa84aa913f1c6438b86b10d4e16e41f98cb519ba34142998db5031a28bc52483e314511d2635387090e2e256c33f86f51a92351464d820d04e609bc060889f0e922284451886b108a1f2c3d0829b0a9a019406e80e1098213146378d0d18122fa409380a5011643e244fc71918561c2c33f86f5188e030401985bf0da6176442b8859110e21ec43188970e6e167c2cd874d113e228443f886b0ee61f2c054829b00e244823f6c7070c5a2a0c34685ef0c0a22ec2e586030c720d141a4833b0fda2cf41a3801b03be0e941314b3d8c5a1a3431c80dd074a099a3f6c5cb03c61fb438d891911c6470448147ed8b96078c2df87170e161ac4353806501ba13046a083f7167a1fb408291bf237a2d5c8d58b50a37f2abc8d58ab6967b1c6438b8b3d237a2a8455b859b152d46f68e091be967b1c6438b8b57167a166c5984d418d621a9c6a081050fda164c2948bee8fdb0c8438b870b0e3646f48df91c116ae2d4436987eca3830dac0e583a51a6146fe38d8bb08fdb46fc11387170e162e1418087d90fc2221c3fc87ed113a0d3c1b58b570cba1cda8dfc2bf05822c4a8deca87155e29dc55b86d70582197439b83012377225c8dcc87b0fb5350638c87170d621a9c8dc852f0b6635046b98c89048a2aa28dcc6b10d4e164c2968bee90e721ec43986a4a36f21dc41751b58f3246a643f8772986f20bc610c8770f392fbe38c871717de30dc604859518412fbe8d48bef181d46a62cb85a117ed2a0e54191a8a3571b4c32e852f235614b28d7c6d30cba129c25291ab8b260f7c39b91250bad46a635383ab0e11445642d87f095071c5c5418c54975322043b54a838e32)) (q (ReplayFast.packedGroup 6 0x2fa2917c2c90d751d261138354896b1d2425a522d80fa02e2915c23b245308f426b522780ee026a912c1d104c5488e2bf855ca4430fbc250521f8dce19c439f513ba276141a90ec7f9103d486e01082d8a15f1b842e283ef09a634342a190aea433135427a52178372076a90ac3df0bcd484e1e083f0a423476c907c4190272153a906c4d309e9482e10a81f6a41306f40fb5207a1ee0b9c08150af8d7614bc07a90aea40b03cc87a4865a3fa2192901c37b0e5520061e78801009d480644984a4a3ff13541ec858909e947ce371854700c6018402e91f2a3fb1d5c44d88e8a3f7162c39851f986d21caa352c7570d4947de03d80b0a3eb152c38451f3a18e134c29780eb022942be098811499bb1b8c66e8131022a42bc8f8c02707e547be1d290ac9057088430548198842134442b885d225e206441585610902063428551ed8c321caa8f5c7cd0ebd1fd63fa8836a3d30afc1a84bef83962fba8f3c07b017147962e191e3a1ee040a8f0c75f0f9a0a628efc1d905ed4436886872aa3bb081c43751db89aa16241ed84f4a3b30e7c2dd51d7821a47563be8752a3a71b8c2a48708a3a301ec05951cf8cf2473636f873ea3931b648e48898a3970a941518064a393216c43351c78b12427a8e2c6792269470e11483750e5645f41a951c181ae02da8dfc677226946be289854ea357163c39651a389a215f420f8558a33b08348845191842e078a8c3c21f0c1545be2108558a2db0abc1558064a23303cc08a50fd8292107c2ae50b78ebe1f3414d50af8a5614a426f8114a14f191c395508b81be06ba838c22906ad41b610f860ea0cb1b7c40ac6770e7d141640a88270a09363606a80b69b0b089442244a38c5e128a6b5c3c107e92fbe3638bee9a771c3c8d54d118e1e46ba5f4c2d722d9292601c919c91771c4c8c348a58e2642da449c03b21f90a7e14f8d6a90e3170c69d486390e2218a443c41f215d0586389816091031c6483246178c2e429a43fc0cd234521ee36c916e90f3010483848778e26422a43ac4551b1921be2e08d848e6f1c3c39b486d8dc63442435c719195921a63898be890cf170445d427f807e09fa432c70f149121563899190839b00bc0e6484d8cb644621a9c71306a517362df85cc8baf17042eb41cf805e073a1e7c031079d0f4601883d0812300b4048408d805a0232047c02d011d043601a810c821700d4085410f806a043a084c0350211029e01980a6815700cc05540a9806602a2056c033015907c601b81f083df00dc0f741f3806e07ca425c71320d90f9601c83e48bb317042ec4847910e212a3d7c8930f5d208644988548ea321ac3a847ab90d61eaa3e5c86b0f951de64358778900f21ac410480590d6201a3a7c8770e9d1ffe43b87fe8f5321dc3d4478190ee1e023fcc87710091f863fc87e08faf1fe43eb47b98ff21ee23cbc7f90f2d20ae423882a9027211c4094795908e1e523c7c8470f1d21164368864908321ec43c47d390f61f4a3fbc87b1099108e3fb8422901b1fdc42048018fee2002405c7f7114920263fb88088f9b21143e647ad908a1eb23fec8810ff91e1e44087868f4f21fc3d346a590ea1a923d7c86f0d4918a643486288ecf219c3144423901a108a3b2c80b084508ae3d7822a809f1d9c027475f8eca013a3aec75f009d1d4e3ae804e802b1d4c00a47518ea200523a7c74f0029426633290988feb1fd43fc889d11d120de2cf815306a21a8c38783530c4e1a6c31088e9112a221c41b856086af1c4c1ab43518e260d421aac71306a91cae386872a8abb1c442ae45618e2215822acc7110ab1156e388855a8abf1c442af45cf8b7e173a2e8c5bf0ba1356e01d8d5a96a300f45a85175807645d265ec4bb197909be38a826ea31f01048c7514f8e2e453a89ac717226943d601e90f4a1ff036c87f51058082441289fc03d227d43ee38c90faa1cf010487350eb841e43aa85fc137217d07de01f81f683f300fc0fc41fb807e07ea0ffc03f03fd0fd602083f487f301041fc43f380820fca1f8c04107e10fde02083f68e7f1c5c39f41fd807e07f22bac7190ae915ce38c85728af31c642bc45718e3215c22bbc7190aed182638c86088b1b163439841c18b9207021e4c5c7079102d601d80b4817300ec05c45e78b8a179a08bc03d022d046601e8118823b00f408e411b807a046a05bc03b016d02c601d80b0816700ec0594115807a04521b3c71b06cd17562e185d48e5b1c543964d73807635ca834c71920d145ce38c9172a26700fc89951bd82a642cc83551218732057a575caeb03da44828d6c8ff04f146761ff889ea243291c0838c1a95d72bac0838a0aa21707b462150fd816201f403f863ca14b159c0af507787ea171c1e386ba9b7f18d411e823b1b6b1aec6d8c4dd09be00aa6d4c6350c6602148914d919fca400417e8f069b1b120c2644d858cba17626b9c0d7090a356a6b5c22d01ae037414890bb04c9356e03f80b29a9300ec01f82909a8b19942d380a52156442c13c4d419856167c5204cdd99ba010429547378cc21b4c39b4d3b8b9218d40ef8264867f0acc61b433d867e0cf2688c33f02220c7a686c6e30a861c22684c5430a553376371852b0a5a0f1c1f94ccb826604c43844cbd8cda10942534cad89aa1aea19ec33d00c9006e02a801b03bd328e7438eef031a3d1264dcf4b1dee) (q (ReplayFast.packedGroup 6 0x1c1c307477380de1dca967c63b04c54b3622b863ca597082c01780350246457a964c54f0dc21aea963c0f90d75210e0dc81de86270bb4081430986260c2435d47798ef2210a962c07501394b0e040815c83e306cc0f852c18e86306295fc0690152023c5d48774a57b01cc06880b2a5771adc354831ea57301dc95bc0dd01394ad610b81dea56708640ee48098afa16044e1404f8f02042a009d15f009e1e0c404810d00260f92661c037006a330a958c59718454abe06080bf1f414ab603780a8a55703340618e80a5531ab435c852ca54f08a413b4d6b881235aa952c25d03b92b963718ae49a8b07b46a24ae58e360b241b386350d7514c6298858b15c94a3638d82cf21252b965728c4ca50f1b944354ae587322b9494f85310ace15ec60989e50daa4a341bf838116862a9460d888311224a5c943528d8daa0e5c57c9297113222543da875524ca15ec2c48bdb0c9a480c5a182c9068a0d9c17b82230462070c552837d20f12b9629883990af616ac572837f070231345a18aa51836220c448928d22170e545c04ae5a53e14c42b38395170216ac1cb8ae5112a1d5438d857b189a253c5fe89e515f216245ed864d24062d0c16483670c3a088c376910b1a894a8e06c80a0a54304bc08d529f8732313a94ec0d3016d4a6e03a815ca533034405045318a62309a94bc66511d10b863e982e0870f0e1c856528d989e49d45fe528b883e1142931d15f24c54a265a18c3b03962a92931c8310a790e261c490aca1fb1b949454be781e6045a5cfc2bd06012e4e0838300952708a483549f5859e1aea4e3c1c307961752298cb9f0a622f9c2bd858f24c6425c87e89f52512157434c861f083e2e4c4e38a9306e21fd287ec83f2306313c8568369106e2eb25f3d28d0af6163c5f3814913c92f9e2ae841f17b527d65f390fd13e94a363ab889b072a2e0462790ab0cca4a1e1cb8af8a4bf072c36385cea49f189c1ab4531973e14c2602c36f10d12f36372925e8a63154429885b7189a4a149324b9fa51a0be42a8857b249e0e6494b8c050b622e7c0a9858f17992e7e2bd8b9f09a24a1a602c71d24c6301294bc2f90aa2493c41f9183252a0b040a9835106d242b294ac399175930162bd8bcd0aba163c2108c04a5271b344395291871a42b2947c22910ed4a361ce8b80a5170cd4384528586763432934c2c7066a0bda933c22d04cd4986116863ca4bf0cec3845255a19612925e6cbcd0aba16c49305251858249a2298c53118994886265855ca3e707b48b851c5a27218f24d0c7c922b60cc2298c531184d1a961ba814d24a914c651e8531170215ec93189e524be2eb230ecdbf06cd14c6352918917021a94399924f0af614c44d0861d0d8a2d0a30ec70d1686279460982bd0292134430e855a93432e041cb837f05920d1417b84ef020249f408d90bb18262be46218107134146263a08c4a8d4b2e043528a4d0af64622857c6ed0d75337633992208d4b1a9462745318e3642bc26986e31a1a150c575852d06921714298811498371b143279266934307b478246a597021a941cc89a0935719345ed49a1873e15ec93189a113564942575cd0d0a8647cc66e46a5a49e2bac3524b0380e600aa352c39f0732487c5c091c518364a14386857b251220fc8c18bad02a6444435286bd16054a262bd9287a4c6156a942c4d11825471690f8717238a44d437491bf0c560e6494284d30a5a1aec07a926aa50b2e0427285450a821aec16582cd03fe045429983f3004602e40b292631cfa3d6c772818705fa3d341d68f6e95d71c5c92786df073e49cc1a2921f0e7e18ac1cc8b811a1a13942a686bb02360b2c0ff926302be3b945758f5aa507174c30552818dc2179a93fc2c106ea48ea0b0c14d02c149f6370926ca4f71b8c93652038d8a480a93cc375216620da93bc4d30a5d2b9685592750cca2b9293ac663215549ce36f926ca4e31934395526f8c9a4432936c3450e11306e36d86dd1835493e9278a3ca4d704b408a524fa49e3132934c83f0eae460c44d88770c4242aa927cc27249e16dc85785b88c3b1b5c41c875710e6226c30e90aaa3031b6c0f68c0923020bfa933c3790e5542be857926598961d0462750af9a1a42bc1a283a50e36057c9318cef16ab2d544f2526382a605244de50af9a1a1b8c8578349068a47948f9882a9b0b199c6c24bcd8aba156c20f84d117994986210841f1789497e160837524a945ee113837322f54976052866704ed1a960a982c10d49496e3d78882a2c345840d1524fa49e2e042bd8a4b146646261cc8a1b073e282c8c48980a4970c8468651898e1a05341ba924a932b0c844ca46a5a312156c31286a4a4b318ec1335155820e1b748aa447d88420294333847ca49f493c613525785820d42928c71124a149568598350a4a704cc08d524f8af60e643888b81073e27940a4924f24a3313457c924b1759493e62683751759493606c846696ab26ac5aa836d176d26ae1bd83751645268638889ab13e626844de815306de492e8599110a49313441149188a48f10942da5245842607f2921c05b00be06ba920d24106f60ddc559524196aa0df4535517782b2055c1b29176a47f0f4c27a4b3d967a0a6a91ec059099d48ee0a38350a4730d740af52379e72061c7655235825e0452919c1d90ba948c6113835297d31354834858902b2) (ReplayFast.packedGroup 6 0x1241008d5f1ac203fc09f4db589fe14e2188c5d30c1904fe09b90f70e060d2a024cd611abe513c7ec82031fca0c44169801f004a006401380490bca36d4a2940498676513c7ec82031fca0c44169801f003200946af8d61009236d409f4049a01a0be40758f07009a0124073901109fe4e9c086544f85f203ac783804901ce009ca2786ef0dca1bc409f901128a6403427f810d0efe1ff4179804d040200940ef85cb0ba6402c1dd83d0a8a7103c1fa413f827e514620c854ea89f0b4c6af8d6109b21aeaa26c4630139512e0648443011d5126035808ea88f290ca22ca410e8228fa3b5c12103021dac085544384420192a20c4d50aed47668ec80b6a87f042419787e90f0950f6034943b817a02a2a1cd2fd022d50de18b831d0d7550d620683f0a86701cc068809ca863117c04e430d81d6045a183c30d060e1aeaa17d2c501da01d48e3815ca85b086c863542b89aa15ca469c8d300c950a620a854ea84f0064032542583720b62a11c01700c90f0e1e183dca8431b8c37083f4a83f00e41dd8800a83b0b940ef541b84421832524c20b005e049c0668a48a8330bc486a541785e2435aa0ac07700f218f2a09c517280d455e29f9157066150462e983dca81f11d40c580a88b0f1ca42c35355841e4d52a06c4730151502e0c692aca81301a42218090a80f04cc5f3540581a2026a8dfc4d30a65200e06c8064890b1214248863c893b0ff41dd83e5079e1ff440144958b6246fa143c495093a18f213ec27d050e18f2a01c4ff021550061228090a7ff017c03085e50c1d4ff60998517022d4fee01b93f98ebe4fde3f483268a43048407481810ed6042207bc52101ee045a9fac4971ab54fce0798b50816b008c05a53f189360fc29f7c5b70b7610bc2bb41cf840606cc0e753ed89364742002c80522be00141f253eb81964d5a9f4c46b09914f9e07190a8a7cb00c4202915ea7a74f4c0b9816918c54f8e131826901b602729f0c6350b8617249e2809d00b6036c0ef82628657049c19553df80f6448a9eed3bb26d54f1631a93c4a7b700f401f92baa7b302fc65453c584d24f1413353d781a24f5603980b0a7a733b40b38c76a7a335d40b98c72a79f18d49b68266a79b00d485b53cb818a4f26035808ca78f362c0b48cf2a78b170c2e492b4a787018c0ef53c188c202729dfc031005e34ca9dec0c5019a31fa9ddc01700a202729d0c2f327414ee601b803319314ede03980b4a70b10349c253b58d1620aa9d9c8450fe20d529d8c07319254ebe6e1816b1a054eb61a8817b27571e3c3f953a982164e9e4178538a74b4374029936ca74704b40758102896b11c425a53a18b8617249b8539fa1421f429cec48b07e54e6e090810aa733032c85b5397807200d46675395813a4e4e00f8102a7231aa435a85c50b8e14bc296848707e54e3e20c860ca71b0d549c5c6270abd044e35486b702254e262e185c90436077a9c3c48f25790ace159868ca70b17142e3851307e94e0e5d4808c88bb117420883dca7030bf465d537f88be13d29bec89520f60d429bdc5c30b8a015c02a860aa6f34de46908c8302ce4d2c67e5379a6f2319c0b5934b18c54de60ba816f2696337a96fc0dd25bd4d5e3b09356a3d747ac14b411382260c7a9bbc0dd09914dd62d08a24a6e7169c5f553718432077a9b7cdb31b8213fc66d536d81da4dae03a9122a6d3170c2e2936780c2017c3055365907e460c1a85363882e1a2c9b0c0e309994d7e2cb8b9aa2a7103c8a947638ec614e29aec32f22ae14f290ed21d09654d6e0de82d8a2a708548a95359885e129a9abc79d0355084e10981faa6ab06d40ed535381b6026a9a8c13502054d3e90585e6a69b086c2ea4be9a0d20b245f4934b827243729a4c0db01c6119a926c0e124994d1e26280d908d14d1606991f68d131a2431e51298d7244a29a1c63b047608f4440534189a21582999d3330e55337621284bb19b94cfe2148570a67b150c93d533b8386173a99cc5c50dda49be26986baa347468c2be926e90f7170443d5337825e045a99ac2bd0dba1eba999c821110544a62bc843522514cc61f786ed0a514cbe2b6906685f71d8417d49f58dca27d2870c5c521c127d638d89f4a65b0764995c38b05ed4ca60638297011a4c9e5d487c6a64b19ac89a532390c21ec2990c21b03c54c7e86a8708a63b104c1ee45078d2a1a3c34991b9104e0c0428383210a6a1c2298dc7170dd64c6616386baa62f089c8bc4989844e262298ac1b503ed48a635c92f124520d9a989c6ad05ed4c460ec8262a61f119423580dd0c0217fc032530d84d6099c0e8823300554c2e217909ea61330240f6885f0fc20c12904c5f72412179a982d3050266045c5a88511062e4c02983c60500c94c1607a80f726014c0e07081aea6031c0435d52ff82de063495f52fd81ee03d435d52fb80e6034404d809d257a02c497cc4250cf6498287ac12d022a43d487886baa5ef056c1cb80b0a5eb18bc23352818c164a0430852f388b618f2978c2d504760d9a977c0cd103e12cc23792bca5db1e9c0f7826d01614bae01680c90ea54ba62f0851907e91a1620b84cf09531a1431e44a3894612a2973c60f25cb017c2a752e381c6133a970c0590a9d4b7e23084cea5bb037426652dba59a133a96cc10925af00440f752d5881e0fda8e3c429238d4b4e3178468a5a3)))) (q (q (ReplayFast.packedGroup 6 0x422287ac0eb21e94b9e20c92e6a6131b6c984532f8ac64cba352c5810d491fd62cf87f4a9730b0498b54b18ce252c24b0c03d12c14cae199932aa58f030c9635401818e5002a07c0c3281d52de2e19318a813030ca0450598866416295fc0bd257d52d609a9302a5a3088496845318b2614c2928c59f24a146263a191888623086c18854b3891e4702a0ec21928390c36096830ca823104ca0853cb82ce4f2a43dc65f10f54a9610b92a4a55f030c95752ab819e4aaa8eec6d323b949d62d3927490df1b4c43748678da6219a13fc21104fd44463899110a80b01cca025315841e4c529dbc0d1276d484e2049212a20b102488254b18dce4d3aa57c18703123ac2a3dc2cd28f552b6150926688fb167423e54ab8dbe453a996c59b0ab947f68fe855c8a770b1c199932c8a6f1184346404b8a6e012c29d54a981ba0282275c4170baa506a188c4130621004e27586ba800b00e427f80018026001400087830219529e01a81250ec1529683485b8a947035c24791d0a94319ec252549f82561d82004c0310ffe1d8400483cea93b036c806549b81aa47daa4cd0730965525e318863b09554b8e34592e320fe1842a4ac67f0535524e6c88a29945206b2a48c0dd08c24b12a47c13d2605523661687411855522e38383b6a91304f40d754878c62098aa42c6e30a654f9e10f93e6a907020c040863ca903038c10f868b057151fe07084cea8630374a18547d812a00aaa3dc2cb005551e601481dca8ef123ca3ac0d70991437e33690dea8e72204a38c157005525860978960a8df0b0418291a722f148be38d922ea8db0b2c1669138a8d7109465e827d84fa51a606a889288931074224532b858e4caa92dd203057a496aa33c6ab0e1151962e385c50d6a1aa4294946388160fca84ad40b01d24252a30d1a90efa02a40058108a5c30174970545d8cb609daa06c5c10caa2182a01c5750aee136c2dd53e58e8a31323cbd0890f2e2274855505d86e626ea0cbd05d032d42a606991d0a0bb1e5444d50598046009c270815b0aed40461b68350a01f0364806c075013540063a189e49ac3087c345916308c91c16119808488af3b2c82e847320b103c6098830b0229012602480eb1e0d012622b805f00c6357c6b080f109ee0124091812520024044382854e8093115c0248fd9a4860eda024c0f109ee115c031805f009240442a7805b00320d1a024c0492151364603493e4809303c427e901509fe4034013845700c613dc1f88487201e101c9f88e9d08de517401a81050092039c0c692ad0eee1e043b08109005e3f6410c820f1b214f9605e808ea6af095c31e40f181e23e7c921845681e303c4854c0ed1ebd03c6090803501ce06049cd87830efa1e640788121034d402e0d981ee914f4b3404e479f8062100c8af40f188ae016c024801f004e059c0b58e21202603bc0789357013a402c2308031201e0334854915e8a270eec1fe83ce88af039c07680eb01de03c47af8f070a263e7c453900f08ae3a7405f879f27ca4044a2680dd1c42059c3b581391abe358427b93010a9d4f963cf85131f3e115c74e80bf01d63c1c09080ed1ebe060401a804901ce009ca01900d281a404c279900b006210149f287530f0646a4a30540d817e04840c080e7004e05ac0d2876b0f3213dc8d483f108de4ab2a01c5131f3e115c74e80bf114e403c0758f07024203b47af8181006a0124073940308021e0c8af93e5005a402c71080dd28191e7e2898f9f08ae3a7405f88a7201e03ac783812101da3d7c0c080350092039c205841508224034808900b28064f943c14457914e403c6af8d6101ae5034805944d20221e7c71094630efe1ff422b900d077650cc2028439079d115e06b801f004e102c245943307e64edc22b867524c2026aa31c8a7201e035ca26901101d63c1c2898f9f024203b47af818101ce009c085940309ee13f4806901508164fc23cfc0eb1e0e144c7cf812101da3d7c0c080c502ce1e7c0d2544d803204e420a80648f3f5034805803101d63c1c2898f9f024200d4024879d0f3e1d849f283fb202204e4a13540d914e403c20880fd284d28be517808ea6af05aca269012914f4d5c018900b0a263e7c0758f0701da3d7c0c084f3202605ac4535357804e03bc07890a90a263e7c06680eb1e0e04840768f5f030200d40249356a5ff103403252c780de5032854c3fb07fe40346af8d61080e4b1c808451381e203bc00c80271abe358409a90a9201e450ca1388031c42144c20383ff20224b1c806451381da3d7c0758f0701a63a740c6806b005a02ec01a80490a264034239940d25fe1ddc8098761024a13bc808451381da3d7c0758f07031a00b401a804901ce009c2899011024a1d4c8d4877d28c34ab4085846f09ee0fc2289c0eb1e0e03b47af80f101de009c6af8d610a26405423a92ff09de404a97fc44525fd1c1638290f6a8bf04d40d750a9826a006407090a8a8bb5174205900f0192030c7108e9d09364af2a2ec3f1090e4fc480780c31d39516e33f84c6a78303749e05459891e035c059545780d6512a7f2c4750151144e206813d0a263f92a2ac13d289f03640d753a7898a0f72974c48b01654b1e97486ba9fcb4b241fa40fb81f64b1a18dc6ef0c1901260249001040e3f9410080251abe358487b85e3063607ea84ad095021104fe09e88028093) (ReplayFast.packedGroup 6 0x55daa78c22906e2022c14a91790eb653c2af8d5d3044e022c32887f110221ed4a8e90790526070c34685d5095a0f2c22955ef885e15c2af6c2292bc542be2e290aeabd7053451855e98cda51aaa98c71b06ce1adc86f538b85821c440a995bb2a624e2aa84c5af085e5424abc55e784ce539caf2c41726ed578e8be9178abc30dcc8bd917da2fa1caaaefc95d0e82256aaeec0590571576e1a1834123260194262868cab8f0fa41e453e5ab8e4f9462a55d983da23b2aebc13b035d57561708888ab8b0a74ae250af89b642baae9c371297156fe0f687ef23720bfa0d4c02502b5069e26d85ab2b7e420a021c1a7008606a2675c29f2b91047697e811c905333ac41455c3ab862ec2ae8d43304c9573e88895cda22a3022ae5c147148135161128d44ab93105c26455c78dea1d1c93255c5845a4c42ae1c74117654e2e9c58356ab831c4c1138eef883a3bbaadfc6ed07de4cc49f98532ab7b07b436648f58c4e188c47a8876ab770b040a98be2ab73192c3b355b7854e31baadac2b118dd56ce875831eab630afc171484f8396497c42782e2a6fb198c0a385a726fa23a29cfc2bf044e072c1aa939f05c545461539150ab5f051c84693aba75605fa946c4db251956b6a41815aab57226c94b55a9900e12caad3c64b2b4b4c5c0e594baab474284424552d82a61c4c9478be30fde54b42b055a18cce1074430555188425542a7dc63104cd1d963a7876487ab53ec1ea83c8a9a3533ca688570ab3f165c515559d82a642cc549559b97be30042588c4cab27564c5945599a2060a42a9cc2d12a71565e95e8290a9b308b4a6c4391872242b2acac62f2b0d564e5a184b11659564604f94e900f215daac7d4a92a021a32ac6c5ad2649562e37486baab130ba435d558789b616b42bc558591221ec230ec6ed0c39560e2d28c0aaac746a405653758976558caba5373a6e616949ba5373a6e628aaabfc6652afd560638c866f21a1132e265916eaafb55f4ac085a70b3e2fc2ac0cc2d0b3a300aabfc66315c155f65218a310b36289211bc66f046d49863379260a8d751ac637557b82b2055c89155798b5e2052abbc5ad226955d625d9524aae712ecab8c42508cd47568ea810aaa47520ca91556fa9f64d3aab6c5930ab155ae0698892aad301440155567836a0992ab2c42908d14a4e2e092928faf1f5c4475563a80a1292ab0d415013d557e02d860c889f12b4227555da9a6556e31986baa9a70b2ca695559829a157aaabd47b0d755556217857493bf054c0a389de97271b745c95553831a3b32aa8c6671089553e01f80410bcd55360f787ab0f05552e326841f089d21360f6884c84ef06140c185590c4e09daaa4c1b503f11b3632a86cd0bb128be03580c502ce28baaa3c17f05c61f4c3c54939804e00a449c444989621122aa2c85b10f5550e32585ccaa831b342eb553f8b82197c422553d89b61aeaa9dc02907aa53baa9cc2d3005554de3138352aa6b19ec217863c83eb1bbc0fa831ea71b20d4850938caa6719ec25055318fde54be2af952d8c4621ca51bc14d146d54ae13a9529a23e1762a93c8ff24b92f8e3898839107e21cc8c1862506ad22ee0a988ba90330f8c40c887a93bb051c0a989dc8c87008c013815a8c7f190c31f8be2aa4b1094234552381f60592a90cfa52a3f3a940c38f0caa3b022c328824caa373e9c79f818f1dd13bbe32888449d0f3a1c0c98eeeaa333bd40c98e8aaa2f3a1477681931f7154567468ef703263f5aa89d5131e46062c72d55138312061c75c54afa95e3ec477581931d0552bea578f1903163962a88cf411f62063c775550f9c22372c0c98de0aa1b08c4164838506cd542e0c58e56a6874d0c8948366aa131aac2bc445988b218f27b4cf691c62059c7d555079eda3ebc0b38e34aa0b107c2af5503a82a02729f1d3e300ea09a2a80c0db014153fe31784649f3f3adc7db81871e4138867108f9ea24f008c89354fd9e7e05b47014e219c42059c7af54fb80820fb401554f981ba4032900c6310c6a18ec90054f7810601d423454f5a1de2d4429954f3a69a183a0bdc57b02f553c6322824ca9df17549a681da99d7216c2ed4c7598ea53a467554ed883e18a442291831076221aa75c7570ab953a603a809ea9cf0ac434654e584520b040f694e385fe09d4a70c7bf0fb948961179224a9bf479c05c807d06cd5376096811aa9b70b040a984d111ea495aa6cc2a104c6070ca6a54d7885245daa6ac6470d86173aa69c6b9059a44b42bc54d1886a00aaa67c4e1086615c2a66c42921c5532e83d8356a99308c413154c7a9824bc29d9c7132765531632485bf039608941bb88610f6241e2a61c40f07e145062179140832f19942d380a5032e23a295ac269256a099aa60c021004a0572a5fc70f0cca08a442287f110760d5c351855ea6470a54112932304994856010822f27c511fe40b87bf0cb6029492e82790d06079490a847ea97b0afc1b6923aa62f0afc1b59316a9771b1c3f888d70b9d455e0959156a6bb04ac9ae52db81ba4b6a983c603260d4b262e292c8800300d4000461d8e3618728bbc71b22ed34ee2e08d3a9a231704688400588020012971c21f25c54fde10593f6a83f0ff4a0f52098d5a482240cc59d103136fe38d8dbea0ef010483b5095831a42523b5c0e90ed51e5e2d28796a6bf4d7c5d050898b4a)) (q (ReplayFast.packedGroup 6 0x584e212961189761192b07d1c70b86484428691daac1b027ca74823d06cd574600f95c580b2040a8b7c4d10b2a45ba945c57f25151bfe337822d0542574414844f989f21bfaa9ac41f108908de38d8236a19f1c64a9a4be98e32433a00ec01d17d150761c595c48b431b542d050af8e3242ba31fc6410c7d497e325925ea5a3106496841b98372507292dc6c524b54fee01793fa9253192c92f81cb125145f68be9256ac130db41b88a6eab7b4ea488a95bcab7f0b04adf93a8abfb105426455278452549c6024989804a08fa41cc2291311189641c883f10e6460c3128354abe308a4a9393a8abc3193caf055e58cd6539aae5c217076d5566a0a82b126a552ee160818106ad4c46158838b2466076498894870fd608cca1894e6a91b1d6c83c53b380b2132291dc2c124751d663ac8278a1df1c5c37486bb0a6643bc09992fd02294ea6160834ea64f08bc0fb52b987820f726d8d07b225e36c295bc66d09493bbe3318eeea1a34c9c14b46758e32171433a90d0a38b19b48e25293824a4ea2927c4f507b24ada808c14d202136c69278560938f18bc23546f9938e41e235fc713044e19144224617828e28ca265d6090b36132a16fc6170e820b7c39986d105824f94aef89e90d7e30ac0a692931b621be4ae9925706ae4444554836d04462bf41588b4704ce098c8a881d70132130c95bc10100c91be63f891832662216c44e8c172c1223a460085930df14a4e30b874113d21afc615814d17be107c2bf8d4124a2290235fc6170e8227a439993e505be1b4437a82c10d7e41a48e381410b2636c4474889520f6574c92b835722222aa41b6822315fa0ac4ac08b4704c645442e285c32147075c261860c9b6319943318afd2b6e300235fc6170e8227a439995df27ca0b7c35f95d315520c946d8866d067e539c25f821b00ca2904a5e8101168d36c6399861727ca1d044f486bf2ba62aa415882df058229040a383572222088c57e82672bca454261fc2b10c7618bc21a8267256e539a35fc6170e822f7c26a87190e664f9416f86d1069a0be43f887ef0fe6235c8dc878f0f2a4ae4600842f1b620c940e186bf187e170c93083a29b632f7c4f48aa9011629040a38a4106e210bc39982c1069a0be46d890a30cba311c0d38c17252642226d8c2c1069a0be42c985710af605f40ce81891b614ae68c1889d0c2e1d0493a8a408d7f1afc32485cea4a349442ae5293820e06746d8c301064236c2910d6090b36488266ed15107450c96158826b290e0c9230bc2df21590c9613192b929cd0b7e30b83690e661b443a082df27ca0e2c55489e929721fc43f9885b0eae4ecc6008325185605349988c1725262f7c25d915115fa1be42c990988df312ec212866d19ba128462383df10cd0c9630b8741276630041b482df07162aa4a5c87f30f1e27a419290852b9615ec2c4948d17bd0c9630b8741276630041b482df07162aa4a5c9183113a1fcc3ca87ef23721fc446b89e912b2255c39993e50e8a1b441608c172976164c4748a410c26199432e8147020e42240d0819f15fa311c18082a70bd20c9437c8c6f187e2f7c2e695fd079a4782a5dcc01085e135455494b90fe61e3c4f491c70ae215e45ef857b02825236045817ea7670da43a0861705be0e2c55494b9230622743f882270e664f9436887130cc65824474948d0b26471c5ef8eef0b7e170461f85e9188d4cc68c1889d0fe61d5c268859711d2187c2b048418a5a1bb488242e181fe056a16fc7410e8a185c62687410c2e0da436882c127662d1c55483230d820ac44f494bb067e31bc16f82e118550b7e30b874113d20da416084d505be52f452042df8d820c8c3a086d10fe21fbc8c1885b0fa646e4420889d05be0c0437f81c3266216ac5208107182d4cc629a842f0e821b442bc92c504ca08b457e8665181223a462384fd2662305aa5dc2c113d230049be8a40a767185c1a6824107252a7e54f814d132d4a4e2bf814d083e556434f855e8c2f0da41c7838d0c2e1a44360872d0b164a4a30bc38f0e8a0da488786170d3e4ecc6138aa513ca52e48d587f317b61d5c2bf9558a7670da41c7838d221e185c34f929306460b048d5872d27662a744c982e1829a0d4417087eea76715ec34f86d10e26089ca5c87f10fe652ec3ab93b32be2107c3289559108a278432e960b8bd2278aaf8cbd70bd22f6432e87f5144555660a682270e26107c3289558a76752e43f889d518462f3caf886530cda57045f852938582269c5338b372356053411394b916521fcc2bf841f0ca21d5c94993b2aab353b4949c7350ab9185e3a286d10582185c61389e523560534b058bda8c2f0b04368838d2c1e46ac396857b0c2e2a744c98a8f029a583230bc6d106d20b0430b8713297256943f787f310e64a4c3ab86232c2217a4612955913c55846611955913c1583e4d38b3723560534b058b28ac1b107c5f1855eaa0b0534a82560b97c654162bf9504a1a75054869552f829a54baa5dc1cb0c9652eab04c6630b3623a22d0c6630b4223a2afec2272bfa574ab03d5ff076d58163328796ac0738b47d481671ecd58061168290abff016c02c834aabfb1d6ca8e425184a218f2afdc75b049957e633783a29b630edc15383a287ab36c421583d5005557de1188266abeb1bb429655f386ee089414a951c973f0c8c5cf5595ab2a) (q (ReplayFast.packedGroup 6 0x101c2798f24ab430e5c57d866518ea226446b801d154e428c92f8c3ca78703fc01550a38bd24cb48519668a65b0e5c9e1888311224cb4a6b53c386fe2d141c18c5113ce03c400e8aa71842306c5ee858120d230a2996cafb0cca31d60788395147e2e0c93a90ab17fe16942cf8c15210630a261fd41521fd03c61ae8365187e30a44f3895502ae0564891801d154e1c6c1cc8395072e314c5c186d72b5603c40458bdd27862bec51f814117fe479c2d380a5032e3ae40ba85671d6d03c61cb8afb072a2e0c1cc8c5306c630fc6148a3f003a2a9c63a80f117fe35148578c4481e3007461f8c2902b2055c1ae932d03860e541cb93150732314c38795ab01e20d944aa91230e364f0e86f93c3189531d600e8c3f185205640ab835d265a070c1ca8397262a0e64629870f2b5603c457d8b8306ca25548918a3f154e1c6c60a913f0b4a041c7918de50b76527486f8f07052a312a078caa715f608945c189e702822f74a748c750ca241e470c80f10f6207b471695a1188a0bf45ff8de5034e44faad5c01d154e279c1be837718a24a445a2532d86c60d7461f8c2913ce055c0ac801d154e1c6c9968bdd29d2022c1ca8397170656ac1bb8b452cc20bdaad5cb83147e03c4716926b1bca56ac08382fd2486305470c933903f903c607883ad2b55598661f8c2902ae03c400e8aa713ce2f7404594e906ba05641cb83ad2b560df48fd8c50ab5728fc7038de5020e06240c38c151c82374c2d580b8a65b0d9461f8c2912aa055c0ac9123147e0074553871b07320e541cb8c5317062becad58c4b17d2437c334932d17fd56ae61f8c2906ba0e6462993c38e861634628533b859e0ccc1bf82f6a65b351462252b59d52061c7884c3fa9ae59bc61f5117a3562f7261fc9e7028230fc3978c50987f0074553864f06fa160434c88830e561a4c347855b072e1d5cad58afa8d3320d4448855d0ab6187c34c88e89077197c88b47c3acea1caa1c4c4212659007600e838918a100761ca8a3f13ce1f0c61481490b022e0c00e8c3d10762d1461f8c4b0732314c36b859f0bd2311432e88e9112a44bc3aa855d0c32480a3e1c7c3214530fe3a194d68f87007461e85c3256a314c33587c3299a0e0461f52b5803a30f42e1914117fe279c5c18a3f10762d1493a8899112a216c3aa8c2117ba5334ac0866922532bec6048c449843160c3269202803b0e0451f801d18a230848fd8c28803b3084614839517060e64629801d17ba192441d8b4512aa44a40ab81592246279c2c192030e8659da894cc2118520e545c1839918a61b5c00e8bdd0c9220ec5a286c70b9608c44aa92f106ce0e5c89486b715f6164c94b87431132312c46b82b122824ceca64826727864dda610c39517060e6462986d7003a2f74324883b168a167c1cb8afb252e22548978755184231442be920313cd308639889e7029259b200ec83b168a1b1c11889e7215a31441bd839918a60e545c182bd0dae00741b3839702822bec3a18a3f18960ac463794c917fe070c93a8197112e06743e98c21076d00761cc8c53072a2e0c36b89e710762d148568c5106f6191c38686c70b9616fc11889550d6e1ae416a918b05ae4ad487180970ca600ac00e83d318520f242c083df0e56496c44584d111ae205c60a83e917fe10842cd847b2cc24622b3bcc4b11064504448927517fd20ee41d839118a2428e8c494d69077535cb3b8955070a428cb1b8c29107659be2cf8a3e90770b2438d967712aa0e14851963718522f744f3857f2a1a08c49f181d9187a0504b37841f0aba20ec3ab88d7113623a43328afb070e536462856778cd6314c3348c450da619b45ff866f15f628fc2d392971132216c1ca8c091705428e85194d78732314a851c2c90e3659bc8519221a12e3142851d50d12aa535c61489e7070a160491085c50b860ac4a7390a329914886a86895529ae30a40a082310e36437c8718bff08364882b3ac58113cd59ce1c29636ace308a41ba946eacdf1b4c36a8c4526723052b36c57b0aba107c2c78bdcaa7b1c64a9e566b844e45e41b483732cd342b462856678b4e23a2b32c39d1715598e118838504c5597e389965eacc312b499d456189a2054c2b0565f8b3a55460a984212aa21fc441d928f0d461582b1bd6372a1959761ba872aacb70dcc4cc56598852539c346846700ee4d4ab2bc225028e0dc41a95655828e0d5229bc63100ee43fc29b565386fe0e8ab28c37f06cd02260d0808902f9593e1cb899c914704a406688a2a2bb03b40ad41ad824e06b48ae8326ac9b2ebcb25c37513cd3fde8098eb704e23fdab24c22520dd591e1c5933b85624ceca435551845255425f1cbe30ac1521ea43868cac8b20443c6517d86ea45f2414c8290a1558fe1cc839f073a2ebc57d963f1705590eabc8c28ac83041c45248198db22062aa2d545107558fe0a99110ac7b16bcb1c563b8cde2fa2b1cc42f0af158de1b2917727c60744895563581a602c2432c59710c958ce3e982e2ac6319dc250562f894258b620683f4ac5710bc2d78570ac5301ec0ad5627891a18f2b12c3cb09e9588e1588266ac43150c2da416580f60592a21c4172885587e96984ed25e920f6269883cac3b008401281628903205c24052d98f021ea496c561b80d2029ab0cc25b26a9585e08d81150dc64bf2b0ac13521b91ece04586510f65) (ReplayFast.packedGroup 6 0x1b4c4744675ac561aacb2144538db656fa1c4c38918a2279c88b841f08a6314c00e8baf029a15fc33a458d8b3a157223bc22924ba23fc835445388a62a9c1c4922088a7114c1c48c51003a2ebc1139291168a0afc1b5858d08ee1c7c5ff868f0fde45e238fc01d175e0e2462881990eae28fc0a9859d2cda1cb2347c01d175e1c4c24a8c1509a221cc36e847e8b1b0e24628841f222d11de1c48c5103321d5c2e0869f188a1cb490f857b2ad9114e0cc8757003a2ebc349847708a62f7223bc389235631421c4d675147e00745d7838908ee2d141b782bf02a6163444190a106a1163600e8baf02a60e2423b8b4506de1b140cc87570e56186432686410aba2f74625859d0b190e2655389e7071211fc2c0801d175e05341c48373044e212c3f890b310b6164c90f839f22510e26b3a82751896314c00e8baf06e606643ab8c7507122ffc347861f083e2f746378293054e2bec42a87f121661efc2c992a7014632f2347c64f06e6089c2af86930d46578a33ac1990eae59bc2ae458dab6a2ffa23bc9e70b0200745d7814d06ea0e2c38e8551147e057c7bb8591210230f432386c30e56220c85088372c7e314a229d50513cd113e11483528897114c30c844a858b46248a88417095a08b433789e7056200745d794ad04c6021c06e821b077e0b14614814d0b0246240cc88130eae0e245ff95b52a962f721dfc5c50b861832162c71921a50b0e227915083eb1344a9641118b4a2ffc8428c1480db09d46258c6f17fe01b461e86470b7e314c4aa82c30cd217c42f995db0d1a131403282c50b4230540888b8324ea28fa088cbff003a2ebc38982c7022242bc51f81f5185255f4aa88afa858b01b461e8bff0c8e16fc00e8baf0e26226444a884520f610841a98c29028241a2161c6c30c8e16fc00e8baf0e263114161835302820b1444c889510b621143aa887b083610843958c15185215ec26d8576858b31143699667147d0b0e36987f12306216c422889d0bae11dc474406d98a609d4625801d175e1c4c16182c5077e01b434786910d2a1c7c8bc87f12306420483f87b510b6211444e8aa7038617a4474824b188a0a4c2eb8c6f08ee2ffa1dfc01d2c990b1600e8baf0452089c57d941d154d0b0e32e85e9188901b621c82751896279c9888aa70c9e41fc0e185e9188a01b4395858118521c64176960e80db314c36985c10c9e00745d7871312a6254444588830f6a216c42288912142093c2eb88e922f201b41df8477058a0b0c3b3876484eb1d0c62941998cea314413a918918a6066423fc39d1705066600e8baf111a2bec11482750cea31448c48c530e920da42c68c4b10ba1f7c3e087f3181231143738671243e164c51f963f1852590c2d68bff182a029423f925d0dba041c3c98293060226540cc488d84ea19d4628918921351d2633a8c5104ea462462987490f870e7c57d47498b1a1fcc00e834f175d19d694889e70fe600745d78b45297a28fa2c6c01d175e0b045c1858d073a314a2c6c01d175e0afc5a2827523124a4462842758fe6223400e8baf0b1a19d461490a3187a1d24628908d154e50745a282bf06de1b1413a861b0f8509d63f9801d175e09d41aa4749803a2ebc94890ad168a0da41c782bf13ce2a9c0a68748a14719d4614888d10a200745d790a317ba47e455394d918a20dcca6b54d9a522497c5a254d78c921b0c996c57d0e5547e68518bdd0c9219d4614858d111a214484b8c5129b21b0c2be91f8a14719d4614858d054e223400e8baf18de2ffc21090a3265a2a9c84b8c5113ce191c36185812cb94cb62df8713044e56e2851c66321370e7c62946758cea2a9c846c58d0fe600745d7839f13ce314c8468a3e8ceb1634337822d29ce105c33a90cf2b6a17142e1860d0436085437f46758b1a19bca738417045a0a9c446909b2b0219d42e1860d04360854acb8264a1372f749bb826721360e2c6288b451842279a2c6c7f3003a2ebc57d858d1706444451f814713cd163644d87f3003a2ebc1ce8c530cca1634614876718ea41c23b3c69b2cde23a22c6c01d175e0e7462986650452226c3f9888d0e26163455393172cd62d1434a86a10d364a444748c510b26193c1b988550ece1cac0a0841b0af615d22c6c01d175e2144158858d0d2a0afc5a29291066614ec1c58c51076e30f432381352606591a2c6c2b1003a2ebc1ce8c530cca08a444d87f320e20d3c0a083690b1a311439b859309aa15e431d862f085e10a4af3458d873a314c44d85e9187a163460a86d511d2169451f458d86d200745d7871321062ffc8518bdd0b1a592c62850a38b7e192420e876698eb007413a8bae8c3b590c5ff43c58bce0f14a614275829a279a0f3d3a903da23fc13a401da9ae0e5c57d83951706007462286651812447444b8c7481e308841a5401d81e24cb41ca8b830dae0e5c57d86650e1e0074553822525e225548518c3d0b7e192c63a8899112e235c42291b9083656845a282c90c3a0d9c60a863103ce4d3c3558a3f01e24cb41ca8b83020e0b241b3823d003a2a9c61e864b25e2255479282f706420c0434a85cd07960f249e14f25843607720f3ca3f01e24cb41ca8b832b422d1416489550c3a305408385a529ba0e5c57d866518ea225c41391b90dae1ccc1ef85090a161a8c2689171060230a40f3934320ce455c2dd8487080a))))) (q (q (q (ReplayFast.packedGroup 6 0x15c45ee87e52b1e12ec8e18c592afa360a8e1d57d1ae1316631986b50ae23164abe8d2498b318cc35a8571019606b4abe93ae8fcb18cc23587e5177735b469e824519052c2631592210d1a193c12082f90b864dfc99f93a7177609140638d391612341a5ddc5c31a1e35a40628b098dfa06b462c8bbb1612059c0ba86c323854e9e6358c671902049c37e93f71066012a99fcd5d267e34b29bfc62b0d6a563c230937ea67f09146395265841608346954c51955a0904036839507252ab61598aab26562412537c62b0d19296616d8905a746442a036c2b327b6488435a86b70b860bdc1ca83b724ca0ad415882a7056e24145568ab714de2964544864704520dbc096806d232615ec8b1841909e9241691083b7054e49941ca82b327b60be4482830d025a13dc8c983fb0a8231441bc836b177931466978d751b26082c37e935c920b0acc35b82f724420be42e18b57169a24145938abf142a193c36183731a5e34546ba868b0416049c6c78327019a1f9c0d6879f2cae568c2e642b3a442170c2e482b3042e0ac40ee458d88421632159c2b3244218ac10d8c5085674cfc91093db0d5218ac2e185c90c06181479282b30d1a01946659264a67f4f6c910939f267e038409e9306a73f1aa4384533fa442170c2e493890d163c94998c38b076d4c3610680cb05352cf689992ba86532cf419452ff88be0f728cdc5c30b92085c8cd81dca10f17142e3851b07e9024e89185c7261a024c84352958b86171c20893a7067949962e285c904fe4aea910d221242948c6277872ca44726640e589eea44317142e1833b0c0d485688585c50b86181c942830ca3f300bc10582fa8fcb1f94616519985ba28528b3c21b285a44a620c9280a22f1c7461e510ba5760e6c85850d38af65892858c2152265428e2e185c52137017402d860a84b7170c2e4825b2127085c0ee508d8b8a170c30386a913ce0eda835c0f327bd404635485c30b8a181c10a9010a0b710643055011a3ea182a6acc5c30b8a016c260860a98eb17142e3846f014a0f8c1fc8ca698a710542664c518d1a312e20b83be988b1624834842908ca11ac262900c987b4f9400e4c29882a466260ad5d50e552ffea9c909297bb057c0ad84d5004253425d7d05f1d9a11cc82d4b83820e3c125a2c4db267d2bee37484db12a507c621781f0954f19b4020803b084a459a51fc6710dce553a4f3d1f5230d26563279648914b4a544528c4f0b26265421786091899265651e85a717f925460e99214914b2eb494a89511149254e01e80410a652546627859312a2442c26d82f924ca150c3e1852c92a31b8c8c448a5a52a313c60985a51479223635694f490bb30245d5484b853a0992168c6f105a21aea41dd12310d520de2b385b68fbf4a5c83e90708f8703ac93547c180824bfa3d2c42507a6571a33ac20d273118768b894e104f114ee160964088ff02944524449857e40421c4c37124610d5ea9b90b486ab107c91142c58b9207fc6ac41e78cc2079a13ac64f06fa1caa0f8c6770955073e2cb84d1266236c41ab8895034f18844744199a7560d5200ec01d18a20e248878c288223102c1fa408989aa15e2036c2bf0d8a578a00ec089170604440448b83073a00745d78a3f13ce051c1ba844f2306223c0d38bdd113a1fc43df88d7045202240368aa703321e54629827523121994ada8bff014a599c2d3925d216209e436981a1040a311414d85e90f9230f43d481f129a9069e0448b8300da2a9c4f3801d175e0dd4326858318421cac5a286c30a7630f2044c06d154e00745d789e7147e051c1ba83890332204c91d87f12306216c447808915f619d42bd81a717ba1934610872b168a1b0c61e81d90baa0f2c6048c450bd2312c13a84490dce18720d3ca3f003a2ebc4f3814701122bec33a83890b1230a2044d09b147e279c00e8baf06ea48ec8c1889d111e01b4553918924ea2ffc16295b507162f746108b4480db28fc00e8baf13ce051c1ba81990f1e089c32788550fe2460c3da885b111e227423f8c5304ea46240368afb054e069c5c1927517fe31bc5ee8583184241e4a8e80890e5608243618299187a1f242f487a5188a073c43741a780da04461cd8afa80db11fc629801d175e279c51f814710aa460c44e866502222e0c0368c1502fb1b542d288e880db314c3329189003a2ebc4f3814710aa460c44e888f0fe21efc1c48c2909aa193c11383750de205f42bd85830e4242145ee8bff2cce49743698293188a17a461e806d273e2d120bec9e7003a2ebc1ba838918521c6439592030d862d14a5b8c3c822311fc6298665003a2ebc4f38a3f028e21548c1889d06ea0e2461481990f1e0be493a86d7215604445ff85a50af6162460a8bdd034e022c622817d03da0624b38447f803a2ebc4f38a3f028e21548c1888f0fde46e43f887b5071230a426a864f044e0dd423f8bdd0b063084a8e872b168a1a543618c3d0b864c6c5c1839f15f60a54625958d0bd230548f98c4488ff0e2461485890f8600745d789e7028e19d423f4793820e51ba3b3c6d910751d9638c8633086a555a3a4c7192ab615e238fc71909b616b4374955d2b0d19d600e8baf04520e2461481990f2a44443f891830f7e22740888c530cea2ffc052866704f207b4622921f0b2616b40cd8107182904461c48c290cca49d408890aa8d1f) (ReplayFast.packedGroup 6 0xc3c66641f3850601cc05d80b080231bd4a5684190dfa368a001c00305fa081c01b8327065e247469993bf03660b740f78d870f4e1eb43e28011017e03140658ca518f6358c03990fe80231bd43af83fb0b86171430394ad0cfe0a646b1400385fa081c01b86a90d6e1abc2e287e30fce1df43d388f303e6000c008810d021213dc0c481870302369c6528cf129463684066915f07f60f8248ec2fd040e0c9c16d9388923701a42e285c7281e50ec6d0846f08f2518c6cf43e187c241dc6cf48f3840e0bf40f748c186322412427c0bf019632722e7c5cf21611d3e10a8c4a8b9f0e6c4824423867654da0a1c1430302060c64543bd81d63312036c6a90e1204e4983401580da2e1c00a83a711e508ae35485c30b8a279a0a2c96b1a25005631a862b149e01b458588f3149e00540a2822b072e0ea41de81450c6a18ac5278d49244201b42e194050f862ad455f8423137e27bc4cc89df0d8657842bd91728847051447983690b86108c5108a45140a0b0432386c3044e4cec0b595e28847051c544933b0302059c63043bd91e600541c58b4884570da42e181c3072e08ac1c58b27169a28544d694d52b4648ea115c5c30b92071617a81e0828b0054527884f11e62d5c1cb838b177a27dc55b81c5280a0514528814705ea2ab20a2ca4f028a0716036862b0c6a2c2a0a2ca4f0c6a18ac6a48ab4828732ec0c68c92802b293c036862b0c6a2c2c479884f149e2d4c51b88c105b605041b486350b7a170c2e28397177a2eac48e891b176a26fc1c98a210e1a1b1436d8647048205240a28143174e45cc2bd872b24b6222c44188d70b9e17340e181c5077a09943a7801528664af4115843918de11bc211940d17712d4e16d86350c56293c6a4922100da4e8c55f8b0b920a0a4255fcab5051a2ac255ac5c90b8e01ec076802a946f0b6c31a862b149e213c479806d069a0e4c9c4890510960a44a19922127464e94558906913bf277c51b8986949f230457f49f1844e578a427c8f3071a23cc1c188f316920af41b490971556170c4f88bb50d8e192c42749f18b86569c62049058b8a172448648f391e601b42e285c9120a352c486c21503f524169108d7500da2432479c8f3118242b4482839713462d5c59383751359268e4d1837b06da2ef24d1c9f706de26fa482cb0b157e0dec4d148f39182488435b82f711e627c4527890506ea0dc48568ab6920b2bfc1cb8a89215a2412527ca4f137e0e5c4d14a4f93e2596c85689f693e301b42e292210d6e0bdc85d862b0c6a17242e3909713e2099c9e78367149e0a4403993c29563339465b82fd19d1293e5858ad306ea268a4f8c29d15fd23ce03685c5217618ac31a85c30b92015401d88f303ba0a74148496ba702342a486c2fd0f863322460c5c50b9201b413681ff244218d435b955d149e24346a189f11a960edc1b388c11562099c06c94892442351c35b863506ce1aa43848d550dfa25ac9b64ab1a442351c354900f18da091c0bc8d5709de1c246aa86fd1569230635b863506ce352c6a18ab11182099a558d00f1332091c63649f1a442351c106806d0b8617241ae837f07020ea467281e11a1634a409392230b92170c0f08d29005e342c0b581671aae31b43e184ef09e650146608d551a9e4ee40c0840527d52436527955d0b8617142e481ed18ae24341ae837f07020ea45a989f103c22ac40e58d2b1a0e338c1388167192e5014635490d8b8a01b4136890d244218d435b90ad076e0d9c62e934513e242346af8271194142362e2837d279e2ac2527d55d04da488403686350d6e1714527890d03da0e9c1d7836713e24234689936d27a142362e289f10d6e18d41b3806d05fa1f0c9b68cc9197605cc6304a4f8b8a172403681ff244218d435b8d472ada0e9c1d783671a16526c64c908d149e061c3e18cc0a11b342c6a592211a8e01b435486b70e1242349f982b11982424c0c382f7233234a2ab6c6f50dfa53646aa5569a6da014480648c18d6e18d41b388c126d95576036826d0745556e1a28c3ca9cb1b6c33094e4aaaf42b461e5551a33e14faaa5c21d0c6611a406d90ec88bb170c2e3845caa6f17142e4821292cf17142e383f50b560fca486c90d12ce07b44795505ab4e2aaa9dac5c30b8a105c9da5221a4420c8403686350b860d141d583a5271242b41318c41170e2d2462a8aab057a1b1c1bc892894df088435485c30b8a20ac4078a6ea44317142e186070442312c31593de920b24145de837d137d24161b9837113ed01b6910806d215a2414110833b18964f6a482c06d25222412a7ac7b9049d538606d9423a846026a911d2231359536620c94aca96f088462554ad843e0efa849c5c30b92424aa0ecd3718d6110c69953e598f611146d0406d80da0884910862b0676312c9efc3ab0d194f6e31583b10d19444e31a9112a7570174261809ca6ff170c2e2822126fd4e9e63b8d870886363a9bfc4130c194cee6338d0f048a341a8e1c5c90b8e55a262cc2711a15314665b8c8f030e337a584c21503f12ab66718ce7048a318a52cc419077d0ace02e805b077d01b603683af05651f966978d5f048a31da159c06d244218ac34680e1221604bc0d7406d94b23154556824100da0acc9ed922105f218ac31986b518a24cec1d3839b0d1a442c20b80eb061a13dc94283bf04022c2427784f127fa)) (q (ReplayFast.packedGroup 6 0x1b400e870904fe012c8f7859084ff1aa403680031b42368c00e8709075a34649d093bf1a660c3c21c80cd0252101c2e285c910fe14fc34188311ac6457c13f82031a9d01b6918806c83c316444048da480db023431984ef1b4a1194404400380da18ac37a85c30b8a181c0018da30dfa35e4a0d841727bd000e2e285c30c0e00443158633027210642a794ad077e506c27785b10a2e358c346805b042a490c6bc93e9199a353c68c92bd0246000c1388ca480db170c2e2806d0dea181c03680150f5636940f083e111e507863d58da500da07841f0c5c30b92425c79290ad0dea17142778da30dfa35e427593da83c31eac6d284ef1b4600442c883e11b42101c3198467087219fc03686f5011a170c2e2891b1af2506c02b840f26da367c678814903c2329406192c720e612e20f0c07303c22696075912292371eac6d284ef1b461bf403647ab811a00442bd872d10121eac2dc48f38e8227a20a5c175138501b60a588f3123601b42c8801d09de42b43018d0d05e24e8c9c893da80db00440a585b90c6631bc553821f2692007430190ed00d9246e2db801091e7052c04680110d6a369439684f5003a150c2d987ab101320244f4857f17bd1eae319961087c312ec2dc414b803a052c00885c526d20f8496890111a9e1eac0758517242a04623d5cd79199a442c17e89b287c31aa435a85c30b8a368c9368709274620ac666840f1b3e14bc27f89d08297023400885c30b8a4dec851936907c2368c20c92d10c16461c6bc90110402086c6b18d4f1a6606cc0a58ca504e21eac6669413035e13bc6788d1902d636923d5c12305fa23cc19787ab0fcd052e55a8cf10296052448d8ccd02460bf4a1f491b81d64ff21f0c6a90b86171429a87091056103c0f0926d2745078629a80110d521ad429785b6811b078461583e11a3202346d284ef1b46164421c89a5002a1d0c3a0891b184e21fc2628da0934b27540468da500220e648528a311742051c678491b927a1aa43a18741184e00743848137260d0f860468da503c216443198135249a06ba0f0c3e1215a425c1c681e08b531184a5443e1a12e02346d28a9d07c231ec045858f179d0f8684b808d1b4a18ac2c794a92a02563c6d08d630d06309a046c08d127a27542bd86331856160c5e7846b26da33c40b58171140907864c885c313ae17244d281e1039634ca046c57b0e59004631986b51b4e00446d28571011a33c42a983e118f605bc4ea43e19b4e00446d2808d19e2154c31986b50ae21aa42e285c90b8e16a401d8073286600ac23280eb199a0f84605853308164e722d4c08d19e2369c6528191002236942a986330d6a15c4518408d8c661ad40088571011a31ec13acc8d26d902364a98087011a18cc008846b194a36946d3862b1b42129c9f28475178102364a98ca5017a00446d28da704ea03840718d191ac6062c0ba891b0eea46a45d48799011a06940938d7884eb09d420a86330022021c2358953194a02f40348da51b4e18ac264846f0956421c6668193015246a43cc85a90ef352d468c45a982ea04840d242758022012e35a84f48023369c00884ef1b461de435486b50d6e012c2a88749292231ec4a98ca50b52018c02d805f035e34642c4818b0992246c237827492a700ec55a477989ee13ec50a8d9e8b53369c2e285c70b5251945f583f908f2367a2d4c0a31b4e18ac319846f0956102c50a939112c234640c5891b04eb1de42d4404b89de00446d386a90d6a09d4296804b25224e8a025c4ef0d6a1aa46d3801104ea14a4a32848b194a254c29680eb2246019c1f3846f025a13dc6d1859108c212f465e8c7b00ca02f402587770152062c9218d188097170c2e291b70096291637a860684eb368c2bd86a9142a367c27d89d1148a305c2c8846104ea2a6455693a11af21bf455bc70900392ab62e18c110c8e1b0c31a826906d22ab439542758b86304432386c304ea2ab644588d70b9929164e890970b1e52a41958c7a942b17142e3811086572a640458bc88023369c354862b0c661ad42e285c70022346409a832b228606bc0698ca5094e06440c983f319e2333407684ef0a524cda195c0111a321aa435a8a1519e213bc1958a450a5a28aa522cda11b4e18ac319803d20d632942538475144928566d08da7028213bc6d18a45142a20b48d4877d155a333401e80eb14a2448c0398067194a030c7f24aad81d20f840854a51826a00f40758da9149f034c0d74a458c6a04940958ccd1af24e8c9d082f11a66361c5228c7b04d205b41248992948b0364aeb4011802204a451b40119b4e36840088cf1030a03340d5879d236e285451bc4ef1b4528566d084070a720cae6d384f707c20c9e1868ccc802303342e184ef1b4604a4203832703561e748ad91b706560b6c0088d79061e4e8469993bf0ec214fc29c82030dea13ec6a791531b3d0cae9d18ccd07c214e2193c18903163334652803d20d5004609485c50b920c9c1008207041a353c6b181fb00220be4195432781da0c9c17c89051a9e0bf49358ccc940b34641d48d8693ef0a0ca4d49e784220a04899496b8b861724792838b2711023606e80d718f632944b58069011926b614191f6861f00dc18795371a9d25ae2e185c9048209149598d32923b08843838c4a87c313dc2e285c709fa140c6d1962d1b3d0c3e01b80351a9e) (q (ReplayFast.packedGroup 6 0x259e31983df0c56028c25684a513951e7634686068003028c001862b0c661ad4000891b19be259c2268d1d018613cc690857702e234542788d1f080e1e7421c8773094a346c23984b3103646a496381470292050c5ca837f27451dce06180a30c5618cc2e291051ad611bc25384b30a4a206c0a187728f3b113468e80a30c5618cc2e185c707ba017420480a1094a346c84b879c92cf337c633816f09e6348248dc0030f0e13cc209891a8f3b11cc3ce491b8c66170c2e383dd08d220ce07081af101f1ad42e185c700c2017c0298059027a203c1ee482f97e21604600480fa49e0f6409a942702051e763ce8bc70b022efa3cec57f0b062fda3c3c135289d1de631585c30b8a181ca56868c889b170c2e3841125fd0ece9b783b309f613f466743b39b5a140c6694327825e2f9a13ac03d01e64daa036c0df0d52087ca56880f00a606ba000c0030b86171c27880ed09e609d4000832700da448ca7b931c80db347468f80a30c5618cc01e804100da32ec252844d1a350c9e27986330b86171c09a914307ba513c234400189e613c42e185c50b8e10441ee845f0002441421c80330d521ad4a5a83271a3e319c6908d1b0a5e00b403480bd02f210049d18d1505ea505c6838d13041604ac3b0876d28024d8c6874327806652d468f8c671a42346c03480bd02f23454a0b832700be0cb69cf83be864f52d4a0b8d130256100401690dd17ce0bd465d8d0709fe082c965876110621db429e94010dea4b8c68740018b86171c20883dd08be13cc278846f097a12ec1938487065a517c68f8c671a42346c0168069017a05e468a9369282e344c0958401006617142e490dd17ce0bd465d8d0709fe082c3b080010eee0be417e80ab1a1609b40ff432d8d521ad42979085025a06bc0af8c671a4205e41ae8d14864f517c6924275800613cc13a8d21296a164c31986b509e615c4051862b0b8a129c882832709e21ad42c986a90b8a441429483b284eb164c31986b50af615c413a8003065a13c42e28787220a1de423c94b51a351e1e20885c30b8e0f742c984f101461aa431586330d6a18d42e284ab097a01046b5852d025a4e8c0d78c6702f2345417a93e71182343c132933b0522342c1388a568ef3164c31986b50af615c4a3283b397d62fc42cc8a24865b164c31986b50af615c400180a30c5617142538469220a0c9c5e0857f17e10c9e23a84791b550236206908680df13fc3b5406d8d521ad401e80410a5d004601d8b0280070c9c0368d19026a004400183b30ace33c4037862b0c6606bc8a1830d01c2034c4b38ccd1b421294652808d1b3d0c9e0368d19026a004400183b30ace33c403785ab035e450c06c80e101a6259c5288da1194a367c666808d88e606344bc406d802201b437a87791b4604a40468ccd025a03ac9d182db064e13dc29281151b3e0be419a84011af214f418c88331a9e1fa4103832c864f0c9c046c08d00de25ea3bcc4ef07670ecc68c80030d6a18cc2bb8953194a03b4037801112f6061c66693fd09e90ece00186b50c6615dc4a98ca51b4a01bc008862b026a13d40d79385296a03649268d9f094a36849f28473138101be00186330d6a01bc1d98da50aee1de40bb81751b0e31ecab4838b27490ece036800300221aa42b38cf1076613bc3c38d1902d2361ca0c87088f0f13bc354926d26a10ece00880030ace33c4037801f278231ec0b3877880df01bc68c8135289e004400187870ace33c40378d1900da31ec0b68d8709de0ecc9cf47879b42000c008862b0c661ad46d2857708ca13d4076895327ba4e1465284a527ca367c2398bc080df000c31986b500de36942bb846502ea03b49ee8c7a80df368400180110ace33c40b48d87146e01b43548535080e1c24178806f27463332037c129011a03a40378539105e4e6a037c5c50b8e13dc27f94531b3d01b600e87871b3e000c037803b156a45cc27780030f0e367c037803b156a45cc67883e11a3201b400a80110f3a123c95e8c7b02ce162c479479d9b461eac315868d0dfa35e43d587871b3e01bc1f08d1900da00541d8879d215a23ca3cec67f1b4200ec55a8cf102d2059c6c38c7b27b625ac95e8d791a6611bc524478780060044207896680df0f8468c8ca5017e01b400a80030aa2004431586330d6a0f7c3ce846f0b5612941868ccd030e04840378cf1106e13d40aac139285101be074806f281642543ba82df0f0e05523cec06d002216ec1ef83e11a32000c35486330d6a1e74666852f030e25ec46584ef1b4a15dc0ba936d18f51e7627b83e11a3202fc00180110d6a145c6d184f50252100429c8567236e33c43ce818303551eae2e183f98b8a181a1f0c5c30b8a450c921860c80db18ac0368d19026a0ebc0d794b503c31a34851406d8022000c2d6830d199a02342d7806d145502360c0818719e2254c652406d8b8a171c1fc8d9f061a333427f920f1b45000e0f091ab03c201b435480030c6a170c2e2808d09de118463d801d0e12105c9da8137274220ac1108d631a6609942628065048a237a046c1e1002201b4a5a8d19000602343198da5009611ac00e93850a86367c1f0858102d6256c9b68cf087c301b400885c513c622e44e8936d07c633c44e5848f061a050c4bd430f82ee09fe39489e883c302340f086a9000642b439684ef074a2ada036c0030d52) (ReplayFast.packedGroup 6 0x314035876d0ede1da48ad87cd23522ab46b4832f195603ac049803f1a9222ac1388d5481d703144828d5504e2586c0c380ea865f113400184110b86171c1ee843900de320400080c500d61dbc3e6876d22b600ec06b895319f2024c1978553023e1dc411091628aa728bc000432f830203ae3e18cd2812711340018411155a35a429f8d55040a00040378c81018a1aa435b85c30b920be44588771063e0cbc9d180eb025a3c944b580928a7f24143a788b1273d01ae0478d9100d632ac4a98cf8829711140a5444d8006170c2e3806f0c6611a498e406f8002000c226806f0176033406584631ace00ec0399123043e03f48b140d181a205ac0b48d988a4b00f44d240d199fa05dc676406f80061aa4209806f00be04dc8d983be80df170c2e3800308260f7421c8001089a1714068812900de01048828d6b26da11bc27b908304ea36e467a816b0ed6275466885530a4a36ea13ac4070966467c29c406f8002034409485c30b8e000c20983dd087211340378dab1b5e101c29f80550402085410d936d1aa234d46798037005e05ac17d406f81a2170c2e3800308260f7421c8001089a1aa435a806f103614fc67a827526da14bc66884ff1265206e200803902520154100821b26da338c017876309ee13fc1868cb680df03442008039000204a42e185c70006104c1ee8439089a01bc0b581691b7236644b58d3d005e14fc100876309ee0c34528453f8b8617141df860b0dea19fc43f406f8282100401c80010252170c2e3800308260f7421c844d0b8a172429f881b077e182c37a867f00de00f4075947d22c5206e100821b104634da29fc4010072000409485c30b8e000c20983dd0872171429f867f097221fc40f86f5236e18341888539040213dc27f8761061a00bc65f453f880200e409485c30b8a182c303820104361bd429f882d106246dc8d4915f25de246c0178c9681a3170c2e3800308260f74000844d0c661ad42e28db71b7a23049b6857719f205ac40d8dad00720ffc068860b1056080410d87711a72208e01782fa903700046de816b000617146b584f713aa1dac2a98cd30a4a3702068c67f0006000422684130b86171c1ee88c126da33e46db84390c660ffc25c881b104646a43e6891b19560344a0291631ac20904100829b1ad1246e0c192c6918336dc01d804126f62a9c6558dad08e624b2037c87f19ea36ac0378cd09163104c2e185c510564a549bf432f8b86171469c8245116235fc986832f0cfe2912458c5c30b8a52544154833800204a40018413155a20342e2853d18fa00e4407c40105f5203606580c518e11ea6094812119a51dee27f87628ee700e401b8d508ee304a42c3c1271afd1616017802d18d5118e06693d888bb17142e4828d03f1000600080031236324c231844d18ce00b42e185c708220f7421c845d1a42035c01d85c5155a343c063877309e2347c4a98cdf02de4f243b68771101a161c2c28d150aa6349424791051a3600e44b58d0704122afc6898775844243b23b9c5c30b920904792933a88c713c42e185c708260f7421c87790dea347401d86a90c56171468f8709080e20ac33f868d01aa552c9838463023e319c29f80c9234114f6245910480db1d0c5c2400180060004036891b0a791a2e102824704e24ca229ec5c508de44142e185c71a3611cc68e8411089a0f746338439005a02f46c8876d236e13c468f84010d1632ec27f94a7024a080429e86f5077d1a2e3d48c67017a00b401987c305f22ab44608d0f1a1609c410281ef157e06cc68993a11a0d01b6000800300da1a2c68d87750b86171c20483dd087217148828041014618ac3198d1d094e4e1468f84070ef64db43b98cde8ef718cc27984688eeb170c2e38d1b08120f7421c85c5220a010422e844d090e34846338d251b224afc0c881930ee2337c65d880d01e62f741ae85871a291a2e001877b0006170c2e284130d1601046b592430c1a29bc686468b8c6618ac05184a50b86000c20986a90b8a22c4345860d14de46cc00184130b86171430588b10c56458c06f868c8d17028c3158635043e08546b28d51052209c44cd406d8002000c4b38ab507be104c03680bd01821a2c2268aad18e101b62e185c708260f7421c83df00da1db46c8877b0d17170c2e3841307ba028c3158633094a31fc231880f1162200c10f821512f2359c1388d5280db0f7c051868b00da1dd403489790ef71174419477581460f7c036868b0b86171c20983dd087200cc055877b0eea1f345d4808f12f211346388b030cfe0a642e7820518d92c0e2e184130b8a182c4158201043631cc635802f157e13c46404ab78c0e20ac38449798b86171c20983dd0c5618cc31a84a518fe118c458880f133625e4401406d882601b2345c41304da42c43458d5304e201b46b3468b84da42c4209844d155a1a2c0168c6d04e231c2556c5c30b8a2ab2345c68b01c209b485880331a860eb46a3820d157e52246aa468b81c200cc1388ab70d162c0c1d68d5c9607081c55f94891ad12afe200949e956f170c20986a90b8a181c41584f10e112ad62e185c50b8e3474208844d07ba319c21c8069017a023c3b491a9015609b48588d0b04e2343c556c68b230d29466de84ff19a929261b9872a92cf00044b34a3796322cc41b98a60940b19fc30549c18e5234524bcc2150521)))) (q (q (ReplayFast.packedGroup 6 0x2d4e020803d0a862d36371852e96631d0455a4b03803a1d144a74aad9196169c0298051155a2c0c0d789549607169c01d8b031d8e471c492844527763772585c041007a136ca424b03808200f40c38ab79e5e11cc79a4955808200ec7e88e8f08e63f2a22ec5b912ba1174465895d125a255455ac72d12b52556020803b007a1d043a18955129e17bc8a88d09129223b449980a522952ab6020803b175d294611d9470948b31bc25d84250cda171c2e2800128a60f2c252957326924f541509404945f31bc10f84bb0cda109465e84a128d6035420790c70d6a1aa41df8549199614b228bc49f092e18f2184c51724a503de09880f70612045408d852725f928a61ff84071c8d28566c6849f28d126de16389b693e335cc05b80b3099a01f4337863c93832024a2089d4936f1bc493749ada286153a035c02d00d526960c0810a933700b4064875e92f3100c01880cd024e1d724b3c0750ace057246cc4d30dc62362495c71b05924ce248dc05d00b6183a42cc5d710b211ea463c54d035d231662a858313d5092e3228225052a092a460c36b057e072c3639633111122c61c282f6915703040638dda90c308cc04b826490a7059c51493ca815f08e40578084909f12c45cb4849843e0192419c2272bf64ea2416c0310886100c400482b981244549d448239bbe061c6e44821ab9a301240fc63b08cd206e2cc81f4901b13449c547fb8e8e00723fbd52d0a0e1fba3f1c4d10abd11c61ce834a83cf08a40f3406f80de3af475f84711d751ee638894ec8c530dc40e5948d262d10fe16094f0887b111480c443b86f219342df81cb087e41d421d8c1b11161ed421e8844887710ec22394f50c5110fe1bc864d1092214c3fb88610f722224127843f183510f621e824e8ee3165c8d1476f806a475a29fc53f08d51dae0c8818d1df11da6747818f1ca517660a9859ba6ca156a2c2c1070a0d14fe21284cc8a7b193c4f844638de20b1ca9e445d88ba167c2d3892a88bb23142cd88c68813102495c40b581ae102c24580b507e50f3e02d805f2726026a1dec4e70d7507ce1299226828b16b48e3406f80de4154239905280df11e423a9050808f0e2c081404583e60ef400180bb00de02ec29e8019082e1dd400183bd08c614f405d801f013602ac68780c1192614fc683845d1a1606cc00081e91a360eec04e8439008e01140a292ed0ff60f3a22ec21508b914fe00f93c11a4209844e0453d800614f41de4463800602ec231853f1a3a030c0678c93135a343a29fc3bd08c603b4001936b0022015c64980c1155a343a231c3bd0006118c29f853d8022324c060853c8aa7121c0d6453f8d6a0ef4231801f0d6e4f040018d210176026c84b8cdf00020f2c35485c309ea03fca26853f04c24e848818d15063e05140b889b68a7f02ec1de809d0872026c0018047008a0004683853f04be343c0608c9303d2346c1dd83cf0ff6247410a81451a1606cc976453f817618d405590bc88c7000c1de80bb00df347406180cf192601bc68740118b92171c00843bd877a118c063800303e6343a231c0ab08c5113635486b5089a14ba231c463077914f60558d0e88c7031c06480031a3a0ebc6b3404b80020f2c025444d88164e421dec00318ce07ce09a80bb035d000e00181f301564ef20f9c3bd000607cc23143bd8156000a0f4c48b0359073e36b82c1039d06b62e285c728c502ae20b8aac80e70eec1f24043aa9a0422001c0cb019a213c4068d6700e6000c9e08d6c8007032c406884f007606940668d67000602ac039912301ce4e1c0218d70834b05ac9b68ce68157062495e848f1ae1010e02187990efa4e6c27b8503142a3592001c03b00e60ef48914001800613c4000406f80e60a0c058406b8eba2ea40b394488003000c279806f000201ac0ba8003089a10440b38cfd12a632bc03481731b32505c6c080c50b86171c1ee8439155a06b44b58d6d1aae499469e8271048a4344a00406f80d6000c22684110b8e01bc00085c50b923204641812902d605dc6318c7712a603b4a0b8c5f18e600cc05f8aad035a25ac1968c7118da1614932805500be09c401590dd00ce0b6c04986f5234a0cc420087e318fa46a4882846f0155024e37e801c80d7000c22684110b86171c1ee806f00d606b40758093117206941df90ed273d06960018411000231b401b8aad18e2081440681290436161441982fb18be100413881e918f9024e000806f089a000c2088aad101a06b4049806b0b861aa42e2802d034a2ada0f4c62b0c6a171429e8291133906960008129000610442e185c707ba171425d872d220a1dcc4d989e1139627a44f186db0cbe191c36185cd109220842ec887b0bae07a4200876281d713148514093800201ac001844d082201bc3158635155a20340d6853f0522024c6368c5f01d631c2049d3b90006104455680010252170c2e383dd0872171401680931a8632746c888b90eda2ea4458879b1aba06941038abf031635946b88487220914fe0d686b50d521adc2e2803b0a7a22c418f830d0a520cbe1cd94b2835b00fc29f4093800204a42e185c7000610441ee84390126524c64c40938c6a18ac0018411155a0a44102809301d709c44ce409385f2000c00086a90d6e22e44588c9f063e4e8c16d81ac80d7170c2e38003089a10441ee843900de000431586351902) (ReplayFast.packedGroup 6 0x14820ccc71b0c7a438c11e953b005505fe3d9836902fe0e041bf89570e1606644a285f91295066601788fb11ba306c44587b504960e5c475417f921e22d43d984510f6e0e2c0cc836902fe05040a681470ba21a4c36387d10fa6428444492030c3645e2349d06911f1174615f88c282ff00b40bf878b0fa61b1c47d419986d200b401788bf122e240415f87d702fe06643c6878b0c36235c3e985d105c6257c34989410b1221923ebc147119d066601681988f6f1ecc1b4895711ba1edc113890e8f6f193c016802f049e1ec43da90a1111622a439544518f660da43eb838b1246255c46e890f0c9a00b40178c990c9a00b401887b10f6e1ed4850881311161144395862711531a5448788b52caa23223ebc7b30fae248a363c6c50d8d1f5e4ab88fb121e22d43628c210fae1b1a3d9d097071a0e0c8d5872d06d2162c487802d006222a43d988f911ee23540a6865102fe591494548a9805a00bc01888b3115a22a420f8651044e093c89884508f670afc016802f0f662afc46d47b3805a00bc018893b0f161ecc0bf814d124124ee15f802f0fa60b8c349893a9933089c12741d983b2420411893e32a19322e36f870898bf01d40ad470b8c8e1c2c64b4abf829a1a4caa34a298b4a041c89d8788928f0f8c2d18ec2910b0d1c68647898b4a42aa363c02f06de56c22e8c02f00621b1c2e846938d2a1a4c016814d02fe4e343c44865805a00c41ed907f1c86098417a94ef00420094ae290c08ef75614474470b8e1600bc01886c30ba114162d7906488f71b641f1865f0b2a1084268850508f51d9e4048c2a895f04943bd44758cca219221ec475087a408c221901a887b111c21e44759c56389c2208e2286531ab4384406f875a0ea40ce814101da04d46868c9902b605741ca839707320d8c9a282f70bde01bca5a85f9035e470c23a8329144911d68a0842f0cda1294792802928a50ca65708beb16de5814601406f81da32640ad8397072a0ea41d6836305ee0e64862815d026a0ebc16d944f00dd02460f6876680df4c549a28d0d064e09bc37a94b5012200e4037832907fe11cc72b8e9b1b9e3a4c23a820706621fa44cd432980721bd46b390051e163fa47138ea12602081c09182fd005a02f48108401221101be2f7846f0c060fdc33f8329095e221403780c1018e375a442c205041a3fba037c67f00de38c48168d7d005a091c980829b206a1f2420094a680df00e430185f908de1bd433f812306621f9c3f487cb0536090479280290b76471c1ee806f00620ff43af44af9e2637a478e8cd1041a00b4063824726020a6c7988abf0f910ca601c86f5019e0ffc239832911ca221472c8dc7191612bc980812b1cc52396102820d1d29221623a80390dea12bc62f8dcd1ba24c0417e8dd909fe4d72257c02d048e42da23ac12502463ab464f93008653396c7548dd31d2e0834091802d128d024698a85ef08de3434a5a860307ee4d14193826f0dea19fc65284af0652033c0488d8b1e3638e47f9902b260200d401682fd024622148204329a07e12bc7608f2b0182391481882470246268414d409188de17bc13786f50cfe033c30183f7065211d40488f2f1bce3c042b382711e5a05e44ce4091895e00cc067809118fa38bc70d930102460bf41388a2911ca4782048c247012112be102820d1fd90246034802d0066033c14d87c90f8e2ea40489409095e0004a5390b72602048c81943299d323aac6ea8e5f040a0bf41238328994b17bc6868327296a32ac3018ca507ee030c74f4caba03a180c1fb4ca58bde09bc37a860307ee35948018fe71e1238949808207006e0bf4091802d110a407a64cc3ad075e0ea403a8c98993b091c1218e14993300840768c9d19320204041801700423434076826f26260bdc93686b7059213bc31e91c517ba19ac2dd4c9d84ce08cc118815a993317e47924c978d86429a63dc7172b151d9e3b391250b4131de20a918498eb134c87a4c718c625962451c40711452f1e32d8bc6935b04f44d64853818a214a314c2270c5110ee386843a957f00e455f499589ee31d2446c70d13291ae635c888c90cb1b5443249138cda244a636c639240129460408a50865b105c1964a498c9e29221e2c62f07890b462e482d0858b171416248198cbe2062635c59922a9318606b92e880e70ff403948b1859222c2057c431015d3176101900a8f4b01746ac44dd89ba1e920f8c5af03e12d4e2698b5295f716b457d4c5785620e04a644be78e26536a5e3c64526452efe10493fa977b520c86d492986e256ba489c42526e920b63878eee8edb1b1c4944005824a0012047c031283d003e20c821f1225002617a9618800f110c004876d011e001c007882c97730974a4e4baf87b6136426b842b012e11aa39bd57b22e5117601d804108ba128c39b85b7085e12943368baf129d2ed60a3844e975f11744ae8737008200ec25185b7221e2e563a1895a960743c41de4ab59f123b240c68f36927b060c732473796061174842895d007601042518593127a24945da894f0cda129439b857d15691cde5d78949083e232c5dc88ed0e6e22548978b950ab92ee631d82a71a912ed63a18ab4975f1bb4aa74b0388ba257455384d316a62c0a5cac1491171117622e895c9663110c7e04aad808200f426d8b4c88bb11744968aad0b76136c5a98b310039)) (q (ReplayFast.packedGroup 6 0x2e824a2c14702a62752433c867148630642cc8c2c8fb70b0436b87db24ad25063b690ac927f109433984a4927706fc11f8923803e0b6210ac03f042a0192475c4ef263d1deeaf986d70ef522a684b8992834f05341b694eb034d0b0e1618b2890ef486c0b1486f8dae47f2304cc9d0c11196632d86590caa2b8a433c8672b0628c2433c59f2b3d214657c84b115c1213e4e184b1139520f6160822710ed20b62588a9490271b8430546bf8dc620f2349cbad0c8b213c5c746099fbe091471d45978cae162e1b88692865b00c4017802d1c250b0e1618895065a425c83d93171026263a196c72f171d0bfe36b82fe85870cb439782c302c22f6c5c78be10c8a0dac98b839f21422b642c58295073a2f640f38b6a865b0b0c0b0832d262e1fc4850885b17b6191432b858b17b2170434786bf0836164c0b08bdb0cae18242c986d3179e165c4548bc88b172fbc2f58bd6865b05845ed8b8f0cae0e0c398839516d61b5c474858b179e167c51142c3a12e2a3a0b0d09725220b0c19691ab02c22ca4ad38a8e902752f44fe4161a4620cb4161872d215a17bc0b08813074a1c2436f882d0b7e0da49488b41134e162c32e8693166d20b69488b489027425c409816185860cb4ad39097132642b43b690ad074a48c488787090dbe42b41b482c3065a569c396857b212e20b454e8161153120b6475832c90274a4453347d795162a4443d8a8c8f7342b433691968f67008c014823e8f171b5c84c469d9dca061c73e432d8bf20b0c94885ef212e2a8c196869d13de27b44d4839d073e4c5c4da95cd133d1a7684b8aa305861cb42bd90ad221e1a740a687b30fe61d5c3c594ab0b260e942ad855d09a2107c8d58d0d17951e2e1968c408d3b0cb484b8aa305864a442f78c31185e2ce41ce839f262e2de4ae68af0865b425c55182c30e5a17bc196869d0f16163c8878bd08f1717bc1619097154642b4196869d044e0da4948910f127e30bc59c85c10cba4c5c3f891830f6a570444e951d17e61a3c14986032562304461b88848d3b30e485683690e5a170432e86930b1e2f5a349c2270ca21ee2196c227252227b44d485c10cba443c8d5931713ae27143f886510d250b0e2fc90ad070617bc5d5872d0af64a4484b832d0d460b0c1cf839b0d3a46ac887878b0d1e226444a88d7225e1f5c4098559083e2e4492f8b1690272c7415e8b5c8faf263453c87d714fd1e2e9af876d874a343234ecb65057a2c9a161c32d0576425c9489321215a0e0c396871505862f341ce83a70d3a1db455d8acf15a6443c94284e5039616dc9af8d3f26011db616190ad074e0cb415d90ad07062f34488839d0dca1cb438a84e50f160054980469da15a0e0c488839d0dca425c52a878b15110b0e19690ad07064a4484b82c314ba0af453842c3865a1a7485683830bde2eac2e0929105860af455d8b210cc23024112910f2356192c42b906f163a107c58b42c3a15a0e0c2f78bab0e5a15ec9488b0d135e2b0488791ab0cc22d745ac841f05850cb685683830bde2eac1b49291212e21445e6832d10261c24190882d10ce4604586876d16c1219e55d876d159d20b6538918114a9204e4288bcd0bde0cb4856838317564a4484b86df0dc6443c5d9935f0d1e226446b885b10de204c416925f14e2302452a482d957607b4586481396c23024567432d90a2181485687150cde45441d28709065a1b8c490839f054e19bc85683830bde2eac2e09291212e443c8d585b717664d7c347889911ae216c437886703ca0f7c1488223292e204c43d8a7d105a2e32490c28b1ae618f2428c851054e42b41c189110bde2eac9489097221e150c2a68921260e4d7c61b868f1132235c42d881310f629f45ce925f1635214685683831222180c428854d232642b41c189110a9a4c1c2a1910f0bde2eac948909712424d7c3478c371132235c42d881310f62d6c6048aca924342b41c189110e02443c2a1854d260e30dc5d985b5229d2146856838312221c041ce83a7176642b41c18acd0f1742b41c185ef175617049489097221e46ac942878b26be1a3c44c88d710b6204c43d8a7d171a0894416481394f62c6492f8b988587194404585f916c2497ca6288511582204c161491786ea2a02487ca2f148a57a2480c1ed0cc208a416091ad10ed23ee05c80b70042016c0fb48f988661d9247bc6bb09ea0f2c00048eb8e5e425ca828bb291bb1cbc5d9836b044e19542e0864513d61ee48878c2c8bb751bc28185da91b7018491e42a989820aa434648d58a860072467c2f12745232611693268433087410c826a9187010c17b82cb03ed229ea0a88a6917f04942008db4916715ec4048bcf087227042c1876689731a0c06784b8915b0d9c97886b705ae4712454c8d907be175a432c5c30d75010e16382f6801b081496c8777014e002c006804290231ab438c960f0e02476a3ebc41f0afe156210bc21705ed1f4e36b86e30a86343426983210602041469d47b78816122ca3a41a7829a069a3d9c14d07110d4658091471711069e44d87f306a21a8c0d3478d98de1642347c65d0d1d069e2cd83530d36069a3c5c603186e1c46983833d23651c2e10795488df3105c26741d9870a07622f1c5e32175112e04588110f6a1be422546c79ad61292349c7112a6917461eb93c28a43040c01281da88a3135c1e4424b85fa) (q (ReplayFast.packedGroup 6 0x37a633f85c50b86416a6f3c6831059361e0c181810d0639824d7c683193520b64d7882d0306060472b482d9d02063477447d7905a1f5a64dcef31d1206347a345d989a2176219ec33d2a72085418f493d9b0e041449e8c9a8bef17dc0324dd989aa58e26ebcf8d03023cea6bcc9fd094a35e41de4dd5a45e29926e8c6770e2e224c2164dcf884a45226d0cdcf02ee36826e7ce0302f23e926e5c4d52c5511162228de49b9338ac809816d1ec536f6a6791269aeb048c6c84d659aca35d471f81671eed36ee0b881791be135960b481771ac936d66ad85789b4f18cc2324da58c6611aa6d1c42b22d211426d0c1731c55202640489d49b3f1d9c7c2904702da392a6ccc5670b211d9e3b385830b022f3a258ca23096228926c8c2fd00192dd601a8b749b0f04147714cc5998a06240c08f648a7f14fc23641178266045a6bfc06325c935e6a368a649aeb05d40b58df69ad30ef41758a6492bf087c4af4d6582e637f26b1ce0f02da3d2a6b0c9a713d20dbc4dd4d5fa7a635666908d1502e2337a4fed38513f9355662f94409aa709ac69c83129a9f049c8834d478c6a09a258bcb1723c5350e2e184f10626175269fc63504c52fe6129863c97af2fe42588bd69a7318d41334313827243dc18983bc9a6f005c0ad41178e2e045c92986eb25f934d638b80fb2b5934ce20683f694d3095431e4a658272478a530ca6314d2299423d8a608cf319e41484a7394e62df45c2843b16d50f1e1e389389a5727ec1b78a0288a311440154c7588324562067cc75019d29fe38b80bb186229fcb1591d094ff02ec0228c310d7603ec01d807b27da059416a93f514fd2dd601c8b74900334ac7dd8fc51f7a3f3c7058fab1de60eec223820d02462002539c82d14e534ae01c80351e5534a633f95929a330fd4b184c75819631d2067cc75019e031c7054d0b86c61aea18ac1bd062a0b6229fc4150a7d10b6251840d0859342620691ae9a0f288c518857d1481340649c83f299eb04840938f1299e308341028f949273171c49c4ccd999a06040c28f34997f00d465f4ce79ce6061c76d4ce383163942669c60f269a181a216c677094e128c21683f4999b3e1c0c48ede9853032c614479b8f3630a2662ced5030a3c3a660cf19030a3b5a5ccc209041a3e423cdc0cf1731029e034818721f2029c3cd8295270532fe01b80331ca932ae0198e64994b50f49568df2993f1fec57e4c9d8ff629021e8c40307a1257e01d895e993302ec618803b00c931d663a80c5019a389a63ace0301923e825f9cbf31d0202f47014c31986231d406480c31b9531d670580bd1d1130c606280cd017e375a617c18703123a9a614d2af25563a8260dce811dd2064c7d34bf3818a02fc6e74be78dba2f9a4cfc99f11d12fbe54e89ff14ea2aac5408a8f083e494229fc53f099d2f2e17e93f89343268414b48518cfe214456c4b9981823a225c6ce771713061c76f4b758066397a5b2c0c1018e372a257c035095d2d760c38dee968319fc61e4b398062200258ec6b10d4e04bc09e852c96371c5c38c85b6963318cc2334b1785d60ef258ace0d02da3d22587ce111e9a05b47dc4b0185da1aea571cae3200e08247ee4ae3841608347ed41a3a27216e2053c1a3236a029a569c12723f12b3e36a8a288d730b5c35c4acb8dda14ba45dc41f11752b067428f43031a3bb2006c27100191dae3b4876b030206147334abf851648b23b4cabf0ed61da255fce691d9e064c7a64abba882588255cc205041a3bf2003c403000d12060f685a307c6120254ac607081e4414a794a898856119a53fc3c9005529f62e286ef263129ee21590e2839f054c0e7455b89a216642ad4a798b8618f23eec16100391206052866722e218743ee86270901295601d8c28948b0a0c6c64a2f836e076a510c62d0c6e12924fec6330c5612924f7c5d328f250424f6c041081e1dd24ebcc75061927165c089c1864600723b5c1830ed526d602f95dc935f39b479f81871da9250635d893b927618f20bed4bd20fa05f2491c02112451dee0458e171c2a11047094161a21e058232dc54d21b9165e53a810715310d465078a1913fe569c51c4105820a326c0c081871cf50b0e51d8bfb0b3a30920b0c1610dbe42b41d292310e110586856838302be25042db886702c2255c856838d27463b920b0c94110ce1dec1a891ab058616dc856838302be058484b8957074a0ea47b78f4d0cb6165c4c6c9b312f6041c4e845979a02263473e8187147a28c450c859713fd263694c828d1bfe3d6c04582fd14e923760a68a1a8f17277c510477ba4622f3234dc0610205196e8d588dd17c10d468d582c311ba42b41c6838302c2425c1a88acd13762c7c5af8bad1502196c3bd4351a3560b0c46e90ad071a0da484b869b06a229d44c98a9d0f16295a1a8d0ad06d2089c8bc9183113a0d444ce914713650d468568369044e45e48c1889d0fe21ed41c68161212e41e40e1898d25120d44a7881cb157926364c685d486a30d44a788af491bb42b41c68383212e23746208b49176627ac3148aaa93530094081499f8dae1b4c36a8b748d371a6c1b482bf0582269c55c8b1521322c3a4c7c29503cd2636279872c91bb46ac16185eb215a0e340b0909716922aac62488dd189d0b0e856838d0585257e06a806492af25144bd95eb143125164a289bb0292) (ReplayFast.packedGroup 6 0x29869d78d249407349c6e2816b1a09271e7278f8d02ce3f5a4c7c98f02d205dc67f498f9b3605ac6774865a62a07fc16582f68c7f24fc31f4843a25a5102411cb311c1d1f5e956943d1be11cde1b88a028d8f35bc6b683bc8c7f109496986c708d910b62168dd7030a0624771442d9e963bdc0c78fd682c737c46f0818f1c21045e06b91f6801b00340b1839f022e419490f93d702aa10b208bc4ef001a058c832811702c60034832867f0fad182e0ba88228c0303b494d4163801a058c90f867f25cd15d669b8bdc82cb0dcc0f3416382c6003436f921f0e2e19fc2a58d43230d058e00691cd0e2e1b7c31581631ad251540b2416389de058a23dc345076d058e0b18707001a473431586df02721c5c58b83b682c700348e6862b0c5e1b7c09c847b21ba139c84f816288f700348e6862f239e4a7431880850aea1c5c36f862b1ad2099c396830d243e34cc29a867f09e2139c2a589c70d760f2426382bb0c02182c42180552a7251ec1cc863f06a21cdc187860908f629841b78a9a90a310648364815811216423ebc8150d52487c70d839f0fad213e0e985d490032ec41b68b468faf4b846e847379e1640940c98ea0896312c460d464596ca2fca258cc2f2a163c3a053ccc52a35003638b867f001a04e407684ef014e12c408184f109ce191427880ed09de388c0aa936d29fe2ef2322c0750dbe152c32292dd0b5e0572322cda7245e317a258c0a709de045c38b800d0dbe029c27784f109ce369435d8363096216bc0af44b189de029c278846d0cfe152c9b086df0e2e36946b494b502cb04e471283b6814f029c9074163a45e057a053c00d09de03b409c87170dbe029c03a810327764f74a74854b1bf235a4712831311624b3c6aa8162814f1b7c00680ed0e2e139c05389530d7612c42d7836302c912c600680a700f603b48f383a102b5029e2738717001a1b7c33f873d014e16bc55790a31c2627f2053c717001a1cf407680a70b8a2ef2053c00d10ca152c33f860b04361cf438380ed02721c5c0538e311779029e38b800d09de1b7c27385b510ca152c33f860b00aa1cdc6999187098e1c1c55084f128260da41d48d6914fe0e7c1ce84b1100232a463f8d671b72334467a8175014d12c633f84c7096219144278de710a22ed43f8885b131e1f5a39bc7371a15219655084e709e21b7c38b88650c0318042ea82ed242d2abe35d83632a452a8609c867f0e0e1cf45508aaf0c6a428c115901122ce0992557c67f1542152c27386df02721c5c35d88431ad209ac8c38a3f22d9210e176821b10852a8600684e709e21b7c076871710ca48cc2ea8363073a5092204ca2f0c790f0e20483c309492a6e54d8aaf152e2064550498f95b22e3c5ec898f16d52ac62b39238942708a445d4a0d85aa00aa4fcc9b5076d11ee5d08b9b175611ec5cb497196de02945634839837607da410c429248d14fe50989f906e6283219ec4252941045e0aa84f108d9003608b90690b6a19dc38b873b001a388c09c815509e213bc6848d791b4e4bec236400d8e76045c83485b5084a19dc38b867f09e213bc273830d12e2121c24794b5097a0f2429f833d01fe20842e485c502860e7c1cc839d068a482c11583b726f60da41c5800d107120866a184f10a96208402a803f2251208696d9415244e08bc228433d8e2e0c34277854d0a9641a48d5810323c6009400c801f0b8a37e419e839f07320d1c90581431042003600681a48287050c628400d808a281c4bf895719d233945588cb7191e049c006497f98b2324a0d2cd0f034a35b229fc4ef09e214fa4b8c4ef09e2459241cc97712ea25c44b7897f107245fa410c97312ee25d44c28971104225fa5b2c0cb16c92a465d8814d18552a3611782648f3730a43cd48c991924c541324a8b868a0bda539cc9b14e6060c5c44a739cee060473047a59d3a3d7c0c68f068cb31fec5c2463f8c7e196433f84c7096219144288d291bce2f5c11495a514e62a2c546848115210c5618a82d9037e0a423b2c39f0571045e2778116861f3c74759818d1ee5045e90787a50e621c5c33f86df0a9615341cf8b8d1b3e16bc26a944122e6131c4278435022e25ec05c8765127a326c1878f1d03023dca6cfc8091b3e37241ce897b24a6257c49e4dc98f4a522a6cfc3af10120e740d792a101c2034c4bd8d5f0d063e14799818d1d89357e7528f0d031a3d8a5c6c54d0a961b7c3d287310e2e19fc6cf8b8d1abe358c1de8e250ece0edca20873d21ce38ba5c6cb8d2915367e2a686df0f4a1cc438b8d9f09aa51048b98765835e10cc028876523c5367e3d28809035e0ebc07080d91b3e1a0c6e44e318d6e0bdc0814e2f843e15342a591e321e2350c16591012501358e6b28d631f6d389e4fe8aba9c4b478c17383bc9bf3036c4244de982ea37e23d2c7a51afe37a438b873b1ad120263b388089c47015c029854e9c37105446d854e9c1726bc64e4ce78ff627a23d2c4ef0f4a19fc09c86df0e2e2c5c1d8822a8f4b339c36f87170f49361e53492168f4b19fc2638e1302721e9458b4ce78dbe1c5c6c3950919cd379e341843c9b0f04e436f87170b6a45cc58b4801819e3e847058707005a2002673c139162e18cc39688b31ada1a0c6dc4ca39946339c0c181811cb92e3606d93bb109126be4168de7135e361c5c64e1584be5402709c415099d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25441ca91951f3e0d941cb8d6114ce37941be85971dee05cc6f694e9293a3caa6f2caa9182e2e1457e81071dee05cc6f694e9293a437ca8f82951899299e785837b06fa299a6b0c5b702ae46544f48eab1e1126261be89fe92a316ec237830d1312245c8258fb71d6e3e7c09480bf03560e8c3cc826d2ac5245e4a88d6106fa245a6b0caa906e22ec24c4c2f90b7611bc2db856d232a37942ab80ed1312465475549f99856305c62a847515f920066b089f9100137968258fb702523edc7908eb71f3e02fc70e81aa93f335841ba837b163d204e57f874115f918fe703816f1e850b8659882e110260ce475d913f0b6e16ec2b7856d1bca05047c783971e1230f454783650e3627e4917923f23fe589ca10863f29363af24fcd0dd21ae27e26f2c66d22ed2a3e6f28a8f0b060df45e48b6b1446041c7988eec9bcb2aa460b8a4117be2e1404581071bc205dc6f24ebb872a204a5abcb8f17c20b7c5b54813902616dc2dd83a30cf62d5a409c33910263aea4c4d3190dca30f24a8c9e920ba264a409c5b70b7619b48ca856f0736262219cc5b706720b8490c810110260aac1579162902703b438c94fb17790ce62db82e10ade0ce411885bb1d263cbc40984691d8a5332409c2ab02ae05644a883ab187a1c2434d88129f1f305c4f48a4118aa31345c28657020e1e5c0bb8f3182ea3792797d0d7076d0ce6170833905620a741d18ebb979a30f219cc56f0e3253ec19c89fd1d753c664f48f09a00227aa19cd0dd00c2016419c42e18b6e15b47848f1905c216eca4e94e90e3248fc5288f2ba1be3af278ccf090ada3cac11885bb1d2601d478c8ebc9e5b23145f04f2b9e120b8603a82e09e33036c1558f15a49e0272789c9a706f2264a785caa913d20ddc5a34f099e123c048064f099de616ec1188e930e3201d4780809d23b643849b390dc9e03016486e4ef381da317a777cb4716921d0c5a145579de63bbc1bc85569de72d1c58f837314cd3bbe554836b17613a8e0928ea29dbb037476e94a89d4704ac7754e8b9d463e8c7458fad1dea35d47cb4edf824e048478a4edda44e4b3276dc15f1d930e5489f4ec7897e130487649f38d5613d210cc2b10fd6099c10c822f03bd26f626a90692b21265e4de89f306e6265a421c0ff10852d5e38c8e94964f10a421784c693132ef4a4189889347268c593837516ad3b1624685ba9c6703749624b23950a0de45914c2f985e4a0270ed4610f3137ae7198deb05fa3872751cec5019602fc7514ec59f4603047454339876e0ce41d14ec182463bd275ec47b18793aee14e822d04d629e4acc4989931218f219cc339066e019252ec37d14b9297e1b7837314bd3ab61f5845092a3254401583d724313aae2dd866d17793a9677b8fc909fe3f4a37cd09b0df13a86163833524d21b94ad94a8f951e160c4c94e9f8e82007274dc4c50986019274cc06127653a5e59885729d2b03b4ad643dd8d3625441ee4e938e3245326e8cdd117613a2606b95fc9cef340c6928183196539d661b82149b3f19b425d8d9f18dd39cea02809f295201e42534e6f9a46059c6424e6d8b2213b4ab94d919d8e409481b8ffb1b223cd2734c4ef138d398652291c10d19397e04b8da29cab440c2f490ba9ca34b343464e47ab861d046e8cdd118a939165f0857f185938e65f0808b155538c66278bad05be2e02717c9b305be26ea712c66d0d1931fe5c28323168d111e0008447088231fa4f8c0d713e1388e335868c951b3cecaa98f8c8ed70b643b58a8c9c373b5c73781871e81384e5208741148537e633684aa9bcf379c7d280c71c1d379e06580c51c55375e20a947688a70c8c2294dd185be2e126e4c3fd1b5d37160008031008a335401a8dc492bf257c52a868c9b8b048c07491d49b3f09f42524d9b807601042514d799d9a060c7c64d6f828e27a26b3c62f0d19115622a868c9aab4bd43464901814a240269bcc97154534a683e929699eb14f467a95e29a170b0429e4cf58c8e2a8a0d4c021035133a6491843699c7300c3a18c009937545464d8f3b030e3b3249fc3ef127d1daeac494248ed31da473a81871db91da60c181811cbd1a763b587690d3a06246714c9599ca349c67081911929339665a8d050316324265ac183030a32d2662c4ef1989269607489a492771acc49d4cc58cfe33142e285c30a86181a662c5430e5a2d043748cc51ad133464c3897a998b1cb438b8b40996f136c847498793d6167c4ea49759306261c4bb82df12e9001e064800697af544ca8b4865a48a21923b5c1410ed51ae616786b8855319bc15449fd80f645724d2c121134927be4fe8bd690b3086c4f7471f95f61c7a425c22d1095197e32f885880d703140354c158d8a3052654c6ed2add01b60368b86993706240c58e64990705ac0b38c82992706140c58e7a98b327d4b0b4c538046027a628cafd0e862bfa617c21b038130a607084cc98372f7c3a18be097e705845b24bdd81ae314a5ebc6330c56129a5ccc6b30d6e35a25cacaab052a2bfa5c6cb9512b92e263a18a4296cb27ac3a189e8966316dc2dd842f28812c5e05f80cb1d492abe5cc8f8f04163e72550d09728092a6e2e385c50c6618acb174a0394c2271c50192fa938f271c54d816b02ea37fa54dcf4d02de384253fca7f15363d340bb8f8c953705a40b88fd694ff3ee47bc816b209d) (ReplayFast.packedGroup 6 0x2aa474f8aaa9e2701644fe4e4d9c9a07da785c74118fd3b6eaef801c9b932aac3a08aa8809f36841068de71d760a6c091804f0f9137166c08dc91b89232676d88c91c9b17cc0ff4d0182ce393228fc5230a3e3402784d1ab1bb907ce06d81f29c0f134c7034f019e0205cc0b48dde9e0337840b68ece83e707cca814edb8376559a584c5e51611229e06e88a69d934e8c35f4ebd9ac63db271ad02f1eda05b471a4ebb9dee37b40b38ee290f3136c295852d0dda21e2702cebd1d763812762ce99089a478a75ec16902e637d275dc16d1e8103c609b80f09c533d840b38e289d6f20e42f34eab8a5614b437683f29d4b08141068ff09d4718cc4074dbb84b218f26b2c09d00460fca6b1cee31cf63d8c0608f588c7f358c6b28dbb0c7d143e28c850e9d1f3a347cc8ef71f5e03047d2476b81ae1daa543cef91f4e3ec47cd80c11d1d17f62fe85e5123529b65368fcd080a3ef2536c40708063efa52eca6d150e2972739c1291d4538ae7da8e2b1ee937ce01480250d360fca3b5c48b1be515263b586ba8a8f15242a380648bef17d42fb4e4b880e100c81e4e41803a2d2458882df163d38ee9e98d149c57059c71e4e1d9c763dcc0b38fb29c23086c0ed4e07a74613bc2964df9880e1d8a680c40f1a0137ce20584cc9bcb413427f8f2283e7036c0f992f2964b086c204464b826a478a127c1cb0c96093a52ec37514b929b65438a6d16492a1e1bb836d06f62a1a27dc4fb0a063c7a239c03b008237e2061c4730185377604f95d1014137560108d389b4336846ea817502d637ca6eacf6302ce38aa6d0cf3f1f4a05bc7014d97aa0e365c0ba816b1be9365e7a0816f1c0932f6a7e816902e637ca443c66d280a32f473948358b06325a3d8c02907e9162e113951d0f6220d485088868abf107c2c583710abd34ae0a6841f0afe52fc2afc6910abd29b61b6837114d922261609257234e0c123f1c2bf0d7a05342c0837509a21b3c695888923da1f8a2afc69f0d2e1a84312855e9b0b411482084fd1e352226441883511121c3426885812a5d35d61b688689ae31fec5d64d61a6ae119a69cc3db29dd030e06194992559197e1f1865e9a570afc36086258e26189229fc6a90a7d29f638c84d514f9173636188470eaa1734869872a88b3028404d8edd25e6116403c84649a5319a43794d099ace510266dc1391a1133661cd899c99673f3c7c281671c9532c638d8dd4978f4de46b44b5d8cde0a843464b19844e10ea434cd2910d12a663a18bac934308344d04a8f87b64c3a2cac59517f929fe8d58e1494cf2a9c9dd4a57901e2fe2514ca7f14c235a20dec1bd2415287e8878c3c93fb471c962809d00f20222162cd83196635c466d80c1058927e616086a4818303046ba49ab8c5a18dc253498da27211424c4c2b1122d22fe2c18bda916b47d410a4853a2e65104407c7190c5e10a4a81470f9e86063c776468b9d0a06447a14627817a4252034c0690d15047698c811c8bfb103c9ff82148ab300041e58b188aab08f4042426b9a722c04135453f8d6e1ad447b44d780c2016426643dd80020f2c6d243398bfa17ec03240cb819614fa170d21321d211aa10cc5f9043109fe372931884f3405475c82711ff109de32089aa83a31c0c35d414b8306060472d40cb9a560dac1bc8a1e815b012c038c731015a219c03880ad261602fa056c2e100e202b48338397072a29fc4f589d1116e22d44d989d5133a1b54268866511d2226444b88950f7e209c897814b1f1a3f5c83085590252189c4bd8107030609dc285827901960814407414b94fe27444f4906713aa0e5c4ce8665072a26cc36a88e9112a134438d94dd12f61a740838a2925f63b9477c8def19b21554094888d10a502b617080710282052c8278fd703a2471c05641d19fae413c0a0833903a202b6056904f0462180413f41d181da413c0ac94cf061a00ac1ca8f3b03a253a47278173131907460e88c572ab622c219ccfd7209e254411890dd00b24b1413fce4f2c460ce20a5c2e100e2052c8e394c701da0f7403a807b1db609fc4bd841b94821604518427f97ae09fc0bc81771c210f7626b916a82970b8403888091e5a05640ab94cf09aa427c387802b083618bc2178395227e0e5c05c957f117e052c47c96730d922a3c47489c312f6272c4ce8993113219440528cb11b09052e404909f085e437474c814b07ba25467858a671e250f7640494cf02ae0f7245fd09f0c5e53a496296371e01228e11896228f3338445ae8ddc85c301c4170879910ce555405f479985c201c43cc8f792856255a3ccc2e100e229fc4bd827f061a10b20a5d04f1f7239040a5904887bb0f7490c433982e63c62170c07101da15d205fd3731832290c2d18c0280e31cc4598807113fa0e5489f833900e20b842dd849b13fa0e542379405294602fc8258fb71e42411c71f9043080e033427f88bf13a22a64418808b2b5102fe2dd849b280a35841cb949b1b4202fc4c48a40817f02fc1be8a990b2e3a940b98dec817f2aa460b8b85048e041c6f640ad815a0e5c4fc837d153a2a64555847514ad02b64f589d113aa0e5c23a899c80e30ce417089511d9216ec237833905c237945218a4112f628ac4ff870f06fa412c7db8d971e423adc09480bf09fe06ac8218799090e46a4823943d015a02a44518071178d379617083390b76)) (q (ReplayFast.packedGroup 6 0x2c3b296152696437407691db23561bfa3b2d06900151bfe1db805f02b60e4c01081df10c10126005910f187a3bcc0d28787076e096413087650dfe15241d193a300922cf42f886691d264ddc34646ff8e320e6c33791510dfe2414a0a93ab1d264dda024cef327461c641d18049167a45323b2cef320d1152602d805f27290b667398edf1d1506968348ddc809316ec26993a30e320e8c37880490a5e13bc09c9173160501261d193a31be60694878806100b23592005c00b07560122134c8f71439094e662800c837f037ca2f404980160e9c1d7804902be094c31f81bf2aae1c5c1cf873b136a478c71d90ad14b906fe1d395570e2e0e7439d81be82d338ac58a817302d237ea0dfd3c509d243dc35d942505b206fc13442538016012406d82531e120f3c291c7651879094e00583a7075e012414e825d04a64f5caab8717073a1cf484b93a30a463e9c2c8452382be0fe400e895713521d1c63f8e1a8093002c1d3804889273e742c8404980160adca2f82b1020a0124856815f0c7e13bc52e8e2b003a255c37e8f668093057c04d8f09003e0e4c52e810300c201244ab8cee809352b4a0a400b80160e94024800b2aae0fbe1ce80f08093002c08280492bfe0e7424941058cd619b42dc4049a1aa006409b94430d19002e08280590206136407785490016430c48d400b820a016400580490726152408184d9274616e42db923107de246a0d2c3a303f21bc418f40498a92041402c8103004a002c02d8521034a0edc06985232aae0e741cf81f7215a057c52e85910ece01247f08ff71c7e3ddc64f8ad1048a2a7a291c0e1235615642918c3c8a93041402c810301de13649d1805d001615241c98c370e5a16d42dc84ef0dd2430c5654549820a01741db80e10ef2124c291c7170e76192a249cc370b710416005945f076e0e4c082872c886f057c00e89570dfa38347c44105a8be0edc0058393020a0e7c39d87e323561cf41ce871509e613a449c85232186248c2a480ef26b610dc24985e68fc7517c082873b0e7a002c1db83930d1a105c8d595c928ee120c396839f27460e741db83930e2a057c27489410286170c1a846859a3e33e40b38c808a93171449d90c2820b517c00583b707261cb4005945f076e04142db93a309a616e41c9923107de13cc291c60719a617549a683dd80c21482082c5b72746134c2dc800b28be0edc1c9923107de13dc2378715034a057c33f8e2518de123c24184bf090e113432286850a5e1bc439683a309e609b411a94ef1c221834196820106a220b465182990f921fe403987691f8e3bc420294a6809f1bf47148f2e8017148c02c81a5212e0f743b385910016057c9d1810301ce013c08283a90e2e1cec50d410582be365c6d0839d1d760fe408287e301ae1a0c659404f80b2090433f8e23067e4c0c06b85b51b2e24f427b804e8a47069484b83dd0ece1644005815f2746517c1ce8d971b420e7c29183f9127a1f8c05b8683091e32ca291cd971b4208341cf8de7073a090433f8e2311920a6cae487c508de123c8d4893d1d1e358c0b392ad1bb50f7600581a507ba016c02c88710206327426c80ef18f616d21eed3a300161c5c0d2909702be517c1db839d0e7a0e7c39d85230a920f746cb88931ad20fe47d0893c8a931eac2a44523a7461c5c120815f0cfe388c63788c9238216d427b85231b2e2f1c69f8fa1812638367068dfb02ea3d22706c16b02de383269fcebb127a013c0748d628a474e8c277844d0a91002e2db85b9034a148c1c7800b067e30f264ec4bd2a4a02a62799570801706942dc85b70a460e3c9d184f708de09040af945f193a16443b38d971b42379c75d8c3d16820834091866d05361a343e487c5091e1e048d4893d0216002c07480a91cf532767d185b88a470edca7d9259026a06bc981810301a612942918a1b0c72099a51ad0e507e523de0a68a348fc727145a1447182860fe664e8a3c834b3e843c381a51e120f3c1c983b7026e11c20d2d0971a7e0e9469f8fa1073a1cf41cf873b27ae06942c883f90b224e8c0af87870ece24f43f18e0b092a131a1fcc7171c460374ae4809d2a0616c449186b502aa23da0d2c787073e4f5c9d1825904c21c5c0af81a51f4e3eac6a183f91ad13eae3c393a302be382c966844d02861f8a705ce0b135326a449e8a3c9f4f4bcc83f83f8834b025c1cf93d70e2e388c72884c32782173c1df814300aa106c0d28d5719aa32bc0608d809a7f1e1c7d08717076e435439d84d91a7d1f8e64e87e29f431e1c7d38fa11e120e4a7d3cfa1071e16dc2dc8c3d09a64e8c3368a330d1a007c03c84870206017c2a28c4b0a5e1a9c6dd4fa19f42425c7844fa18b723e846ee8fa598de30f27d1d5b518793e861db85b921aa007c5198c3c9a7f04dc8f28d3e94670cfc637809c8fc71f8c00e4a1ba78a43da3f1ca2d0fc6292a2a4c39309d243dc2a447e39422286c3f18a329597134c08191f10a5d0fbe1f78aca9f3b55cc2799574978f14545e34f9b8516145a7cbc52f0de20e8a7cac01f21a934fe86a802501de1aec9b88d3e8f83134c8df87c10a59204e409801c9f23100480b4f8f83b617527b0c68d081e19a41f94f418462489a5c6cb8d129d3cc626b8102935331342c08c2692ff25fc68741fd83fa07fc02f89a89e5f3e8c37e8f9c9e571b8ca33852e9e37) (q (ReplayFast.packedGroup 6 0xe0419b80f10e364bec3bc87810f1a30f23d0c6ad17311e363368c3f18dd1e062dc8cb70b751de695180a1013e016400f9447072a57fc08a835986b2145a3b2c66b1ca111c638d94f91c6608c49664337ac2a002c238800b01e20e541ae833718ae0ac485f83b6866f5274b03900c81e303c435b8337001618d41b3862b072e0e641c183a9074e4e8c61e94470d1a050c24786108ec332f471040f181e211c400546ff80420094ae280b081e303c40fec399001506fe05c8a15186e02c2078c1fd066e002c07881bf026a040c98182d7120e0d9a377c63f09de158e0b480930ddd03c60fe833700160e542b180f10ddf3814b014563866e07f431f84ef012605a2291c12302563bd2241c5b7229a16ea1f0c66d0c7a120c3464359803a31fc3a08b8706462d220fec00b07060e041ca839706b20d6c1d283a9074e0f8427793a307de158c19b800b0e36511c37785bb0c22145c35d86ed03fa41a429146ef87de1594005871b2279148e00e8c7f0dfa1d045c38e391bd5145e70d85171d06063477545178306060472c43ef8f1a16e21f0c33700161c6c6cb93a3288e0f842dc95750ece145c49e43e1a88e0cdc9d1800b0e3632b43559441211e10bc21a80b907de24f21c7c0830ade057219bc00b06ba42b4005833700020f2c1c783990ace16e461e95730a450e3e00583370e360f849bc853e866f002c19b838f0d260e64aab46938ace148c38d839906ca189e86f85b88a471cbc6cc44c781c24322238c3990e5e30f21c7d615071d0fbe00e8f0b1e590e3e0058337071e1cc41cc8c3c871f0cdc00590d701da1c6c1db834b8d0e2ef219bc35d0015039e5118583148101360108017003e08cc8e240499c36024c7a4400b8016443c19b804d0016039c0d28049037e18fc277834b14ba30f42d7906902d218fc2bd84c71c3a566c04995930d2609dc15f8c148697002c8878049056e517c19b800b01ce06940268255075629740b480932c050cde073800b0e32012407690dd269642940ad805f00b21cb429f85230d0e520a073d3a30016012414e82b1055e517c0738337221e4f5c38c83f9187a050c39e8a56866f002c0268049055e517c073825505620a740b4910f28be01349d1804900160fe461e85af016e0eac400801d0dfa0b6695a8fa884ab13bc429863e81cf0124852800b0562437403086430e5a06a4155829d187a16b42d7873b0e7a0e741f8934f0c1d01361d380498016012402680e721aa007c86b9069034a4f8409b85490696135438c8306836f051c7a181099db2061c73840e7874a0122026c04d07de0122026c04d00920eb4073804900161c6408484d5221e0e4c52e8e3b060e03c2084c04900161c6486a84d5004e006400f80f1066e0424438890717fe3a4c2dd4109866e21c47638bff0b75039e86b80498016012412a80e7228616bc38c873b02121de4325410982124c0a073c00b05b215940db8255009216bc1db873d073e1cec07383b70e320e3c30884f308e1184605c95d1016d11c69d1847114d2478c2ea806100be18422e5c9c514210b6612a800b22e606dc02485af0b5a1c641db839d0e7a1cec16c92bd0b965104410880f2ac201641c7811b0c4e26bc1fc4627947a2f6c62685831279172e38c8b271b763b7216cd1730e32365c6b4801d0dfa38347c48d011fa506de0248e230e760e7c335839d04aa002c2d785ad05b215942b181b687a311849bb41b78e3224e40db805b20d257220dbc4f3082e0fc41df863d10720f442f381b70baa18321e8c417077e0fc4279934f0c1a3e3c1db8a690ba90b6638c9173288220846b38e9923c50956005856700921c6439e934b01da14fcad6422f87fa10146d641f992e2285a084d0691d31039e8878392809b287c005404980161c649d186ff009258549a590dd0c8615bc2b3856d01da14fc0ad8081076e1cb4026913d18790136396800b0e3214fc2dd8e99187a1c64887839324c23d847cb404980161c640249143026a517c887930301a601342d5842f187a04d408180270ef24adc32585e128a50136005910f187a16ec02481350206007c013945f00a24c0c00584d522861c643bc8bff19b90126005910f187a0edc1c986ff009201341cd866f22a2212c20b94771caa5802026c3b707261bfc024800b0e320e8c0269173288210bc6b385bb1d321bc48f1404d85f219fc26a8241076e4e8c38c84ef09e60134031805500b6017c10085f302060854885821b004e007c073832d17fe02c42dd83f50c8a11bc0fc8109035739cc76f8ec11f59042614d87cd0f421f148d487c90f0232fc85b81090356328c1fe87688213042465183fd080a3f1a084c1090fae394a0fcccbf105a0b6441686450ec207e471484051f2107e679f8e031dd2189c740404d8e3221c402681f90cda123c34641f98b7602dc378805923c5013643884f30aca1c64382804d04ca17541178907082e183437790f723c61d9474c404d8c8a21c4279856509de19fc26a824127461c6412a8a691d2619a42dd84f70de20b448f18ec50a5e07e40ef811f1ec232fc2e583b90eee1f8c1e8829b261a013475288e5157208147aa80e9030e4a4a1e8c7c90ffe1fe465183d114e51fe63e687a103551f8e5368cf1216e00c40168e088eef20b4a2347618ec21d4c3bb877d194a042472b47658206014c756802a8dff) (ReplayFast.packedGroup 6 0x1c6c97d80a1059201242dd866d14ce11c403c80ac8c4f3bcc038434ba8f6432a038c0710756012437780ed232a0d2a275c049076d09f6199804280e309f402480710c7e13bc0b484f3014242b4274857b076e355448382e705e60ccc1928591003a0d9c38c86f7122e1aec39d8dd11c8e570c6e48d0b170d09f602480710c7e0284274827d073248bc1648367047a18ec978863f09e603fc85683b705e613ac2f08edb08a109f602480a1076e0bcc3f5833305ce01c431f84ef02d213cc85684e90af613ac8618917003a391cae1827d05822e1a03cc50d19b64adc2dd407181da0e3c8ca8627009202841db82e7026e0d0419980790d260e5c1cc836500e204145de40718092465490c84a908261174032807101ca16aca6f4693a32a057c0fe856d0d761cecafc80f08c4f1a4c8524049875201222e7c0ff1b51120e2d4868c87df18ac1f743bf80ae01541df4437990633f40ba8c628227044c68981231975044e0908127198d012602485c30b8a044c30343efa96e1a32089c0a1071a0124000862b074a0e9c34685cf189608041f784f702260e741cf85b10b5a1f0c7309239035a11340a184ef0836371475e41138142012431583a70d1a312c20b83ef00b601542e783a506fe0e2c00083cb0226132462285b8822718ac34686350b56123c63792390522563c6d4811307450fbe024862b074e02843468c4b00b6105c1c5800107960fbc2da8c4509910fbe1f780490b9e0e9431583a701421a3418692bb07160e342d7848f18de48e43b385912b1e1dda1f7c30d0b76012431580a1074e18d42e7868d091e0a441d2837f25760e8a024c3a900910fa62f0860684fb007472395c31556374437b853c837711742dc81050376505486583e928f506ee2dc8105122655820d2cd67256d013e24b866d091e09f43464049834a1de4024804f037602841c683a70e321c5c1f78c3c837702841c68717187a164c58d8781288e12eca928913280a218a027c04901420bac0dd837f071a013c05084e90d761cec61e8465090658ec313404f834a013ca028437074e01243bc80a1071a275c61e873d1dba4244705404f886e01243bc80a105e20dfc1c68d97187a1cec4eb83f91ad23e8449e9091009d10de024877901420bac17881bb06fe069486f8079086e1f5c3c044379b2e437c3c0873d17d210da024c77901420e340d280490c5a1c5c38c85910ece348c67f8167187a563c6424049874e01220dfc6870c7901263bc80a105ea0bac17881bb06fe0e340d280490e76275c6b486bb09d213543b3804f127a0fe41f0926f0b69013e97d804e80f304e420c850d0a9d012602485b70b721644865850d009e501404f94a9187a01e495b404f886e365a024c9d7037e15ec27784f3187a19fc02492fb0f1a0074067832d288e570c0a3804f1eba3dac7b48df51e9e3b5c7398407041209149e6404f865a148c02786fd041a37ec7c18ee11ef63d447a48403006a09149cc478d891e47041cd801d1ba23724ae18e1316ae1af4af0808b12522e1a024c7c9003a511cae186fd028e39e47708187009106fe61e81bf1a1235cc2479402837f34244eb94a9037e365c7d0893d288d1de6050837f05d6057c8ca856d0d761cec0508779071a30f4050837f01da057c2319195074619bc5de477981420e3461e85bb01420dfc076815b002e46540d481bb2389189e23183a28a6f1c5c335835888cb189c2c844558e320fba1acc4550c790a2615b8338837f14340aa41bb8c6218e4050837f034a06eca028edd2ac20bac779828909d21aec39d81be851318ec31c846506b20a2439d8012851318ec31886390f0249542db41bf81420e3429b8c3c83770a24050863913ae0e7417582f10c620dfc1c6873b074e0e7c69a8d690d7613a46cb8fa103760fe449e8abf0b5e10da0ddc63903761ddc03e81be8eef3aec6cb893d142e3a3c75e82fd066f059c70f428b8cb22e020ddc1bb1c990a260508639066e0bac1c682f505e20dfc1d3828900fa0a2c0df8c3c851330f4852863913ae1ddc05082db0cfe0fbc277878d0b76118c86583a3051213cc3bc478d920e105c277867f214a1ddc05082db090e04042798e750ef30cb45ba87c90a461914106878d05f20e8c136877923c11f2628b94468f1b32fc322852327f21de6a238769994610141fe87691f8d148e093852285331f9c3e58298866f18e4050837f066e0bc41758d9706b216dc286843686b318eca20433781420dfc0fec6310c723a520d2c38b014103c638c90d8814303c405086b70c6a002c0d2836703fa17142e1900d00b6017430641fd8142002c0d28399212e30f49c49112834b002c1c1800b073202840d280f1280a002c1ae83a92746050ca2341a58702002a050c1a5215a02820d2c0a10706002a050c00b0732028419b800b0ef203c461e92f10e364bec0fe85a91bba06941e7845b294a34e42db92b7127e0f9c30641fd8f0e08c4158836705ae43541db40a183fa30f4005871b014203c419b878d294902860058381072a03c404f80a12bfe4a8c19b800b0e364bec02c801f022a0d64a23477980160e643bc87c9066e03c400587810fc6036c7a0953118791f8e19b87791f4a1e023bcc00b073203c419b87c900164eec833871b25f61de42dc8c3d046222b23e4c00b07321f223ebc66b1dba30fc34647c98016)))) (q (q (ReplayFast.packedGroup 6 0x11409c870704261cb40e484150b8a18ac2e186f90cfe18144af85c50b8e01142a1962d006600e440482130072092c1f38255008a025c37a80010c661ad42e191730ae2196ca0989c313c20b6c08983cd08c900e61098d6d008a150c69080010b8a171cb168daf07fa00e400186f500621c1c6c08127233a0be44828d5724a60bf466a424ba7760584319936d22e622ca124d397000200c417d83fd199e35ec679824b1aa1084e277804483c339dc16241c98c561a34022809713ca094c5f94045808a4e7a033c03313ce1dca022c137008a0d1486e4045808a0f4c03393a10c6a1adc1b38045012e42b40558d471326245c3f24067808a04dc04b88cf1172510c4bd80d70285011602289530b8a172409b90dd066a084c9dc80ed282e4e8404b81c91862351c00083cb0c66119c04b85c30b92171c4e189e11172264ca0e93a70056071c124806718ce320409482ac839322e49b64045812e078402286350d6e0d9c85693a11a8e070600083cb0c66119c4e18917274d011600083cb0c660784233813d2742025c2e182f1119e269c4e189e1116e01140e0941d03920e3a0f0c1e127420e941d58635217a0d147ca442380ae014426443e78006343c0638c6687a704dc35784370a7d08be1178000871f0004018875d05f62ea468e8cdf28ae319a156c13d012e1bd400080310eba46945d48db7289632020f0c62b01b6078212ac2ad24ca082469641c18f5207020ddc38f0b0e347a019c0390066329a09ec001080610146db40978376025c09e93030376025c09e908b0c561a3404b81bb0b861714921905a812f0f4c05581bb012e095423d83e684ab025c0dd84ef08464db45a981bb012e13bc21186b704aa11545dc8a8a88ab025c23d442381a2356212ac1bb07a613bc06e80970d5218ac35793a504aa108c22c40978376150c2778455012e501c0dd845507ce0bc408985c50b8e150cb169397008a00041e984ef08e20ff417a82db079618cc23586f50b8602ac37c867f08ca2abc571926502ea31ca238cd1b18fa05d46d74465800200c43af87e90662357499f90b688ab06ec22a934b2ad20e1477944558376150c27786a90c561abc8b9845508b328a48e6886688ab06ec09c83d30a8613bc06e86a90e5a108c17880ff116a02ac00891730d521adc1868143083633546578d811aae03043634423837604e41e984ef22e603749d181030b6e16d400c801f001a123c9f3809d028631bc51e43d3837618ac38383d3239a005468684ef0e5a13bc319909f153600041e5842326e6119c3b38dc288471aa431986af15364dcc277909f0c0228a21e9c1bb0e0e34340dd83d307ce04e420c87070c561adc2e185c909de03fc04b895313de16ec211868d08aa0bdc792919b05421714496893311da25244ca88ca88ab0d740ad80172325108e0dd800d13de1c1c31a822b202219e42e28c1315f22ff451e899518850f9e277937887a70f4c0dd8001079618cc27780ff1b4e00449ee8e2687a706ec00083cb0c664e942778abb1b4e50cc4f7420384360bda0ddc6a90e120f4c354870903760d1486b41bb8d521c240dd83a5034506ee357853f026e10dc1f393a1000200c431a86b708460d149d190d51f2a011400c83a506ce06ec40080db26a645b468a8d93199234bc6a589ed07f64f1c10184ae886f118406e93bb28850f9e84b8f0905e242b21e9c3d300ba01440708a6e87a71aa4aeb8708871f04ac0948d12869734946818167190d0ab69328d5c84c7464c11541fb8d060a6a0e0cd1f024a32ea0ddc62b0c6a1a3485190bc83474f4c71d8c6702da337a04bc43718ce34840b78cde80f30dc42c5407780ae0144267407180e201e433587172ab201dc711807880ef028403c87170cd601c476e80dd2a06117c91992cd045a130c25d8097009248940d182ad20d203fc2da89b7241a32a403b80550c19068e3358ef308e219ac34682b1293901de0508049244a03fc66d84f10a1a0bb4967826300ee114204ac769038101e603c80710092028404a871b059254341b392fb2c1a18c431d90691dba16dc2dc90cb256d025603880a1034602540dd87150e322c6c2dc859108c20ac415a940514420f9c08094e08377025403c80710562036ca80922721be529204ac1a3012a1c5422a4095814206ec4db8049215a01c497d81a300f20e8c33782ad071e43cc02881fb0b72164404a833d09ba0d2a0fdc9b7074643cc02d92fb0cde42b42bd9069013e008411c829103f642bc15d8917003a570c6e88e470d7a14f4555438fa4c208b42b28464855b0374230950283770124050807125f6068c03c85b70b761594834866d2a06017406e92b70376540c02e92fb0746498404f802304720fd42f28290838320b428b8ca3041a148c01891e0837709f453e935718a60fd20d1c07900e201240b881a301b60ac44de9227020a11620d1c0790092068c0b8c98f1a4633840b88d16834701240508079166203fc03889b707462cc40e0845d034626f40dd41a3a44a498489681a2838319bc06e8edd2a064be43c040798142189c38d82c900e201e428686010ada03b44b38075241a50c422e81c1293a036c1568f14838301c431380ed12ce01d405080790e360b24286920d2862117449590cb0c024a34024839710ca13ac85f94c929d20f4c6d18a51038101e6076838f12ce) (ReplayFast.packedGroup 6 0x1a221dac00124dd0ece00092fc8763000497d438f80024c6a1c1c00113e90d2e0009304865f000498042fb8002224a170c00110d50b1600090f68567000428642ad800218f2131c0010d75096e00084d30e36343435f813118b109566728ce084970294114853a849307542ea422f8cae05f20a6c14d0abd00a6011802908662202115c42f2a6500463518010843f55148b741e986fa07a2109c35d1d7107a61ba89fa83c30b1c18f41d1828e05245d241c9997e227a0e3d551096d07164cf868f0cca28220e0c74713b506ee7a28f47088637c20d6c1490f15068e0a3917c8287000409b920703a104f609e951903160624731413da46e3f52089c07b25ed03de387818503123b62068c37f08f5030e4c189850e8e2602055c40f231d023600080f680cf55d4170404b81323272022c381114500e636e85da802b0b2441d40118db220a2007c401095d002e07c8876800738bc00e4001809600040d194888003003c1df800300020f2c033808d1b4a003c025813d26da337c8b98d7f09ee10e42e286330b8e170c3039613146a346c24e8da70e5a0074055800b11e600541cc89568017346c033800f0d521ad40248a610a6611e49d885248007019c00083cb011a012c6d3800f29b224741db800f00ce00041e5808d1b4a4db48b9804b1b4e105406e813900ca0554022862b0c6618d42de85c30b8a171ca6c8607042a2474b09872d146a000c07f838b06fe0044148800b13d227544e5899313762674327965f12f5002e033917301a205ac4178a6119e611e4647400380720804001800f0d521ad49d183cf022614cc62b800b04910236007804b00ce02340aa804503465724396908510110236061804a808b012c09c80671a42000c007800100620f2c2e185c529b2181c0d18419027a35b433f941b042a080410d8d811aae049c01b808d216e47840a18bbb04da0114b0993b6811b019c00083fd080636bc6dc938503d2023464d8caf018233520a1c0671aae00dc6b68001006242dc8f0824117764a64022413d801e2962068c067001e012406840c3801e18ac2e185c529b21e72025c067009502ae0078142811f159c646406780ce003c1df406789de023c033800f295a103c05590ad0d521ad4294862b0e7e0054007801d061a0ecc3a08c16815718cc04780ab00ce18ac00794ad081e128435484ef0d6a14a439f8015076200749b981c4811f023c061813b875242b2061c08f215a023c09d80670d52003c2e285c30c0e453c84b862b0d1a312c02f9291070604f403386a90d6a1adc70390dd0e92030a09dc00f0b8a170c30390970c56120a047c08f0346517a061c8670695023e2e1808f001e084a047c96b001e17142e1860701860f9c1f784ef037604ec1bf800f0c5617142e186070d1a13bc1f7825500ce1aa439f8015018600040e08591092610e40d6946526e6023c6d941c1801e18ac03386a90e7e005431a80c304ca15ec8e39447003a570c479874117be2aa404589288277003c2e285c30c0e030c4b5862b00ce1aa439f868d07de312c02f863504ca068c35a86b72746381c86e81030726442c3a4801f072e02c443381e0818704ec06e80c28347003c1594143a96e46c209ec5c313c2264c4d395a71375030e033846113fa1642033c143075e17142e18143001e019c85694ad081e02aca6c813d0c0e18d435b821f06ce0ac448b8d8f1b1633b406181a30381030ea8094050872162465089450185019e0a1800f0156170c00083cb0092096c4f08067212e29fc2c78993138650740e5838d134d019e0a1800f076a536402480ab0b860ec40dd801d13c20da4149857b0002087c4f48647192e222c46b87b529aa07244c981c704560934043800700ce1bf46be422b801e007411282270e8226744dd83a10029072600785c50b860ac43034143839242b427783a9001e18ac2e285c30c0e1a34625805f25224374315800f0b8a170c303868d1896016c84b804925224e8c226822b0706050c4b9897d12de569c4bb41c98392003c2e185c50c0e04d431593030d19087e9b685591b3107260e4800f0b86084e2e2860707de0eda0e4c1c9001e012431586330c6a1a341f7896b09de312c3a7855304aa06ec02d805f0ee608bc55882130b520f9c10f824b0a4a1f0c1978084849718ac346800f1896016c22685cf0457123c8ec421f800200c49d1839302060e5c4ce801f0162050c8b0897e842718d41c5826508c215220e4c00f0f5507166e086fd1b0504ee007862b0b8617143ce40eb87560bda033c0010d0a36dc0038c8080670dcc29e400f8066003c023c05300a206ba007c00f0066523c9cf80330276003c0709442801f019c019800f00ce18ac02340678d521c241d68032808f1a3485188c7006501166b68d5704e232ba019c033008e170c2e480670d6e011417b92a50c6a08acb119092808b011404bc0530032040a022c0450a9a011c03380450832098a033c3ab008f00cca458044806700041e582130066011c0558da6808f00cc05585c50b8e01142a1962d008e084c0198e150272019c12d80970b861c1c20c9187043e32640758447115e464a075cd211a7a2b4c6c0404780020ff42018daa8073170c2e48261038900ce109872d008a072420a809700020f2c09c80331b4a03ac01c860528465134023403993ca094c5b2403392d6)) (q (ReplayFast.packedGroup 6 0xe644ab830888ef1fec61344718ee609341cf84710eca11dc160801d0ff61b4435e8c1310362be223bc293092a1fec5fe847715f11d96238824d0ee60e7c39487230e4e1d9424a801d0ff62ff43688af92cbe1a7c9c547658ee60934394872309560dd4238871d19ce274a255c6dd101911c638e839913121dcc0a983098cd60eac1d3839f073a0ebc38b801d08e244847a18f671ce21d9437e81871ef23dd41848ed885170dbc1b98a52849b12ac14587e70ee60e7c1ce82930f3a0ac45bb801d142e2b1c53a81530d7a08a41b9864f10aa11dc3f8918316de1ed4447824d1492021c2bd857d2aea2daa3cec4ab0fce1c743d9454787662d42255c28b0fce1dcc18283ab073e0e743ce8b8105262ddc50b8ac709560dbc1b98b1114ea49cc15782ab0a8e0032255c47716de12543f044a787563432145c7e70ee60eac1cf839d0fd60a2ca55906517021fb4686800c85171fac3f3871d060a0eac1d3839f073a0ebc1fa828b243e36345bf8a17158e00745b98b6f12e2168c75886fd0fd10fd633b80e3aa1210bc3a784a70956038c20583f48517563414547eb8fce1c743b9839f073a16b42d787eb1702003414587ed852649cc50b8ac716de549c58847eb8e760c141d587cb05620e7c2d78d8d0b5a1f9c3b983ab074e0e741d78293142e2b1c00e8a7516de25c43338373254e3a1475487bb0dfa41ec75a885524a6052a3f4c46f014a0f8c6c68ecb1a663b0a3f3c3a7215a0e745c247b3873a0a2a3b9c39d07322d7c1d583990ee61ecc5d687e59a1a1f8636f87e08fc70e645d847e1801a1c223d9c3050ee60eac3cec6df0f951dce1cc83af0ee61f843ce45f1873228621e2c6e70cd61c5c2f383c50be20fc43d981be8fc31dcc15883ab074e0e7c1cc83af0db62b343f08a808f7b1aa400e47738f7a0e646b8421184221dca3f0c2250fc51f5e1ce87c28f7b0e641d390ad17611e765d5921f00e226ea182c39912220eac1d3839f073a0ebc3eb8909147e1f84182837306ea26743de82b10f391ef611487e511c11e7602b906c860b1e7418290ad11e11e768568964860b08a416086db03da19843ce87bd0f7646e483d830520e21f9c85688d08fcf00fc01d87e68fc30b0451f803f007605843f0896511a223c436d81ed0cc208a43ce87bd0f7646e483d830520e21f9ea5d818d1cfd1f861ba899d06ea08a43f087e58db61f8e0f686612a521e723f0ca3f11791f5e51f839f05261f5c47681e712911f5e1ce89088f9746cc8fa91928f93446c47f8c048f570b1447547a99996161a039c3ff08864874039479d95060eda3c9c4d309b91e3690186991105172625d83ef085217bc48785c918e216ac6b54779801a49ca23cc66f0e322d742268479085e0e6c67545f3857e089cb2a407fa45a01fc05c447d8dc60ed2229c5f308de11f4229921f221e16d22f9c97b1396114c373957911520e743ee89b308fa2744229839f133a1de42f986d10582487c2c989d509a231ac37b952c8be7209483d883d13a911f61cc89bb092a25ec4e585f313ca1e340a9839f133a08a41ce89b3222211f43f8478d88a619c4abb89d488a7114c4f1478bacbe275227cc85b10fa217c3f088570d820c8c37784f90fd91b360f686cd223e21323bcc399137517ce22989e3215a443c335839d0e2a1b9c90f839f074e195c34685f30b6a0f842438eb68db308a436c81ed0f25114e948839d07320584856839f06d226ec4d9801d134e114c4ce4657a21e0e741cc86e9092a134c32b47779a86476a32bc66b0e2e46ac84b929104c624e467486568ee74c544614179868a1aba03cc57f00f105de0bc81772a1d1d960c5868a835b277c4df81ad174d1d7648382908e9f27dc1db4749a86a179a387c70b063d1be6326864717a111f605287bf102e11f4341945c8ddf1b445cf407f80fe0ab2363c68d089712b422546818292237203cc14d0d0201e227dcd8509f6379235dc0f71ef10fd6a848495243e0e7c1cc91f70d6a0fd40f846b7889a0e8a32fc6d90cbd1ad632180288d5f0ac499846a9827a1bf4a57425584aa32d4693428fa3820a3c299469386ba0eda344c153216903c67c586fd1edd000600080f08d0b00047cd404f8002013a026c001009912a600084a8837f00040df46798002229a1acc00106b114de00085368cb700043b244098002102232bc0011281192e000956a83fb00040fe4071800201c21f0c00107c118f60008b248a1f000428741f3800207ca31ac0010c9518ce0008b028c570004658462780023582303c001286d176e0008b0084ff000413f411d800204722e7c0012c4d17260008d9e8b8f00045fc45c580023b722e1c001263116f600095ac8b1700046b44587800250e22afc0011b0d156600095608aa700049ab4549800229a2189c001062514fe0008a648a7b000453d453380022482292c00113ad066600081988a1b00044db425180020942275c00113e113760008c7a877b00041de44638002118a25bc001250d12be0009616893b0004877448580024712241c001226d08de000823688f30004ac04471800251a2232c00125f1116600090ce88ab00045f4444d80024982223c001228110de00094cc8027000400943ef8002437a1f3c001245d0f4e0009414879f000424243cd8002478a07dc00101f50a1e0008286860f000418343bf8002) (q (ReplayFast.packedGroup 6 0x194498a85f9147210ec507869b86fe0b2454546518bde28ec0f6835d1c310d2e368897b13fe0ddc0b081cb14321c6c39986ef1116235c3da925f141e0dfc1648345072e0bdc23e8a0703861c4411290791445072e4ff873312f60dc4328869b03960d2c51c86ef11064284ae98a1704de1bea388c26f0b6e17242dd46fb91824a1450785b709aa09fa377ca410e6625ec64b80e7083641a413785c90b761b8c2a18d0d01f649ec86a41cb8d3627fc3288a4112f60dc40e58a172972460c44781e30db7325c368c5f91471078e07391c70835072e34d86e503960d2c0f186cda4d249b4137858a869717e434d41e38d360cd416386e521d60c7c936826f0695072e34d8651069a0e4c0e5833b0bf246447ec81e28397283c1a6865107261a6c4ff8a4112f60dc411385f91472072c7f18d310d9a288c36282bf0e66243c67a957d017e15ec5a246cd8e6a2c6234dd4450ca346ac0b08715221e27fc511865112f6022c00e82df142e0dc41a6873302be255c518857f029a34ac32986630cba281c2ac8a25147637dc831804910ce37fa311c6232681193e2c9825b10cd179601583d729dd0dde1bb837d141e4a4452045cb81e648d22e3c2ed0025158e20b805910ea12a42e784d68a6b101c975447780a2015c267845c88e3081c17e876e888b101c095875e862f04e49f99205062e0ef2182d3c1060a0f4e00f869a87a313f408743c785d6098a1e2c40f161217943d84309891e13aa182d3c10b524b7c02683d085171b94301871083d3041c0f4424d956e399a0f4c2bd2611079e1039262838324f41ae8f9e81971b6c0654165884a19b463783d30b8e4d4a071cf1d088a3c82065c66103da54aa043cf35206e0bf47fd403381c609343b983a7073e0e64019808702ca487c14990ad0195059607183ab074e0ac485681650382322c1fc4165874e42b415880e3075634341fc40878066487c071824d0ee60eac1cf839d07321c5c0f381650dd234341da82cd2522021c15782ab0202030e08a87c0810f0a4c23b8087018505960f3803301c609343b9830507560e9c1cf8165055e42b41fc86df236647d44244165a43e0a4c0f4816124e600345058a471402059452541e9a43e007451e8a0713fe1b3451d41e78066487c071824d0ee60e9c1cf839905260ac485684770a6a021e0f487368067038c18283ab075e1cec01987cb08e100ce39d873d0066038c3b9824d05820c141d583a7073e0e741cc87170526021c14583c5141628b451382290cce1b7418481e70b965394a718a4703ca179c20783c707e1079e5088a270cce1c5c0b08709149616d41b787c909aa079c0f289390e92291a184c3c514160a4c10885b5061247ec8fa927305c2292c8b682cd059628041b981e7148e179ca1a802309de056c42143c5801a1c24184c5b523f60fe2145c0e3075634341e24087874e1cec1d591b301c60c22019c3a7006642b41d5830501c60a2c1fc4033873e0eac1828773049a038c14583a7056242b414982c1003a290450389ff0d7a0dcc3278033106615ec0438dcb2aea341a29ac96f06e62612065c0cb08ef281c0f38a3a88e301c44bd43c5874e0c2685683f88517125436f87cb191607060068a3c81c709343b9830507560e7c07186df02c234348d991f50f96322c8b68535001a070483295790b260a2c5528c1322f61fbc4138c6b184d0a2e1608ab3183a2c1461a883d0dba041c26887f6838305841498c4d15f22ff455283732be1038e1d390ad03820e7c3b9824d01c60a2c57e8293092a0c2411482c1251e1fc43df925d18010c261608af317ee08a492e83090f750a2e07181c105160f1461543f58dce179a1e2c28b03821dcc126839f182e054c16086dd020e16642688db10fb220941808c6b003a13442cc86fb2a5a2bf2184d07b13ba41c2145c28b0cee038c1d583a707320ebc18487170e6207cc0af856308a50c26277873085170a2c1ce9253073e36340718399075e057c2da869c8517038c2da801d073a0e7c6c683ab075e1f0c35440e3873e0e9c3b9824d0382038c2c985ad0b5e0a2a16cc1070ddd0a2e8fd8afd1802305c11480a51ade14ea071c28b07560e741d7921f01c611c2145c39f13ee54246c640e3874e42b41cf83992b1a487c0e08773049a0b0418283ab075e1f5c34e80e301da0a2c35484ef0ae90a2e5838c0718b6120460f41c18ff60e743e183c5038209343b9830507560e9c1cf839d07320ebc145921f21720fd46c68bd706ea1c74184958d16a90a2e1e281c1049a1dcc1d583a7073e0e741cc83af052616b42d78d8d05160b641b78b4285b30b644e286d08517164c14982b108ee050414582d913821b4659695f115790a2e38e836f06e60a2c51b824b14c511de38e85170aae1b4408384772be22ba2368ced902963bb223bcb2b06462fb21e2c1c1049a1dcc18283ab074e0e7c1ce83af0526038c6c683c506ea1f0c5eb807117fa57c457c43c5873e0ebc1d383ab060a07040718d8d073a0f1439e86710cd611c600e87c310a21aa21e2c39f075e0e9c1d583050382038c1ce8211049a1dcc1cc957706130b044ce822906124ea41e282b113c90f1638e891686130a4c3f887ef0f7e46e492e89c9139e47cc15883c51399038e33b85af01c507063b9847106120dcc1ba847706ea07044ec447785622642184c47108ee) (ReplayFast.packedGroup 6 0x28fc00c8017073e0e640ad81cb9222051c0e586899292576448441cb807e00ec01e81cb1da6061c73546518d3a0242150c39902b5072e01f803b007a0a820bec66b0559006e0be872f02fa072c1ca890b072e23c41cc896d008a299c49893bb18ae234493a889910b6006c60489648037006400b85e90cd2006c21b815d2a19072e0be83991db6238c45c8051002e026c01d817d072e23c4029803f007a17bc1cc839512ca25b4485865111a235144988aa7124e022c6e68de3030e06bc700417d8396058448c88b902fa051c468417d8d12072c0b088f10bde259433089190d6e25b436988d112da23c448c88b907460784481836d10d205f43fa8593126e2c2c4a141cb8d1222e40e5891911e223440a38edb0d6f28fc1ce89652b9e242a0e5c019002e056c0e5434b8eae05241a541cb839622e40298051007600f40d780710d391a2600c839f00a61a244b6929102051a26344816112b51a2602988b900a206bc01d8019002e056c1cd803d00e21a2434e81ca8d4b1d0446646899216246416f896885433b9c73f818d1e7908b611682a10cde35220f0c6e503c119760288057099e46ac5c64657929e1fec4ad4471824611c2328c8f112ca07b4485464f814a010401d894681c7041c07145f58afa1a220f0c03f007a078219ac66f0eb904363be87a725ae043214fc66f053d078619a81e081f303e4506815a8be33a1c0c581891cb91686358858b04f9166ea888cc1031206047b744cb899648ca2cbd47b04c515fe3358454853f2d7422685ef053e105c43a455994b60dcc58943df87be0fd22a3c15309a20b0425587230b35149e7e18ebf030e3ca2231c52b09a6210490643b38d7e219a1c8c3a91e99030e02e806100c6030a04ac003062a1c540b080a10a1a024404a84630b1e15ec3978593221e251400e8e3116ae1d145c38bb3185a0d5441f9183107a2fbc0b0839101410c560b0813a812b443c04a85b9073e195a04ac095090e1ee204ac5b108c61cbc88784d30e2a0c54131847d05661bc429381050cfe163c38a90ad212e01242ac804f12ea2dd41d483a7074a0e8c322826d09e6025218ac715009e443c0828463215a16c435692910e5e134c18a84ef0a5d0c5635683b3074e181c18a83a289970f5c8c644638e6205840248002887f034ca2f44238846117221dc9ad01e1000e39790971326000c4e8910f13aa13448d589c308a633444bd89bb08764a444d3443b844e0dac45d400388a6000c8878cd080071cbc4dd8161212e264c38a845313d6000c28689a706d60074365886919b1106e79181811f710dde38a848486a3149434e433f9e9a3de40b98dff0a4a0cfa1a5c59f06a904ee948813a867f0ec434e41e38a4a1aea09dc3990276078a195c5470a3a494a0f1c0a1073e02448d59097073a443c4ab815f003a1c542928f090d3a18440198495014e0cac0f18ee51bfe39a42cb824701e20e9435d41e383123c0476c8ddf074a05d40f184ef08590cae7678df10b2e0cac045810716d5078e0c48cc10dfa3b82048c09103c60e74073428b8a860032073c09101ce078e52187430e8a1f7452040e783c629041a581e31482039c048897b02c2028402491ab072247ec51189ff00f228c20f1c97b073228641ba80910ff60e7c50386df0e2e285c073859312f60d3416093a90d4a1fc4518885b0b5a16bc604800d147649cc33885f509aa0b8449c83f12411039e048897b039629040f18a1906ea0a2c503833f142e4ea43f8885b0e86290c60480e6867f072c52080910e860e74521428b83962904048839f1711078e0f183991485078e0e58a410e8602420e5c09102c200740e58745148505362bf814c839702444bd909707320e748d589ff1432285c1cf8a23087e281a073d21f1475024601c8a43073e281c2f88a3d0072290c1ce8a1712f602444ff83772752460c44787f110b6235c160834d181228ec90f85930bd228e41a8929114821b0c3528a492a8628c407383cb1889024651e8039148619ac4bd82b1073a1a3450b839914320244160873f073e281c0e587f1069e0dd41b68a410722283a0e5c97b10b6302451d85ef014201c40dcc1012605024601c8a43147a425c52086e714760e7450b897b14320dd404884791056281a048c039148628643738a3b073a285c1cf89572b9e281a01cca3d0396078c01c8733012206e42dc81c58a8649ec76441b991960cfc301888481230ac42f78a3b04de00e4518897b02c2106c5208a2b01222894ada804d0bf2288c5198a39008a1b0c50c83750ee1024626886d3099500e60dc8a2b0072111c51283950bde285c51d84790122281a01cca1912f605845208375037228ac2f78a3b08f200e40e28a250b420f8c8e441c591960cfc1454039940e08a451d865d1456285c9d481ed0fe2460c42d889d007207120dcc7190e66232c37184db0372118c1f388f90d6d06e6507843b0e32315c23e85f90372343221dc161148225ec1bd8a190bde28ec23c86d3140e301443491830b26223c61091c71445078e0e590972889072e3998a3d03c6511c0e5834b8e5e28620f1c161147a078c0e583971431078e520897b0696078c503866513fe0d2c0e58a190e66096c51586d50c9e220c4488395087623a2327c97b06fa1b6a21dca1704b627fc503822512f60df432780bf238e37644438a230116))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c4f2400392f6000c1ef81cf13d60e744d9825b137607d44ce822908f202ac4e888010dba041c180850928dd07d60e7839f13d502ae0e789eb073a26cc12d89bb058219ac38b897b00060f7c11482ff13c6487c37385930bd22784361847913a21b740fa89d52af2272c33380a50a7618740a081e50a12179c18080ab20d20da448b8263064a539c1728e99260646c223cc3df05fe278c0e789eb0bd2278432385bf04b626ec335897b092a55dc3c589ca85ff096c4dd81cf13d60e744d9866b12f60bfc4e884952aee272c48089d485ff0b04083930884b7073c1cc89ea839f25ec39980031e3227ac479801d039e274400e86e304de4a1426988d51a1a17bc1a489e3095e34ea0e7c9eb0b4a000c78c825b1376188c4d982c1039e0bfc4ea899d0bde0f7c4f184790d1e264c44a907b22f5188e0018f190a1709bc19d86e5179a46cc319425b93d6188c28585930b4a096c4e8450b872a26cc36b826f0dea0e5c4ce86650a124a5c17f8899112e1a8c15d82bd10b6209c23e82e1134e2744370834506fe041c567850b13c62194a6e8efd080247748ab462393d60e544d98cd10c46269c15e964f05ff1b5c2849297112e46e48b882ff24962742311c39519a226cc13783450d360e5c68693150a4a26744e885b7170614260f685ef13c50f8e1f184f980062d921f1c3e30dbe0a2c384871724e60fd61a483cc87c7000c67340118902041c2d183e300210f7e00189e8860319ac38689d1073a0c0400e86cf0d7a25ec4d982c107be13e44f0864707ea15ecaf1839f045226721fac9d112f6041c6e5905929860e7c4ce82290db251bc4f181e507e913e628486cf262217a44d389e308f213e4604899c8a1316fc2e0960b13c10f7e16089d5128a16642688be70c4a188a180c39d0cd6007436786bd12f626cc4c9917b020e578416082270fe21fbca37857b10b646e441381e506021bf463589d51b96272c2d1887b0a120f7c4f144e389c600aa348c4210b3a054cb2f869f0d221a5c3508be28e7f19dc241442b886e10aa2b0c5990ac107be0f787ad1335136626c82d704c51cde61387358b3e024228fc14906a90c1e21282ac85530aa422b4213810241a2046c5b509a6150c68683070bde0234297926d0a3d05660ac82128e470db48f446fb94060d42377c41729cd170e37885c28db718c406b82fa8da70adc22b46d18dc603e626981431a19005e00b80f88997005c2654597802e165a35dc0170f95179600b85e486ef005c1bb46b7802e463235ac0170d691a9600b88848053005c0144289802e0a222fbc0170bed1a2600b898c8cbb005c5474339802e0ce232bc0171cbd02b600b80ac8c9f005c74d4451802e11422e8c0171b4514f600b853c899b005c2e84199802e0662242c017175d11de00b8c76827f005c09f4473802e510a22ec0170ee9115e00b9306802b005c00a4447802e23e2215c0172ce5108e00b848487ab005c1ea43a1802e4d0a1a3c01729a10ae600b94d2845b005ca3d4213802e51ca0f0c0171005072e00b93e68383005c91541b7802e48a20d7c017265d039e00b91ca812b005c8bb408f802e36fa03bc01722d9019600b918a80af005c8c94055802e419a029c0172255014600b842a8083005c440403f802e43b2015c017005500f600b80648077005c1a3401b802e13cc07f8a888033107c5e44017812200641cc80168033005c028801b00aa00641cb82b9212e2e3200cc01700a601440d7803f003600ec01e801908ba14c44d7808f007d006600d865c802f006c02b801702c22e3200bca3f1172006400b815b00a601440d7804080af015c45c801b0276195a02bc03f1172028400d92911719011e04a85b680830e741cf81ca807f00fc6cd801b00a6014401d803d035e01dc34e91c7191900fe020803d007e14ac02389330b4624b2023c05100ae006c2668041007a00fc2958933008e24b204bcf870d063d92023c03f0082006400b803b007a115c12684ff020e3b0c052818d1f02056c1ca839711cd00fe01f91c700a6014400c8017007600f40ae81af0d3900fe04b8053007600f402b80470d3a32342a78afb007d025e00d809700ee366a04bc03d0076011c34e8c8d1616006400b815b003600fc51f828b0742258c49a88ef0c9e24ba01fc01b09de11da00dc05300a206bc00b8019007e057407380970af6427c45c801b012e160c2148924812f02440738097007e014401d803d193615ac23981b713fa22e400c801702b60144020803b007a015c3cc8589099224b41268955030e05cc10941b78b4e24b2073c6b7003622e403880e70b0624945538b530b75039e07388b900e200fc38c86b70032005c492815b154e16ec1b186e3077a2ab2073c03f0ace025c35b801b0cfe22e400c8017007600f421c815b084600e422388df06fa070204bc6b712b900fe35b895d012e242401d803d012e039c34e8593003622e4028803f002e01c42f789490d1e225483d875524fe24440f0809d124a06dc61088df11fa0df4045839706fe1a2470c41e1812e039c01e803b0d3a1adc55394a4836f1adc11680450745025e1ca8091036e025c01d803d0d3a012445c41b78d6e006c04b81e1036e24543a0891e836f22e401d803d06ea06da0f0c6b70036014c028805500ae1a94469409783c2025a35bc39d1172014c0288091035e) (ReplayFast.packedGroup 6 0x2416d82f505e23d4c7b68013000a0a3447d82f923823e1410580c5024200d40168cff27f2101c03940058026019c31f800905e23db417a8f5304160b6c7a58cff0a4a3b8c6fe80231f0a009c00280739f12162c10580c5024200d401693f907fe3dfc14685190789009e03380231f0a004c31f800905e23db417a8f5304160b6c6fe8f4b018a33fc2928ee3006a00b417c828d241600840d880b101aa36841228027039a3e243d184f112f23df2011c01300ce18fc00482f11eda0bd47a9820b19fe149406b848b00460be414680b1004207fca5896528047035c0028f8902720852009c0670c7e00241788f6d05ea3d4c16d8dfd1e9633fc2928ee3024200d47ac82fd00463e242c5801300e63e14247848b1f1a10b47bf8503021e4fdc3c2407380e6100c2788f7c80e7082c062802d27f1004e0d98ee305fa082c7a580c5024200d40398f8500260ffc2018f7f1efa1464909407399fe105427540239dc63d6417e820b1bfa3d2c0628121006a00b400280231f0a47041368c5d0f4e1d4c1fd80cc804706cc1058407002707bc5df826d1b1a3d8a002cdfd1e9603147718121006a00b423780051efe122c24d8f851f1a10b419b83d08013019c6fe8f4b018a18fc67f85251dc600b40098023003e43540818f6d00c204e47c48009015e3d6417e807319fe14947718121006a03347c28df9001e13dc1f88f7e819b33fc27540af80ce18fc009801f21aa3db4004810302723e2402f8f4b19fe149477180af051a1842057c0211bfa0314016846f015e009c0fb8f8505f2122c0028f7e80e711bc01380051f0a122c7bf4009840e082c1068f591ea600247b1401380ce37f47a580c519fe1494771802d002643540818f6d00b204e405980b11f1201cc103820d1eb20a047b14073804e3e14630800f1efd009e0908035080e003c3b18f7f09fa126c7c640138c7e019c67f80ef01d2009c7be80cd0025009e03380e928b23e147a580271f1237f40628cff0a4a3b8c1e58073016601644f983cc80e711bc24d8f7f09fe01ca013c06701d251647c280271bfa3d2c062863f19fe162c28a84f11efa100c221810b1efe144c3fe881d097212cc7b1846f22e9042e20693f081d3019c67f810a80cf10fc31f83a5087e18fc0e7804901d2019c38441cf887e39bc085c525060103a621f86ab1cde073c31f8301019b1aac024873b0dc616ec2db84970aed019e21f8d971cde18fc273858b09e2073c17f80e902460c6c066806707c60eec1fe820109ee1454216810b0efe1e0c3fe88050a260f9421c846f1d11080621f863f09e20c6c737858b00ce0f8c1fe83bb0272295410084e7039e0bfc01a81550dbe0c946eb89c70ae6219a192c43916720e9c6f34067882a14643b580670f6d0336273843f1cde18fc2c581cf0f4204e406683e30a32103496483f709360c062168090819b10fc2738e6f0c7e162c0e782ff1b2e033427b8503138e1cec9f740cd996618fc278831b080611b4018812301d200d4737858b019a383c41180c9179211c46628515064a271c18084b4819b100c018812301d200d431f80cd134a11c43c1832506021e7a1f1cfc902ce39221e7c4910a661b6c1e743df8d02185c5d143018416083418080091b410cde20387830efa457c29a80cd1c1d0c9619b8f9886373f040b38e4286033e4c0b38e1685ff37b40b38ef6842b106410a42e581c2450c26442c381b250ba094c129019a09d2096c05108cd026e1a095cb05ed01ae20b84bd007900fe1ed934d007e17ecab9809b0672538461b403f858613bc2c7858907b64d3483f843905ca105c25e8461007e00f408f8101025a04d469c935505fe1c6c66183932c3a155c6ca8d171aee35346c48cef18f2081c202806a85ff41fc20b83db269a12f401e8101145e04d4096803f0b1e109431e83cf0ac619eca4083b707261a4c32840c19ffa3b2c79c9027018240e2172c3db058641fc9a69571013614842c782e501b6036417982f5076d0b96a028425284650b42ff84a50cee30f204dc0590202375404d42c387b64d34212846b22ca037404d84172846008408094ee84d714741da425b826a00f20f0c67f11b5073e30387c28087104c02185c70436174c372831a827749cc36f863481f31ab417583cc81870e641ce825b02be02444a282ff01f2134c001813b039e09b437487170066030c2d880a1076a0b2c0f09243253a07dc3c3826b122e3d7c7ab82711ce1078605082e7076d030e24a86e9039e09b48a7803304b6057c17f80f909a60074001813b01221c5c1618801122e0ed424e82cd0186487c08083f3022a008c05c869d24860784a7d91348587057c04889451ef2487c04882e5058616746138b772b7a2e8217fc25b0dd21c5c91c849507520bfc17583b485ff000c07c8049039e09b404887170c220d42172cbfd17f62dbcade8b9684b712542d684d30dd21c5c1cc839d0d6a565490f80fb093a030c1f941f587322e8207cc6e90e2e03e20e7c39f039e2be4335913503ea024400185ad0b622bbc57081490b02163441f9183073a0e64563927f159907d60fa8002839f073c1cf83991599073e00181cf03eb096c09d81f484b705840fac39f15f9073e0488003028e19041ba81cf0b2616b42d8839f15de2b8421085812169073e90f8747003a12541ce8aea815708a423f40038006)) (q (ReplayFast.packedGroup 6 0xebc04a807100fa1a7464a8524816309541a8407d875e025403882a7056e4f5c0588d8d0042007c218807d0cda0ddc40a8455092501560388002805f067c017805506ca0d8c7908003024e37b4a4e80db17724b147518efb03f602f41d5872d1e2e0bdc16e8eee817b335c0df402f805e044c02a80bd21ae1a4a089c055017a044cb3141fb886e1cf48e3419f80aa3c8466b83b11bda000c093c173017a3bda017c0551e1a3c8401782471bda403c1218efb022742fc349402f80aa3c3405e8ef7005e049c0fd819f012100be7868055017a3bdc10c8113064200bc0fdcef71cca02440c58395072e0e644c5899d133209c413986d7060646ec855411380aa02f43498054805f3c840b990bf1bda3beca7c802f04123ccc3419399080e100c12740bd8f0e37b41d78f0d01da0eb408983a91e423c5c73280bd296a3ccc106824703f61f1c5d487cd005a399410c9409088a093e79384f11e6d044e0698112843300d4655420b87b64524235841725b905960b2957483eb1c64408877683e70bac23e41c7a6aa03d20bcc4e528cd042e214865d0a9a476a07ad4c30bcd035e0ce893d02d6182a068c22703a21d6c12740b7816e19b417d40cd84de033437280d0819b0d1404a80cd076e01bc00c826d07460b2409a83672606241a066d33d06fe006413685ef07460d1413786e5058e03343d4870e81a30b1c1de926c819b1b94366408d812a034200cc019075a025471180e12912322a01dc2c1045219840f68c092b9e4c2442f818d0eb100661cf803b01ae2b64085803b073a0e6400c958d01ae2f242f780f5012202540b0817906d211ec1db808d019a297c160848117c905e604880f500760064ac680d7179217bc0bc839d01ae00ec5b541798db22f62085c03b073a0e7c00c958d01ae2f242f780f50dbe453c2d7809115aa2d9c08586d91785035e2f780f5073a0e7c00c958d0dbe453c2d7809101ae042c5f58ae117f61b645b7410b81ea1b7c8a780190b5e0e6404a816106d211ec1db808d146e0dbc1b58a9681af0e6404a816101ae042c32485bf083a17bc07a839f0032563436f914f0b26025417082bb02f208a45748af70cbe12b471141798e2645e43f8953f108a199c57b410b81ea0e741cf80192b1a02442fc810b0bde2df46088af50db230e2085c0f50bf202540b0836908f60edc0468aa306e60dac5a540f587320e7c566839d0032563436f809105c20aec2f78bab16be4c240838b9a803300640fa810b0732058400c8bb10dbe453c2c9839d0bf207cc0bc8b6101ea1b0c8d18b5a82f3042c1cc816100322ec40f9839f159a05e40e394d71116216c2f7885c82f307cc20f839902c200645d8857d02160e7c56685f902f217bc5d585c10cc2302442b8755111a34da0f9c03b0032042c1cc8161176217e45c886470d860e745ac839f159a17bc4dc8bab0b024ccc60441c78dbe453c2c985f9164203d436291a3173900661cc809502c2006406bc36908f6035a085c399012a0da423d816101af0edc2ab808d8692025406b40198032058401d880880330e640b0808d0216006407a8c0e8033042c046809100761b7c8a785930732054c0e38a930fe61d5c2ae80f50031071e1cc839f02c203d4576410b812200ec36f914f0b260e741cf81c702a6042c859844f24ae2b0a0e3c08d00760e741cc85f9073e1be407a8b71181a2b9c16086c32bd9042e326841f0be902360b0839f0bf20e7436f914f0b2600ec048810b011a1a8c16081f3038e284c56441f3811a0b0434a8161073e17e41ce86df229e164c01d80910216193439591a311062b148508bb513610236048803b0dbe453c2c9839d073217e41cf809504de17640e386f903e62bc436195e304460f8404641f38bb208a41a795e30fde1b0c2c28b78838f0e741cf816115e62dec08386df229e164c0b093a90db21fbc28385ef095630ca085c10b16da2b7c9248bd48217042c561959d16d1042e0858adb15ae1b0c255410b84521b648de85ef17a503d636f914f04de16c404640d79c46082c06e847280771b7c33580950d1a1814301864f098a00ec8d9409580660e9c15b82a704de025407a83af01ae1c4448780b704320ac40b094dd012225445eb40958432042c07a82b701ae0ad41d582b1054e09bc0b0867f0dea5374a40810f09e61b4c34380fd0b2207cc17d81c70ad602540f741c7875e071c23785bb0ca1071e1d78c310356000c048895114e60e9c72581c702d1086608086d282771c5c09d42158e321722105c3450431080621285ce80cf019c4cb41efa32a16f20acc7331c8d014e029815883a30dac2f941cf89ce18aa08ac2e90229073631c86da83671c6c26c41b18c8e17320ccc58b1aa5046e0288198822b1acc2af410b856e0ad4085810f8a96153401e410b875e03d41d380ac81eb0adc68686030075035e19d86e50d75033606680d681df01b45c040e9970a3a7c5c340cd8e3a03341bc836f14e1035e53b8b6306d62c4a066c5591619031668694dc815f31243a18c4680e707441344023835a008c548406780ce0dd41b88ab280cf2a141be8bb6804f045408d84df01ea1372009ccff0e361c644ab400580260014a1983b127ae2a8495e871b0e2e1c640d68a912b6e008e3a183de8027001467f83b080132aac3a18aa8800b10fc0338cff0a4a3b8c6fe8f4b0c7e) (q (ReplayFast.packedGroup 6 0x315401c85a5182d08f603a835d2bed08ee01a8123179504c61858131095d08de1e7828e844f0b14a128262809b01341f78c37013901062dd80bf1fa1009601282ad03de08e411a8040842f04cc10b422585320cc20fcd5790b5e1b9c075410b8b12042a090c20108d101e6001873300f22e1400c8b8109ee1de4588801917021b7cabc84f706f6048436f800d0ef21c5c01981f9074a1c220fcc3f5076d048600c8b81073e0ebc8a1929d18520ea40fc8120838f41fca9d81c684431bc41da419f826e067a10bd2530dca161a107c47d0b6d082603d869302b50096012801f01f60102102cb170762379a055c0ab0039080e05587dd168107c60f8888283f716040a4910d0ab507c685094bc824f0ebc08b40ab8e8a01e43a38b410fc61d1403c8b41073a196467380910e8e051c055921f073e311cae78c9e81571d1403c8ce71682030c04881470e260d343a38c17073a196408386cf001a537405585af1856057c09386f71dc102ae3a280791682030c1ce8ce70b26024432c82c1028e1d1c60b810718020e7c0558c9e83a3166436e870d0a8e1c8409341a781a642a46da4161882e038401e415d857e1b04439414d873e2b32093c2c109a223d42b084d12b7504460c781911cc903461a2809f807230f2023c5110b8500e6397804701a2027c03c81610fba1b2c01c8bad221e425c8d58ba115022e3c001808b0142057c4ab873506aa37fc3ab94a91136454494b8acc8073027c03c87dd0d96000c01c910f12ae04446138b3700ae1cb484b872306da0afc8d5857b153a1fc49be8bcf044e2fc43148e250896308a088c0790072011c1cd872d00f21cd43ee86cb0af6163c088889511d24a5c30f81a715790446897907b0a3e1c8c5944047808e1cbc03c87330fba46ac5ab40478122000c397929100f21ccc0b0804702223904a5e910f0fe60d2c5bb4111808e1cbc5af40478e5e4a4403c87330fba1c5416f8b1f0646000c8878957008e2e840af87351ede0eb41d2833e81a3443c38a850d06660e3400180790e661f740b0809110ce255c0af804708760cfa04fc7dd0e8a01e603c8002811b06246ef4079813e023421c872f1766443c0488e45185a01e4627929100ae425c5a49609155638e406881d1044e053462087f10ca61b1a03cc09f221e30b43978bb3011a425c03c8aaa808f443c0af804681d70e7c24a8677085e542435a812726b204440f840dd87223de2046c08d013f0c54229408da3562f82035c1b5041e1c2c2f481dc80c7082c035914880ab0404164808f00b60234031839500a9018e1648007120e0d9c6b381d90d1a521ca7d92250cd20c4403a860d01fe103c2284055800e0e64164808f00b6018c02a86690d19015600380dd011a0b24047890706ce0e1c38d860d00ba104c207805509d2149480682631aaa1bcc6cc852a80c70b24003808f120e0d9c6b38339186e08dc8f380e50592001c047890706ce01d404f907f05e6081202dc06300b603aa06ec007011e388c1648007011e04e438d890706ce13bc076808d1ace037403d815d03f6427a06ec2c9000e023c38d890706ce0c5c277808d1ace0e1c10180dc840b023c1db420385921c6c09c81fb85665142075c03d08ba080a06ed09f288e000c300811281b72f5c04840bd8e020ef2047c0570005015690680ac80a708940654007a96a0e5c05e91c10592023c8a28055072a53748568399040a001c2dd80ad278201140018057017e014a05ec4c1097e02f4080803c817b0b2410c408fa15a0e6402a8007011e12eca5a80dc81370d0c1a0803c811f0e5c8e08055073216dc1ca94dd215a0814164808f01b603841d682f7082e086c12d408f872e470402a8399215a001c1648219011e0d0c1d6864f01b9023e02a83990b6e0e54a6e90ad000e1804a5a80ad0d2602f42c880911012326a02ac399000e023c1648367013613042628387072a040488c80550b72164423140558e360b2400382050202023c04d80e109820d9c1ca911900aa118c2b584a88137040416480eb2606026a075c1010592023c1b383952232001c01e8411081612fc29585b90ace4832047c101059208c411d808f03f60a240ee80ea811f0b240808417011e03841d682030079023e164808f0dda08ec20b823d040a0edca0d82f3099a17520aac71b084608f401540dd8b2202b2029d44717ae12c43cc82471e35001e20a82c90e3604e4104820509de085c01e864f01c20374260815509e203fc159826b0a1e1e4c2869339043a0d9c6de90ad072e2194003805304924e3a003d57d1012393c8278fd702e6001a10ec63b047a08ec22842198442080a10bc2c9296a026a104c1fb08ed0816a5a808c83f7087410b419fa6ce1b848d9417d8cfe135a0bbce7b03263b8a090ce9d0d063aca08bc2310e36045ca8683670d5a18d208bc2c32bed01a679d8fff05fa40ea003cfff2052393c8278069040a3b3408b8f3b1c9e415c7eb905f0242001a093d1f723ce045c02e8d188227326c0bb8bd681b71a74a23407d8e2e05f202bc07d0272106402b407d875e025403883a700fa0ebc01982a705620adc39880ad09a6036c9d18951012214b45eb86a7016d036e03e83af006602b4080920d0826015a03ec091075e025403882a700fa526c8ca84ef0a4a0eac3de40bda982465407684f3258601441df846680fb) (ReplayFast.packedGroup 6 0x183c1f685df065d01de378850d20fe086c2698263242e0b4c168805118ea0f5411982ad0ce2027a02bc3db0a7e4832029d0890f2e1e4431094ca8067023c019809f00ee015c1d383ab015a014c1ca8d0d0139014e0198057015a067c03b809f052603bc1d180bd24fa0bfc02983ca817b027c164871b017902b602b810107361f0c0e5803301de0a0c15182a50122027c1d383ab075e039c86384191e5602b4150810704220cf4a5084a30aca058a108c5bb017e093418841cb8066027c15181cb09ae236c13d828500ae0dc493686a7060d02761d1830d04fa0db404e8ea080ef01dc14e805700660e9c1d5809f033e084493d926d21fa0ca493e82a1262603bc8ef81c305fe19846048857223a211c44b94d501221e24620421180660aac04f82af021d01de0198211013e0a0403b8bcc8423015c1d383ab055e0a741558033075e0be410883a32a1a0be43e18091013e067c18b82c3007207b41e8927b015a0a841238107106e3c1218bd27d027217da17fc039188503561e78bb280af02540198056812b4e8c17f84a7012a02441d383af02120d9406a82831b1a52cc24d93f5093e2c6c63682ac85ff129c04a809100660e9c1d789f705fe2f5c2db8567269602b217fc4a7227e501c5e6419f86162be204ec5eb0e15025604a831705f608c415782ab074e0eac04e810f065218041b3409d812a0c5c17d82af05560e9c1d5819f013a45140878328833f0c5c15782ab021e00cc1d783ab074e0c5c17d8231012a000c194836706f216240564095862e0bec04a8033074e0eac1d783bb07e608c4194836721ba34340cf80ad0b6e042c17f43f385f60e5404a809100660ebc1aa800306f603bc3e18ec90542091c08383f287770c5c15782ab021d0b7616e800280ef106403b43a185920bda1bcc3ab293a2ee403a80ed02b6180445883791a1a028203bc13900ed0a866098275a5820a9a067c395079d03261d483a0805b03241b2400f83760ec4067816d09de1494048808d014e00b427484f320d24bd4ab8846700fe356c213805d1d5643a413a8957074a0e7c2cd8867041a3e2c772800f1f0109d627992f52ae20e5c03f41bb875205b20b9ced11bbe091476a416d8192149421f812586ca0242064c43f06d20ec406483f50c7d032621f8369019201ec076815b0e9e435c15083ba819308dc21f83f906d20ec40b683fb02e62c3c7a380c909e613bc53681bb02d2049427e853904ea20c42378807148a12e43b043fb8a4a0fea0b6c43f0a4a0ec40b683fb811a02421fcc43f06d214941d88f0107eb01ec076815b13ee57dc18b82a107761d3a1f9cdef02e63be2150c07b01da0a820b3cd271a0a059c6444217a67a085c87e43ef9a1a2c6a1f2c04900050f8e085803f0b650f46087809e879f2a6415843cb80122a9202bc00300ae027a1e2c0731a090f062d3801d0e820a3a16fc543013d0a26006801905be041c144428180da0a021dfc3a906cd037e07080de8777015406843358e361c64137919500e633ba06fc0df1c49099e1f38d29085508e61908708846b16d413380f4829708d411c80ae81d716bc07541099582052c0844177812230ec57c8bfd184e0cd45d6402f8e5200ba088ca8d022205da1c9c3931e963a340c88fd68727324c6bc422b8d6a514c115436d858e1b9419d830d063d06b60d6932a866b191c348432f8d6e29e2189c3db109e121427a423b840e08ea181d1c71791090e16682cb045a0f042e841cf8afa2b745c78691178906662688c26802307b43308010823300141b640e38e6e038c24a8c4e81c70244613859d17f90366a44805d026a153c38084ef2912036407084f108da139c09a8393058a18d413f811909ce522427780d901c213c42368393065e1c04189858b01be06640e782cb01a6037c06c80e101c600642f783a3121a0cd2071c46d00060cc4071800d17b6090c55240e3812211b407780e306060024121c2430879038e60980e317b50e4e38c80138602004a1c8cc270b2a304a1c6cbfd18862be42408c128487022c3bd8609048638fc2208e36870f1bf471e433f9a0a0cfa1bccf1302050dde33580330d190dc609c847686db149449e431186222ff21b5c5f10a4d0056164914500290d9607b841b1ef102be38c84e30b2d00e601c80ae801300e400440238072008a077c03901dd0d5601c8eee869f00e440a434b8072124a1a4c03910250d0e01c83f881d300e407443418072268a19cc0391ba10cde01c8e6c866300e448b43258072566a18dc03916a9019e01c8066862f00e44a843158072570a188c03919c5056601c8158861700e462843038072306a036c03900d90c0601c880885ff00e46cc42fb80722002178c0390ecd0bae01c88c485d300e441742df8072599216ec03924810b5e01c8d40858700e462642b78072256215ac039168d0ace01c8c54856300e45d842a78072305a14cc03917bd0a3e01c8c00851300e460e428180722e2a139c0390725060601c8aa882c700e42c8408d82c606040c2808c830337bc0c08dfe84d70b5c01542678e32138449c41ad835a18c41c582f30d5e096e09a87872116099a0d6c1d7035a04d40b094e6835b0ac4199933080e700e40d68a910e8201ca0b5c16b19c205bc634416b82d6096a134cecf02de378212dc17518c9004e8ca8012849f001449e42478072)))) (q (q (ReplayFast.packedGroup 6 0x252c1c68057037a199c052867101ea14ec30e83b9029e05440f58750811f014c1cf8af880a70354627804b0582309c03282c30dae304c04881070b4a000c1ba927f028e4df43ed88890fe6460c3ef80530622067c19081e50f2a22740ce867b03361a3c01980a318860edcb0082910dc209cc0a583eb0bcd01960328c2680ef445c0688d0c80cb019406182c3222e1b8c0d984db07ce150c98f4065809601dc2a186e300ca49b418d406580ca030c627406580ee150c37182e10576030c03285ab0b26136c161808f112e22548dc81b1187617ac3e98c42811f42ac331831080ef030c028406581860b0c03286bf222d019617c87c28097012c5c0839d00c901d645f82c280cb2e04942809e8097012c61340638586191c13b801f1875015e2d18bfc80972e046098003073a1c6426a804b1686024462785a50daa014425b82cf175a35d41cd8af880a30084627404b84fe0e3c04f403d80660eda01ac03308f500868c482c2803f018c02b907f04360f6c21c801f00424e8c02886f50bd6042c01f81d30096043c22e803d0626047c09a80fd09d200d4ab8826104ba095c32b860100ca0c6c00183df1e863dd443f8f7280cb074c37a84390e36046c1c1873f050e126485d88670d3a1e6c54380c110fe364201ac01f00a200fc83f821b0096008401e80fd03a6042c03183db006a057c08d84890d12025411e4035803e014401f907f0436012c087831308c2008401e80fd026a047c22e81d30216018c9d1842507b60194241831b00060f7c01a854900cf1a9c3844065891212443828688806b09040b48f711e863b647b38cef0062101401a82510cea3d7a028c01f20fe086c010860f0ce6015c908842500c60194241815f00a10196047840880a3018c9d1801f20fe086c010860f0ce610940258483007a0c6c0018139026a028418984e900a204540924051a186027a010c01f00c60f6c83f8061082e17fc6e79571007e019c04783cc803f018c02b8021242201940288061081e0e4403a90dd003e02642da86a700ba450c05983510685019e353845b00ee154a028d07f04360084307806503a6015c908806307b60e44033809900a201d42ef81030a7a135c18d8003025a189c05082611b39019e83f821b0c1e1b9c04f406580ae0084031907f04360194307809f0dce19c40e34065a0fe086c03183dc8043015c085839100ae17ac96a810b00c641fc0e1802100ca019c03a80990d921b7c3728c430b8203bc16186c50e1a0af417187d10f5e0664609409981da0b140d98717000616cc1ef8d0480eb41fc0e983db0cae3cc4096406780ae018c2f5810b00ca0b0c1bd89d9139e310c4e988190121019603282c28043018c16e8063021617ac02b82c30042019659a8b3b169e2cbc10f858100050086010907f021617ac02b81c305861b14386839918861704609839501de0af417187d50fa2216c99a887b09a22fd2010c06305860084591836f06e629aa010d07f0436018c085805703b6008413993a30a42016409a80b30b6a036a031c05720fe4204032807500c6162403384e905ea176c38b809f007e0f8c1c88d9c80c741fc0ea821b01fe0404028806280eb42041ed86a7013218c431d807522921714235407581321aac35680652102015c83f806709de0bd404e85eb007e4b5403a409da0fe075484083db013e430ca79891b082e489c00d4099a0fe075404c80ff00a10266353907f055a0bd4840803f0416019484080670bba015c01f92d509de01d403bc739013d01d602b86df0dca0f8ca6e84fb1825019683f81d52102015c1ed871b00ca17ac01f92d500ea1b7c07f8051043a0ab41cb867c80eb0194840803f20fe07540d983e700a201d41778179041501d683f81d500ca17ac02b9081007e4b540d985d107b601441f381b700ea01da032c71b00ae01942f680990bc243a42ef83e703820ab204cc0ff20fe0f6c0ea806506fe0b2438d8051043a174415683670bba01d41f3807789d211aa032c2c920fe075410d83db0c1e105c20780ff025a08742e880752ca1015e83f821b07b6015c38d8065059242040ea892b08fa00fc3078a95082e03fc10e85d105ea04b403a836680cb015c38d84d300ca1b8c1e6814323a5019602b907f0436019435686ed0c1e018429090dd04620e041b3406587b6134c03293a30e3647940d9826324ee018416a94f30bbe046a032c71b09a641fc10d83db0a82151463a803d0dda06cc13182d500ca485c1ea811b26920264339961f2bee2f741af855480af015c061809e80af01dc02b84d307b641fc37185430bd6042c90693a31c0e089c93b85930c5a18dc38b8c43013a057c2dc84870096126c688945f10c6293204ec5eb20fe086c0ed803f1be501de269907f00ee027437185da813b41fc1768793013d01de84080570e2e019c03b85eb013d01de38b907f2176027c27b907f04360f6c37a85430bfe040417982f5007a35dc6c48d951a9a02ec018812b080a00dc0f3405780ae01dc047854321f9023e38b809e80ef015c38b86b320fe086c03b9355013e21b4290407780ae1c5c16f907f00ae1c6438b86b30de2086c1ed920d2746381c93b840f00ee03f401e804b0b7101de9d186f121aa040c18f91d30bf9015e378850d00ae1eac83f850d04361bc42698263242e0b4c168805100ee47949d1806124ee) (q (ReplayFast.packedGroup 6 0x3a7c44e868f019e309200bc003005e0bec028805b002e2ecc06a8e9f00762e3c610888311221a3c0678baa8077005c06a803a802f000c01782fb00a2016c07e801701e2460c4478c2100762f82078c0f1012100ee38c8003238e162405086d10291005e00182fb00a200bc02d80fd057e02440a387190156005c37186e50dc230645c38c490e46041c01d87ef0fe6460c18591b90f2a223c5c9819518420c840ce8be1007a471c13984650b75005e05586410e321b1404882e1297a460c4478c210e562f842bd8429238e41a482c86d101f6005c2dd8c5f0102048207ec091028e1b143a18e9f23d2460c447889d18421a3c07e86d7042a033c5bf40fd8d1e3a7c3a1871911d2184c395857b0da203f48e3814982ca16ea07ec0cf17b1016e0488b1f166e2d241088e9f042a2c4493f86d70582460c9be888f165a04940ed8b3f106a2ca2028c593005e000c04880510af6160c02d80fd238e427c5e4842f0b462f0207ec57b0b26000c04882f11816219c2d1871705d2059483280aa80b7000c02885830af6164c17d802f0186057402d80fd05e230b4abe8743044d016e59b8b45165101462c982fb0006024402880c302ba016c0a48b490b4e2cb20a4d57d0b2603f604891c7038a3a7c07e405b818600bc0a4805b1859052606182fb0006024438c805b02922d220aec0c30b262ecc02dcec91d3d01462c9802f012201445d08b9b0b4a168c5d98b97243e03aa028c59305f600bc001809100a2169402d8c2d169202fc38c81498d8a052432081f10e550526048811501fb2f846108883214203c65da923b15fe0e6c5c3405b8122168c2c982fb005e000c90f805b166e03ac596405b828e1c8c3628593243e1c343f887ef2306216c8dc888f0e56184c30a864101fa036c00e86c90dd6057416c85012a822dfa028c5930122302c59980512306223c610830280a3051c8f4402f80060244017871701860bec02885930b3a16645f58b3317361b1483280ab022a11245e49183111e087a028c051033a0bec01780c30aa2057c00185810122052402d80a1015600747c68f790066058c0d88273074a096473480f080b71604048805b0031014617d802f0186000c2c0809100a2016e320805b163e2e6c36281fa80a315440af80910006052400c80a101b900be0018091045201442cf87430e8216040a4801d163e08545af802f0f1908a61148203045208cc06a4229976608a45a442338122000c1a085810aa2016c2c98ec910cd08a60488003068216040a485510e46016c8c1957d111e30845f082278066039a0d1c1a30b71087e326932c80af19fc02b400b866a002a06fc0df0015035633f80d4843b099c00541ad835a002a026c04d0015001e003800a843715fc005415582aa002a03ec07d001501ae035800a80ab0154005416582ca002a05bc0b700150856285800a8033006400540238cfe008a066c0cd0015084633f835484171bbc00541eb8552002a0f3c29f0015076e10a800a834b069400541d396ba002a0e8c67f098d013e027800a839f388c00541cb8696002a0e3c4a90015070e1bb800a838319fc1f441bf837e002a0dbc359001506c629b800a80ef01dc0054105820a002a038c0710015068e1f0800a833f3e74005419b920e002a0ccc67f0ed505e633f8c2e82ef359c0054045808a002a0b4c3370015054e33f832482a33554005414f8cfe51fa0a5d6130015050e62b800a827319fc48d406f80de002a098d5e5001504b622b800a824b17e4005411ba2a2002a08ac90f0015043eaba800a821711340054103a9ce002a07ed4ab001503e69a3800a81eb4c9400540ef986e002a073cc6f0015038e137800a81b7453c00540d18bd2002a067c5ef00150306337800a817b19b400540b98cd6002a059c669001502b6302800a8147180c005409f8cfe133a04ec4c50015026625d800a812b130c005408f8d1a002a025c2d504d500867878f65031a3a9a005c04b0732002c048802100960e745c082c303a22eb200fc3ad01b21c22005cc1300961c5c04880210aa20b0c24a839f003e023c6b8839d0a86343493d847d075a0e94098800b124602e418d8108811f0b0c047872700960e7c24a809100422ff43488af8803f012c1cf8495012200842a882c30e4a073c00f8176811f0244010855101c60b0c02dc15300b501de38b865a802b0e1400a40758d561682032c6b301f1018e085921080b742cc1a9861b06ad014e38181428097313c04880210586000c0258051829216042cf92788097033c0018091170200842cf8733058616040a489f90d32220c017920316860f3c03b8397182611d40cf402f8b3e184c30c886e80430244028804b00ca309c01090691826471c2c981410b12372c5fe8399175a0e7c1258af880430084001807500c60b0c017801d0d7a012c04881a317590146017805080434a7c010802f984e1354048805300ca012c17c8399005e3a5c29880891bb203241cb84350172537434e402f805e58540198053184e055c01790d50d26014a02bc41300b64a0a017c0651826014c61384d507320e5c0cf805307ce1b841cb8c27069a22940258091020e310c17c869b262a0194186837f058607b47828eff0a6200ba029cbad0122014c613839f0a0a1ccc37a808f0e9622840328c270dbe304c114804b05820be41708bfd129a) (ReplayFast.packedGroup 6 0x4f4354803a8003004400080f303de02e4060919502be0e8c26a860680030e94008934b004e00cc008919504e6017c3228241005e024400094af041a0a6c3e7880b0d5200343a6400180224654139815f0ade042c001801703fa000200bc73d002d00be008919504e600cc02f8091005e12c202fc23703a6040c05e91e6805f00cc13980270022190c0d4815f0ace43749a581fd00be09940ef81f528224862013cef30021005e1d18215014100460758077002e09cc12f8073005e009c008809112ae4e8c05389af0d0633dc1d8407780e600bc0138011002e000c06380770762280c0cc871710ce23640554077812200bc01393a30d3901ce01780270022005c0018091006601cc06380dd04e6096403b830128660e4a03bc0c7012201dc22f814b257a55f412a86fa818f11840b14073805e031c01e802f004e004400b8003012209cc0e9810302624f5c1d180bd0d3a0c6410a957d00e60d247b28e7d04e23d6a063c3a501d5009e00b80eb04e6097c017800301224e8c01380c70e2e070c1d889ae818f012412f8091011a0ec44d780fc811b01242c980910d4e1ac438c8b1b0b72150c297849b10c5009e9d180eb0006012400b827304b2009c04686a70d621c6458d85b90a86121c297408d802e03ac1398259004e19e4182862f091a500c2dc40278e2e1cf433c4017805e000c04893a301ee18fc127816b004e005c34e808d00921b442dd408da74600bc04880330d3a000c39d804900320f340be89ae802f009c001802f01ee18fc139824127460244127816b01f6184400b826d053a004404680a7074a0a341cf816f02ea031c2cd8cf11e7a219c767829705fa13dc091810d0f89009e001802f2746024407b824f02d618fc06b80fb002e00441d2800d05e20b5c0b280270565035e001802f2746024407b824f02d618fc34e80d704d20e940018049012200343688b310512322a07bd3a3005e0bec001809109de04ec07b81090d3a09cc1d3859300920e941208645105a046437a85170356048410689af09e6121c6518b750ed200c48f5919d04da0be43f283a281ef04ec01784ef27460bec04880fb0b2603dc0088163039613cc1d2842508ce08dc03380aa827700bc09d80fb0c22164c008839f2af904ee017800327460bec04881090d3a09cc1d3859300920e9408c8121027626ba090c019024104eea2d87e52949048610a81e70745046607d80eb005e000c04886a70d6209540248b1b0a86218c08c40fb81d600bc00180fb0d4e1ac438b871902ce16e40248b1b0936150c08cd3a30a5d03ee017800301f600444e3803302c608dc00740fb81d6005e001802f0276024408c827300920e9c07d8da1002e04840a481470d0637a20a4c273005e000c04880170242051c3418f468277000c02482730122005c00682b501f6048427480530fca3434159822f054d048600c80fd842a074c1d140fb86120f4ca2c40eb8006024406e802f05f64e8c1b284e90142005c01e814719de014a06ec02f05f6000c048863f02e24e8c1d88108805f0bec1d4802f012203740c8819327463b6206ec2fb075200bc07580911ce2063c9d18e5a805f00bc0ce82fb01ba03ac01782fb01220ea475c818d27463c8a075c02f000603f407581210e2e1c641e240eb81f603ac01783af024218b431b87170e32023c1a780992af9048601781bb000503f607d80d3026a04b207dc0d3291200bc00183ad05f602aca33806701fa04847bc827301f60ebc04b4121875a034ca4480ab28ce00bc090929d034e473cabe4121875a034ca4480ab28ce00bcb1c906522861a9443340fd81fa58e4832802281fb4a740d391cf004503ee981817d03c21244232864a81d710fc07d80eb005e000c04883af2746517c08880e105e202ac07cc17701f103ee017942a81d704d41d482fb075e0eb40788091260634345e692a10276014408d80ea81e30eb468680d8805f000c1d680a1005e0ea406187e501d7000c17d80c3075e02441d180d5028e3d7c3418f73291e2f32061c21500320e8a03ccd0d0b7500be1d480030142450c92183ad05f60244017807903a2523c4b0839f07363cac06a806d04ea051c0838ed880f300bc001839f075e0bec04880d5028e3d7c3418f7280b73c447b3818d1d5101463d28683061d00ee00682b7234900bea5a811a804f1f940554017801a0ac2008c71900221c640488351074e0224317942b1bb241a438c8d731ab601fc02e93a309de21e41d2839f07360a340bb80bf00da005c0a980868023000c0b682fb012202c4345818503c5003600b80c3005e00345d080270dbe55e45cb8b9b01220e741cf8079159a00445d58671243e0b840de8234804f005c061800d173600bc5d080030122028405580db243e1bac5d5814d16be00440758b96801b005c061871700a20bec0018091028e00ec00680b900b6028400e80db243e471c37580eb073e00cc0788273074a0ea4098820b00fe3a642a780270d5103c60488f79035244fc8f381ff1e463ae413c8971020e2ba202dc0170032003601d801701861c5c00680ab0dbe13540298708807702440018147002e030c02882fb005e057c59b8c0b057e0e745bb927f0fde00ec8dc80190dbe0a2c11c8b928077028400e83231ef20e947b7401780a20bec01780030122016c00b8ba1128a30b48f487432306))) (q (ReplayFast.packedGroup 6 0x44a33927d00ae13d402e805980b23fac80480611e1d01961b183a92c2a490c8a194c700de1a6c17081d50dc22812031c6e105c1018617e806c80bf00e4036821104ea07a4185405d8ace083a02dc6730dc24d3a020c71b0dc60b241da402d812200b44d082451df6061c748402d805a3aba01fc69d0352139c07683468077057c007402d8122060c0c38f6d227e3c5a013d50f0f3206240c58dc6804702441cf803300461cec8e386e907321b7c37584d503f2003c8f3913f004a009c1d2802d1d3250a43de402d82ee15c427787bc804f008c1cc873b001e009437586e9227e0e7c0fc91e7006602e438b808f0122000c8e38e33022615ac0fe81c6804b00cca5a81ce80471c5c26a802304c6049405c802d0002111c16582cd00fa034426580270b2e08fc1eb8025079216b42d792d4804f008c26a8717017204940168001088e01f40138263010258f415c800300e20b940e1402d89aa098c1f3801503660b541b085e5086a0ab2013c14500c5008e01384d50e2e0b6c1f38447004600b401d963d0e3e51042bc90690006024408e83c70bb613bc6458071073e10fca2f92430f0e0b9401780bb11860cb4198805b061e024c7258ff504763c7a01dc0230076135406d85ad0ace036427a403b89aa0f9c38b844704c60b3408080db0e2e000cb148c5f03fa01c409681bf038e0392016c71709aa0b9c131402389aa111c01184f32881008e26a871704c6008c1f38643263900a610682248047090c109821a804304cc195803b063a161a007c00f0a4a1c6c00080210372024464a87170052008c95e80768047008438d80290916008c4ab8d048047008438b86b10d4e00a4048898710ce14a40098099198a13bc0b840218e2e18dc316871b001e00a44ab8d0519ee219cabe84f708de26ac250851b19f6017c67081290872004e0b18012801f00a4048800f0046490c01086a70e2e255c65c8d050326219c6488b1d01a61f02010c023001e00040dc802d00460ebc0078001005202441d6803f0f0e10fc032804105ee02ac35f807324da2f3443385e300b20082020c329015500fe0118787004600b41d683af033605dc8a19243001e000407f945f087e037c0428001055a046c03e80b301860e8c306850d008609241fb8450805b0ea4011c00f0052024434e8033005a00fc05586bf000601cc4338023046e025a01fc05d0e2e00b4048869d005200c4a0284f901560ecc0b3402d80660244014802d0d3a003c01f804100c200c4a0280e700ef000cabe816680c3003c0488029005a010402ec00f005202440018957067e32e40c48ce08083024434e83b1046e00fc01981510236023c1ec83db074602dc05982152abd00fe38b8237038500b60b18076801f1c6c0148091072a01042698033072e017434e83b1005a14acafa80b5007e10b4001800f02c500fe29584d30a5a1afc00a857b0602118c087803f038100b638d809100ba1a741d88395008200a403f802d085a13c4030407f8e36024402e869d07620e540208397005247040e6848b0d720d9c662811502d201de180842c805b024434e83b1006600a4001816309da00b4b0f881f198a06da02ec0290122490c8a1843f00ba523c09f806589de13c4088806188da0c0202ec39500820ea401986bf09a657d49548367026a517c98181390335010638d80910082017434e802d000501761cc8041072e00cc978802910ce1c6c0489243075a07dc21f802128be038402c819b06ce1ab4164863480b301b4341808680830dfc1d3803100520e6438d8091072e0ea434e83b1008201840b1819f0c210106014886701221bec00140298112010402c91430052027c43c402981920004217843522860ebc058802907e208b4317863b01fe0eb41d4802b02ee0bdc0da81d502f1016602c80d90081016627790fa808310bc38c8041013e024434e8a451ab601dc02c80ab0e021c1c01e806507790106058842f0c5e1c64048809f0d3a29146ad807700fe029c02e80ab239e1a0c43c8ccd008102c62178d73016102fe1ca8000816310a474c809126061a7404fc7190a4901de6b9817680c30244185830d014e0a5400440118b26519c43380bf2c7202441238327075e01dc030839500220e5c13a85a500062aac5c38b9506fa041c1d48f0680c3000487e83a310ce519c03080bf0b26450c03b800124fa08ac2c4814e80ef037ca2f407380321de401340618b26219caf780be80bf04bc527404da24e531c0aa957c802b0e5400a8061006200f4aff871b00be164c01995f7073208c4055804d13fa55f2030c03100be164c093405f8066005400180910e3600c405081172bee0ec405890dd1e261802022d0d72c2a1a4a00ac0ab2a1a01140ab80150d560e141cc839503b208740a180550dda075c8a1860c808b543430080ab008900c61c58030808f0e6c163870f04f900ee023832a80630e04000402f800200cc1c5813504b64c0c0cd40278732000200bcaab1d3e0602003c35d000d00461c08117007900368e38e3880030044b0a80110002435c01e40018022003486e805900c207f40009195002e05f4100809e802f0044006815f2696159c90c83a701da056c04181fd004e09cc321846928220992006c01101da58a486e811f2696435c9d18027012215d4a57813d074e13cc32284b106d6083401884050122) (q (ReplayFast.packedGroup 6 0x1407683a3018207ba003c009000a0d7402a803300890016002800f09d200240038071003213bc00b85b90b761b8c0088708802f001400784e90012001c0388019002e038c02740198012038c36f84ef0e12098c17387aa802f0024002800f000e01c437a80130f8602440198017105a00641d280310a2e16a4322801b05b6033401484ef0a45006e00480e300020d6c0e3856503450066004807101c613a4029803c802f024400987c3000e0024002800f00e2038c274857b006620b40298517007a0834277817f035601e40048071019e028c05681250f3629cc009846f017a039c0d283c302c6328c2d58403219a0722003c013001e02440028009026a001c0008017003213bc93d85bb03d60e8a00bc091000e002a008c71900a5001600887870009004600880170012003c038800901c61b42008c0090e2e004407a86d100e100460048023001e0084038400d803201c2002c009000a043c0068135075e517c98180f8801b003c3c08717001e00243c0807100461b442da40058012003c006800505e2008ca208b31086a10cc008863f00e207cc23e804b0001004600282f12882002409a83af260605da002c0130f8602441278005075e0ea46af88ab000e0eb471a80010022002c0788ab4802304ac16d800900161bf40668028801302ac004801107321b7c1298026801300443b680090036005e598800e801300441d480110036004c3e1802509d2007c00083c70dc61b7c17a8031074e024401589af002e035400485a9028e05ca015c0130022006c3e18025001e13a400f8001078e1b7c1d186e30d0a16ea00fc01100620e9c00d80130f860094007809107320dfc1cb835b003e16ec015849b0dfe016c02f402b905a002414a830a803f13bc00784e901221b8c5a683cd003e158c4d74025801e1c5c046402180e616da00dc01106ba00840089417074e006c2bd802500560004939927d28ce03b4009815f2c52190c0d481fd02b60d1ca29890d010616eca50848d052100ae010800124e6004c1d14027a4da0002012d33d0001006e000933d00265374010800124e600441d382db01da505c0a083690dea01b406a827524fa0b0436e817f007219540128027041202445589257275a006c09e94af0fe2068401b820710b6353c20085d6804f0ea4008402580420004939814101aa004c036927d00720044a0b95cf00ce09d41d382f506d21bd41d482c10026537400082db01da05040d5820901224eb408395211de608140168dec80434d2c008837f074e150c3d084ef0026094c076814106d202448ca962903fa15d41de85bb0d920e8c33d829103ca006e03680d5002e2222008c011003600d4000401b8022006c01e401f8936184200dc3990e36004c1a28137079a02441cb86e30dc2017a008c013075a024400380010fca0044686801f0bc64c4a008c091000e0eb4008815f00ae003a008c3ad1a1a10fc09a83af0026024400383a30f0e499c98183ad018a036400880590b7611640fe833100a1005e036810704e9004e05f801b026a0e541ce87872606005c0af800f0b7216dc26985c30c6e004c0548468802f02fc00b83330e3229f429280210dca011a010c3950015006e00b83330079005e1d48017072a0004199801b01220e54000800f02be06a432191950dca43f413f8217015e15a403d803e803b001c0484017806201241ca833b0dca00041f782c724da00841cd8263063e01d438585eb21d5003638c80128017002c00b83a3001a024407480ab0002007419c831502b20dd493f86bd2306223c012802716ae027404a809b28be00f2013c2eb24e10096055811a8037002c006803c802f02ac00a802500e10056011803a80170e74000833301560b1c00e83150122051c00a83e500e20bdc1cd819d005e04d4035801706620e2400587f304421494a2880430f1e0c7c0bd89f2802b007400080ab001e057c8e381ad002e0cc400a808b1c723a7c14c4015801e000405582c7232a08840d6815f238e53a41998015007a38b44d68386802b003c00080ab232a06b40af91c729d2135404886070752009c07f9628801b00c40558049001e48e4011801701d2007419c8315238e056435e8b5705d65782003c3a9075a00341d080072c2a003a006c397072a4c540038041002a0ea4019839900364274064963502825854001945f218a0f9c3648787033a02ac00b834901be003413c837d0566065c147400d802e0f0460180a5056600341be8dd2803704d43c383950f860e5c98a8007008200541d483ad00660e640079243224e5304022930301da077401580830036452418080ab01d20134034401b8036058a003c0410156000c02083a9075a001c1d080a0800f000c02e8041006602840038061020a023a030c00301420054807856d0ace55941f3885909ea14544d6405d80060104019839901420b241df81352606080c0cd40418082003c1d68d0d00660e642dd805d01de517a02ec05d00c203641ca839900c60e5c02f4063875a0ca40314061875201740d78041072a0e5c978920b00660e6416487c315ca08641f383bf0b7604d4a2f81610dc2088c077806d061609d401c80cb020e07b43418f0280bb0eb41cc80579a1a16da020c0410d365852020c397072a019492181f70b960d8c1d483ad00660e6438d9615296a04d4037804101b2) (ReplayFast.packedGroup 1 0x30002001c00e800180120004002800d0029001600780018002002c002800900dd003e00480070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37114 : (runProg 6 (evenMask 217) (s37114,get4 s37114 0) p37114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h79 h95 h96 h106 h112 h116 h118 h122
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s37114 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7633,(R u1 Z5 1)⟩,⟨Z970,(R Z4917 u79 79),Z970,Z970⟩,⟨(R u4 Z1827 4),(R (R Z5736 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2707 116),Z6780,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R Z5108 u48 48) u112 112),Z1161,Z1161⟩,⟨Z2003,Z6010,Z2003,Z2003⟩,⟨(R u64 Z2868 64),Z6934,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4305,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1364 u31 31),Z5299,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2200,Z6281,Z2200,Z2200⟩,⟨(R u116 Z3086 116),Z7220,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z706,(R (R Z4747 u78 78) u79 79),Z706,Z706⟩,⟨(R u96 Z1528 96),(R (R Z5490 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2358,Z6518,Z2358,Z2358⟩,⟨Z3425,Z7380,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,Z7673,(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R Z4978 u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u53 Z1885 53),Z5816,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z6819,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3890,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1212,Z5170,Z1212,Z1212⟩,⟨Z2024,Z6062,Z2024,Z2024⟩,⟨(R u57 Z2927 57),Z6976,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4481,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨Z2228,Z6334,Z2228,Z2228⟩,⟨(R u64 Z3170 64),Z7253,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z760,(R Z4780 u78 78),Z760,Z760⟩,⟨(R u95 Z1594 95),(R (R Z5559 u48 48) u112 112),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2418,Z6606,Z2418,Z2418⟩,⟨Z3473,Z7428,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,Z7749,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R (R Z5040 u48 48) u79 79) u112 112),Z1076,Z1076⟩,⟨Z1935,(R (R Z5842 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u53 Z2755 53),Z6845,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4048 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z5208,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2066,Z6182,Z2066,Z2066⟩,⟨(R u57 Z2950 57),Z7016,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4641,Z599,Z599⟩,⟨(R u96 Z1431 96),(R (R Z5398 u48 48) u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2270 106),Z6392,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 Z3265 64),Z7296,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z859,(R Z4838 u78 78),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z5656 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6678,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3542,Z7464,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3801,Z7843,(R u68 Z172 68)⟩,⟨Z1119,Z5077,Z1119,Z1119⟩,⟨Z1965,Z5962,Z1965,Z1965⟩,⟨(R u53 Z2819 53),Z6911,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4172,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1311 u10 10),(R (R Z5261 u48 48) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 Z2126 121),Z6236,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3027 121),Z7183,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4688,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u95 Z1484 95),Z5425,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2321,Z6456,Z2321,Z2321⟩,⟨Z3353,Z7338,Z3353,Z3353⟩⟩,⟨⟨(R Z915 u66 66),(R (R (R Z4883 u48 48) u78 78) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1773,(R (R Z5692 u48 48) u112 112),Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z6749,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3579,Z7527,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,Z7640,(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z4932 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5752,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2714 116),Z6785,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z243,Z3876,Z243,Z243⟩,⟨(R u95 Z1166 95),Z5114,(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2009,Z6020,Z2009,Z2009⟩,⟨Z2895,Z6940,Z2895,Z2895⟩⟩,⟨⟨Z514,(R (R Z4344 u48 48) u112 112),Z514,Z514⟩,⟨Z1370,Z5311,Z1370,Z1370⟩,⟨Z2214,Z6296,Z2214,Z2214⟩,⟨(R (R Z3101 u122 122) u128 128),Z7231,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z712,(R Z4751 u78 78),Z712,Z712⟩,⟨Z1535,Z5495,Z1535,Z1535⟩,⟨(R u106 Z2379 106),Z6540,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3451,Z7388,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,Z7682,(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5010 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R (R Z5820 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6824,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z303,(R Z3977 u78 78),Z303,Z303⟩,⟨Z1218,(R (R Z5176 u48 48) u112 112),Z1218,Z1218⟩,⟨Z2028,Z6078,Z2028,Z2028⟩,⟨(R u121 Z2936 121),Z6982,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1416 u32 32),(R (R Z5356 u48 48) u112 112),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨(R u64 Z3174 64),Z7269,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4793 u78 78),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5566 u48 48) u112 112),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R Z2423 u48 48),Z6620,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3501,Z7434,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,Z7756,(R u4 Z155 4)⟩,⟨Z1093,(R Z5049 u79 79),Z1093,Z1093⟩,⟨Z1945,(R (R Z5846 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2759 53),Z6865,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4093 u48 48) u79 79) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5220,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2078 u112 112),Z6194,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2999,Z7027,Z2999,Z2999⟩⟩,⟨⟨Z603,(R (R Z4656 u48 48) u112 112),Z603,Z603⟩,⟨(R u96 Z1439 96),(R (R Z5402 u48 48) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2278,Z6408,Z2278,Z2278⟩,⟨(R u64 (R Z3286 u32 32) 64),Z7302,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨Z879,(R Z4850 u78 78),Z879,Z879⟩,⟨Z1706,(R (R Z5673 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6715,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3547,Z7470,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1127 u118 118),Z5083,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),Z5972,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2833 117),Z6917,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,(R (R Z5278 u48 48) u112 112),Z1319,Z1319⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6250,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u121 Z3037 121),Z7190,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z655,Z4724,Z655,Z655⟩,⟨Z1500,Z5446,Z1500,Z1500⟩,⟨Z2328,Z6474,Z2328,Z2328⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩,⟨⟨Z926,(R (R (R Z4887 u48 48) u78 78) u112 112),Z926,Z926⟩,⟨Z1802,Z5707,Z1802,Z1802⟩,⟨(R u116 Z2693 116),Z6758,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3586,Z7572,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7647,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z4948 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),(R (R Z5796 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u116 Z2718 116),Z6790,(R u116 Z2718 116),(R u116 Z2718 116)⟩⟩,⟨⟨Z251,Z3880,Z251,Z251⟩,⟨Z1178,Z5133,Z1178,Z1178⟩,⟨Z2013,Z6040,Z2013,Z2013⟩,⟨(R u57 Z2916 57),Z6955,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z529,(R (R Z4396 u48 48) u112 112),Z529,Z529⟩,⟨Z1376,(R (R Z5320 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2219,Z6304,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7238,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z720,(R Z4760 u78 78),Z720,Z720⟩,⟨Z1544,Z5526,Z1544,Z1544⟩,⟨(R (R Z2398 u78 78) u112 112),Z6548,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3462,Z7400,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,Z7712,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5029 u48 48) u79 79) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z5827,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6833,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4008 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1223 96),Z5186,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2033,Z6089,Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z6989,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4548,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z5371,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2240,Z6364,Z2240,Z2240⟩,⟨(R (R Z3209 u118 118) u122 122),Z7278,(R (R Z3209 u118 118) u122 122),(R (R Z3209 u118 118) u122 122)⟩⟩,⟨⟨Z811,(R Z4805 u78 78),Z811,Z811⟩,⟨(R u96 Z1643 96),(R (R Z5570 u48 48) u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2444,Z6640,Z2444,Z2444⟩,⟨Z3527,Z7441,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,Z7797,(R u68 Z160 68)⟩,⟨Z1103,(R Z5056 u79 79),Z1103,Z1103⟩,⟨Z1949,(R (R Z5850 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u53 Z2763 53),Z6901,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4116 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),Z5231,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6210,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3003 57),Z7174,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z613,(R (R Z4661 u48 48) u112 112),Z613,Z613⟩,⟨(R Z1470 u31 31),Z5410,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2295,Z6422,Z2295,Z2295⟩,⟨Z3323,Z7315,Z3323,Z3323⟩⟩,⟨⟨Z895,(R (R (R Z4869 u48 48) u78 78) u112 112),Z895,Z895⟩,⟨(R Z1736 u42 42),Z5681,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,Z6720,Z2585,Z2585⟩,⟨Z3563,Z7476,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3835,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1135,Z5088,Z1135,Z1135⟩,⟨Z1982,Z5982,Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z6922,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4248,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u74 Z1326 74),Z5286,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6262,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z3041 121),Z7195,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z662,(R (R Z4734 u78 78) u79 79),Z662,Z662⟩,⟨Z1508,Z5473,Z1508,Z1508⟩,⟨Z2342,Z6482,Z2342,Z2342⟩,⟨Z3380,Z7354,Z3380,Z3380⟩⟩,⟨⟨Z941,(R Z4897 u78 78),Z941,Z941⟩,⟨Z1813,(R (R Z5725 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u116 Z2698 116),Z6764,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3594,Z7583,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7661,(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4972 u48 48) u79 79) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5801 u48 48) u112 112),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2724 53),Z6808,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R Z1207 u32 32),(R (R Z5158 u48 48) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2020,Z6050,Z2020,Z2020⟩,⟨(R u57 Z2921 57),Z6964,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z543,Z4416,Z543,Z543⟩,⟨(R u95 Z1384 95),Z5329,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2223,Z6318,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7245,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z730 u31 31),(R Z4767 u78 78),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z5536,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2414,Z6554,Z2414,Z2414⟩,⟨Z3469,Z7419,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,Z7724,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5036 u48 48) u79 79) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R (R Z5838 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z6841,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4024 u48 48) u78 78) u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1231,Z5193,Z1231,Z1231⟩,⟨(R Z2056 u48 48),Z6172,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2944 121),Z6998,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4620,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R u96 Z1426 96),Z5391,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6382,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u95 Z3255 95),Z7284,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5583,Z1659,Z1659⟩,⟨(R (R Z2451 u79 79) u112 112),Z6658,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3534,Z7450,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3787,Z7824,(R u68 Z168 68)⟩,⟨Z1110,Z5072,Z1110,Z1110⟩,⟨Z1957,Z5861,Z1957,Z1957⟩,⟨(R u53 Z2809 53),Z6906,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4136,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1282,(R (R Z5251 u48 48) u112 112),Z1282,Z1282⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6221,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3013 57),Z7178,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z645,(R (R Z4667 u48 48) u112 112),Z645,Z645⟩,⟨(R u95 Z1474 95),Z5419,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨Z2316,Z6438,Z2316,Z2316⟩,⟨Z3339,Z7328,Z3339,Z3339⟩⟩,⟨⟨Z908,(R Z4879 u78 78),Z908,Z908⟩,⟨(R u106 Z1749 106),(R (R Z5688 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2635 u52 52),Z6726,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3574,Z7502,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1155 u31 31),Z5103,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1995,Z5992,Z1995,Z1995⟩,⟨(R u117 Z2847 117),Z6927,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4281,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5294 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2193,Z6274,Z2193,Z2193⟩,⟨(R u64 Z3065 64),Z7199,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z672,(R (R Z4740 u78 78) u79 79),Z672,Z672⟩,⟨Z1518,Z5482,Z1518,Z1518⟩,⟨Z2347,Z6502,Z2347,Z2347⟩,⟨Z3386,Z7359,Z3386,Z3386⟩⟩,⟨⟨Z966,(R Z4905 u79 79),Z966,Z966⟩,⟨Z1817,(R (R Z5732 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u116 Z2703 116),Z6773,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3620,Z7594,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7636,(R u1 Z6 1)⟩,⟨(R u4 Z973 4),(R Z4919 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R (R Z5737 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2709 116),Z6781,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u95 Z1163 95),Z5109,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2005,Z6014,Z2005,Z2005⟩,⟨(R u64 Z2879 64),Z6935,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z4308,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R Z1366 u31 31),Z5307,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨(R u116 Z3087 116),Z7221,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z707,(R (R Z4748 u78 78) u79 79),Z707,Z707⟩,⟨(R u96 Z1530 96),(R (R Z5491 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2368,Z6522,Z2368,Z2368⟩,⟨Z3427,Z7383,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,Z7674,(R u65 Z30 65)⟩,⟨Z1023,(R (R (R Z4995 u48 48) u79 79) u112 112),Z1023,Z1023⟩,⟨Z1893,(R (R Z5817 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u53 Z2731 53),Z6821,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3891,Z281,Z281⟩,⟨(R u96 Z1213 96),(R (R Z5172 u48 48) u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2025,Z6064,Z2025,Z2025⟩,⟨(R u57 Z2928 57),Z6977,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4485 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,Z5336,Z1398,Z1398⟩,⟨Z2232,Z6336,Z2232,Z2232⟩,⟨(R u64 Z3171 64),Z7254,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4783 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5562,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2419,Z6610,Z2419,Z2419⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3754,Z7750,(R u4 Z152 4)⟩,⟨Z1087,(R (R (R Z5041 u48 48) u79 79) u112 112),Z1087,Z1087⟩,⟨Z1937,(R (R Z5843 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z6859,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4057 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z5210,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2068,Z6184,Z2068,Z2068⟩,⟨(R u57 Z2951 57),Z7019,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z600,Z4644,Z600,Z600⟩,⟨(R u96 Z1432 96),(R (R Z5399 u48 48) u112 112),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2271 106),Z6402,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 Z3266 64),Z7297,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z864,(R (R (R Z4842 u48 48) u78 78) u112 112),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5658,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6690,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,Z7465,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3803,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1124 u118 118),Z5079,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,Z5966,Z1968,Z1968⟩,⟨(R u53 Z2820 53),Z6912,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4184,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1313 u10 10),Z5263,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u121 Z2128 121),Z6238,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3028 121),Z7184,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4696,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u95 Z1485 95),Z5429,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2322,Z6462,Z2322,Z2322⟩,⟨Z3355,Z7339,Z3355,Z3355⟩⟩,⟨⟨(R Z916 u66 66),(R (R (R Z4884 u48 48) u78 78) u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1782,Z5696,Z1782,Z1782⟩,⟨(R u116 Z2648 116),Z6751,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3581,Z7528,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7644,(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4933 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R (R Z5789 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2715 116),Z6787,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨Z248,Z3877,Z248,Z248⟩,⟨(R u95 Z1169 95),Z5127,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2010,Z6034,Z2010,Z2010⟩,⟨(R u116 Z2904 116),Z6941,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z515,Z4364,Z515,Z515⟩,⟨(R u95 Z1373 95),Z5312,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2215,Z6298,Z2215,Z2215⟩,⟨Z3105,Z7232,Z3105,Z3105⟩⟩,⟨⟨Z714,(R Z4753 u78 78),Z714,Z714⟩,⟨(R u96 Z1537 96),Z5504,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u106 Z2380 106),Z6542,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3454,Z7389,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3722,Z7690,(R (R u65 Z34 65) u66 66)⟩,⟨Z1044,(R (R (R Z5022 u48 48) u79 79) u112 112),Z1044,Z1044⟩,⟨(R u117 Z1907 117),(R (R Z5821 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6825,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z304,(R Z3984 u78 78),Z304,Z304⟩,⟨(R u96 Z1219 96),(R (R Z5177 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2029,Z6082,Z2029,Z2029⟩,⟨(R u121 Z2937 121),Z6985,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4524,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1417 u32 32),Z5364,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨Z3183,Z7272,Z3183,Z3183⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4795 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z5567 u48 48) u112 112),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2438,Z6630,Z2438,Z2438⟩,⟨Z3503,Z7438,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,Z7759,(R u4 Z156 4)⟩,⟨Z1098,(R Z5052 u79 79),Z1098,Z1098⟩,⟨Z1946,(R (R Z5847 u48 48) u112 112),Z1946,Z1946⟩,⟨(R u53 Z2760 53),Z6870,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4096 u48 48) u79 79) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5226,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u112 112),Z6196,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3000 57),Z7028,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z606,(R (R Z4657 u48 48) u112 112),Z606,Z606⟩,⟨Z1444,Z5406,Z1444,Z1444⟩,⟨(R u106 Z2282 106),Z6410,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7303,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z882,(R (R (R Z4852 u48 48) u78 78) u112 112),Z882,Z882⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨Z2560,Z6716,Z2560,Z2560⟩,⟨Z3548,Z7471,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1128 u118 118),Z5084,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z5974,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2834 117),Z6919,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4225 u48 48) u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1320 74),Z5281,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6253,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z3038 121),Z7191,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z656,Z4728,Z656,Z656⟩,⟨Z1505,(R (R Z5447 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2330,Z6476,Z2330,Z2330⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩,⟨⟨Z928,(R (R (R Z4888 u48 48) u78 78) u112 112),Z928,Z928⟩,⟨Z1803,(R (R Z5718 u48 48) u112 112),Z1803,Z1803⟩,⟨(R u116 Z2694 116),Z6759,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3589,Z7575,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7648,(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z4950 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5798 u48 48) u112 112),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2721 53),Z6798,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z257,Z3881,Z257,Z257⟩,⟨Z1182,Z5134,Z1182,Z1182⟩,⟨Z2014,Z6042,Z2014,Z2014⟩,⟨(R u57 Z2917 57),Z6959,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,Z4400,Z535,Z535⟩,⟨Z1377,Z5325,Z1377,Z1377⟩,⟨Z2220,Z6306,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7242,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z723,(R (R (R Z4761 u48 48) u78 78) u112 112),Z723,Z723⟩,⟨(R Z1551 u78 78),Z5528,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2401,Z6550,Z2401,Z2401⟩,⟨Z3464,Z7407,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,Z7713,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5032 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),Z5830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6834,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4017 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1224,Z5188,Z1224,Z1224⟩,⟨(R Z2052 u48 48),Z6090,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2941 121),Z6995,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4596 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1421 96),(R (R Z5383 u48 48) u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2241,Z6370,Z2241,Z2241⟩,⟨Z3211,Z7279,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4806 u48 48) u78 78) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),(R (R Z5571 u48 48) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2448 u112 112),Z6642,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3530,Z7447,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,Z7800,(R u68 Z161 68)⟩,⟨Z1105,Z5057,Z1105,Z1105⟩,⟨Z1950,(R (R Z5851 u48 48) u112 112),Z1950,Z1950⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),(R Z4120 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),Z5234,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6214,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3010 57),Z7175,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z615,(R (R Z4663 u48 48) u112 112),Z615,Z615⟩,⟨(R Z1471 u31 31),Z5411,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2299,Z6426,Z2299,Z2299⟩,⟨Z3327,Z7316,Z3327,Z3327⟩⟩,⟨⟨Z897,(R Z4872 u78 78),Z897,Z897⟩,⟨(R u106 Z1743 106),Z5682,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u116 Z2602 116),Z6721,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3566,Z7479,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1139,Z5090,Z1139,Z1139⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6924,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4252,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1328 74),Z5290,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6266,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3050,Z7196,Z3050,Z3050⟩⟩,⟨⟨Z666,(R (R Z4735 u78 78) u79 79),Z666,Z666⟩,⟨Z1509,(R (R Z5474 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2344,Z6484,Z2344,Z2344⟩,⟨Z3382,Z7356,Z3382,Z3382⟩⟩,⟨⟨Z942,(R Z4899 u78 78),Z942,Z942⟩,⟨Z1814,Z5726,Z1814,Z1814⟩,⟨(R u116 Z2699 116),Z6767,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3595,Z7590,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,Z7663,(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z4975 u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6811,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3885,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R Z1208 u32 32),Z5163,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2021,Z6052,Z2021,Z2021⟩,⟨(R u57 Z2922 57),Z6971,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4417,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u95 Z1385 95),Z5331,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7250,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z731 u31 31),(R Z4773 u78 78),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R (R Z5552 u48 48) u112 112),(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2415,Z6556,Z2415,Z2415⟩,⟨Z3470,Z7420,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,Z7727,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5037 u48 48) u79 79) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1929,(R (R Z5839 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u117 Z2751 117),Z6842,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z334,(R Z4028 u78 78),Z334,Z334⟩,⟨Z1235,Z5194,Z1235,Z1235⟩,⟨Z2059,Z6174,Z2059,Z2059⟩,⟨(R (R u121 Z2945 121) u122 122),Z7009,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4621 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1427 96),Z5393,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2265 u42 42) u48 48),Z6384,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u95 Z3256 95),Z7287,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4819 u48 48) u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5585,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6662,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3538,Z7461,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3789,Z7827,(R u68 Z169 68)⟩,⟨Z1113,Z5073,Z1113,Z1113⟩,⟨Z1959,Z5866,Z1959,Z1959⟩,⟨(R u53 Z2810 53),Z6907,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4157,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z5252,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6222,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),Z7180,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4668 u48 48) u112 112),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u95 Z1475 95),Z5422,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨Z2318,Z6440,Z2318,Z2318⟩,⟨Z3341,Z7329,Z3341,Z3341⟩⟩,⟨⟨(R Z911 u66 66),(R Z4880 u78 78),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u106 Z1755 106),(R (R Z5689 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2639,Z6727,Z2639,Z2639⟩,⟨Z3575,Z7508,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u95 Z1157 95),Z5104,(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z1998,Z5998,Z1998,Z1998⟩,⟨(R u117 Z2848 117),Z6928,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4285 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1344,(R (R Z5295 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨Z3068,Z7211,Z3068,Z3068⟩⟩,⟨⟨(R Z675 u10 10),(R (R (R (R Z4744 u48 48) u78 78) u79 79) u112 112),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1519,Z5486,Z1519,Z1519⟩,⟨Z2348,Z6506,Z2348,Z2348⟩,⟨Z3388,Z7372,Z3388,Z3388⟩⟩,⟨⟨Z967,(R Z4907 u79 79),Z967,Z967⟩,⟨Z1818,(R (R Z5733 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u116 Z2704 116),Z6774,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3632,Z7620,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7637,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z4920 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z5748,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2710 116),Z6782,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨(R u95 Z1164 95),Z5111,(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2007,Z6016,Z2007,Z2007⟩,⟨(R u116 Z2891 116),Z6936,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z493,Z4311,Z493,Z493⟩,⟨(R Z1367 u31 31),Z5308,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2210,Z6284,Z2210,Z2210⟩,⟨Z3088,Z7224,Z3088,Z3088⟩⟩,⟨⟨Z709,(R (R Z4749 u78 78) u79 79),Z709,Z709⟩,⟨Z1531,(R (R Z5492 u48 48) u112 112),Z1531,Z1531⟩,⟨(R (R Z2370 u42 42) u48 48),Z6524,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3428,Z7384,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7675,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5005 u48 48) u79 79) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R (R Z5818 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z6822,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z301,Z3892,Z301,Z301⟩,⟨(R u96 Z1216 96),(R (R Z5174 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2026,Z6070,Z2026,Z2026⟩,⟨(R u57 Z2929 57),Z6978,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4488 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1403,Z5338,Z1403,Z1403⟩,⟨Z2233,Z6338,Z2233,Z2233⟩,⟨(R u64 Z3172 64),Z7266,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z780 u48 48),(R Z4791 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5563,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2420,Z6614,Z2420,Z2420⟩,⟨Z3491,Z7430,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,Z7751,(R u4 Z153 4)⟩,⟨Z1088,(R Z5046 u79 79),Z1088,Z1088⟩,⟨Z1939,(R (R Z5844 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2757 53),Z6863,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4080 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),Z5214,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2072,Z6186,Z2072,Z2072⟩,⟨(R u57 Z2953 57),Z7023,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z601,(R (R Z4649 u48 48) u112 112),Z601,Z601⟩,⟨(R u96 Z1433 96),(R (R Z5400 u48 48) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2272 106),Z6404,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u64 Z3269 64),Z7299,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z873,(R Z4843 u78 78),Z873,Z873⟩,⟨(R u65 Z1698 65),Z5659,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6692,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3545,Z7468,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3806,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R Z1125 u118 118),Z5080,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),Z5968,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2821 53),Z6913,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z384,Z4193,Z384,Z384⟩,⟨Z1316,Z5264,Z1316,Z1316⟩,⟨(R u106 Z2163 106),Z6242,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z3029 121),Z7185,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4704,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u95 Z1487 95),Z5430,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2323,Z6466,Z2323,Z2323⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩,⟨⟨Z917,(R (R (R Z4885 u48 48) u78 78) u112 112),Z917,Z917⟩,⟨Z1787,Z5700,Z1787,Z1787⟩,⟨(R u116 Z2649 116),Z6754,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3583,Z7568,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7645,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4938 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5790,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2716 116),Z6788,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨(R u95 Z1172 95),Z5129,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2011,Z6036,Z2011,Z2011⟩,⟨(R (R Z2909 u118 118) u128 128),Z6942,(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨Z517,Z4368,Z517,Z517⟩,⟨(R u95 Z1374 95),Z5313,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2216,Z6300,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7234,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z716,(R Z4754 u78 78),Z716,Z716⟩,⟨(R u96 Z1539 96),Z5523,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2382,Z6544,Z2382,Z2382⟩,⟨Z3455,Z7392,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,Z7691,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5025 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),(R (R Z5822 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6829,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z306,(R Z4001 u78 78),Z306,Z306⟩,⟨Z1221,Z5182,Z1221,Z1221⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R u121 Z2938 121),Z6987,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4528 u48 48) u112 112),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1418,(R (R Z5366 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z7274,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4798 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5568 u48 48) u112 112),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2439,Z6634,Z2439,Z2439⟩,⟨Z3505,Z7439,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,Z7760,(R u4 Z157 4)⟩,⟨Z1100,(R Z5053 u79 79),Z1100,Z1100⟩,⟨Z1947,(R (R Z5848 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u53 Z2761 53),Z6874,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4112 u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z5228 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2081 u112 112),Z6202,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3001 57),Z7031,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z609,(R (R Z4659 u48 48) u112 112),Z609,Z609⟩,⟨Z1447,Z5407,Z1447,Z1447⟩,⟨(R u106 Z2284 106),Z6412,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z7304,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨Z885,(R Z4854 u78 78),Z885,Z885⟩,⟨Z1724,Z5676,Z1724,Z1724⟩,⟨(R Z2581 u52 52),Z6718,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3550,Z7474,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3830,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1129,Z5086,Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z5978,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2835 117),Z6920,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4228 u48 48) u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1322 74),Z5283,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u106 Z2173 106),Z6254,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3039 121),Z7192,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z660,Z4732,Z660,Z660⟩,⟨Z1506,Z5452,Z1506,Z1506⟩,⟨Z2334,Z6478,Z2334,Z2334⟩,⟨Z3375,Z7349,Z3375,Z3375⟩⟩,⟨⟨Z935,(R Z4889 u78 78),Z935,Z935⟩,⟨Z1805,Z5722,Z1805,Z1805⟩,⟨(R u116 Z2695 116),Z6760,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3591,Z7581,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,Z7649,(R u1 Z18 1)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z4951 u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u68 Z1862 68),(R (R Z5799 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6800,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z258,Z3882,Z258,Z258⟩,⟨Z1186,(R (R Z5141 u48 48) u112 112),Z1186,Z1186⟩,⟨Z2016,Z6044,Z2016,Z2016⟩,⟨(R u57 Z2918 57),Z6960,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4412,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u95 Z1378 95),Z5326,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2221,Z6310,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7243,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z728 u31 31),(R Z4762 u78 78),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5534,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2412,Z6552,Z2412,Z2412⟩,⟨Z3465,Z7412,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,Z7718,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5033 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z5833,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6835,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z330,(R (R (R Z4021 u48 48) u78 78) u112 112),Z330,Z330⟩,⟨(R u96 Z1226 96),Z5191,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2053,Z6092,Z2053,Z2053⟩,⟨(R u121 Z2942 121),Z6996,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4608,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1424,Z5386,Z1424,Z1424⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨(R u64 Z3219 64),Z7280,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4807 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1646 96),Z5576,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6644,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3531,Z7448,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,Z7805,(R u68 Z162 68)⟩,⟨Z1107,Z5059,Z1107,Z1107⟩,⟨Z1952,(R (R Z5852 u48 48) u112 112),Z1952,Z1952⟩,⟨(R u53 Z2807 53),Z6904,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4125,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5247,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6218,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3011 57),Z7176,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z625,(R (R Z4664 u48 48) u112 112),Z625,Z625⟩,⟨Z1472,Z5413,Z1472,Z1472⟩,⟨Z2304,Z6430,Z2304,Z2304⟩,⟨Z3331,Z7321,Z3331,Z3331⟩⟩,⟨⟨Z899,(R (R (R Z4876 u48 48) u78 78) u112 112),Z899,Z899⟩,⟨Z1744,Z5685,Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),Z6724,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3568,Z7480,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3840,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1151 u31 31),(R (R Z5095 u48 48) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1986,Z5989,Z1986,Z1986⟩,⟨(R u117 Z2845 117),Z6925,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4260,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1331 74),(R (R Z5292 u48 48) u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6270,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3052,Z7197,Z3052,Z3052⟩⟩,⟨⟨Z667,(R (R Z4736 u78 78) u79 79),Z667,Z667⟩,⟨Z1510,Z5476,Z1510,Z1510⟩,⟨Z2345,Z6494,Z2345,Z2345⟩,⟨Z3384,Z7357,Z3384,Z3384⟩⟩,⟨⟨Z961,(R Z4900 u78 78),Z961,Z961⟩,⟨Z1815,Z5728,Z1815,Z1815⟩,⟨(R u116 Z2700 116),Z6768,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3596,Z7592,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,Z7667,(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R Z4976 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z5812,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6813,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3886,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u96 Z1210 96),(R (R Z5165 u48 48) u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2022,Z6054,Z2022,Z2022⟩,⟨(R u57 Z2925 57),Z6972,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4419,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u95 Z1386 95),Z5332,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2225,Z6326,Z2225,Z2225⟩,⟨Z3158,Z7251,Z3158,Z3158⟩⟩,⟨⟨Z758,(R (R (R Z4777 u48 48) u78 78) u112 112),Z758,Z758⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5553,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2416,Z6560,Z2416,Z2416⟩,⟨Z3471,Z7423,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7743,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5038 u48 48) u79 79) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R (R Z5840 u48 48) u112 112),Z1931,Z1931⟩,⟨(R (R u117 Z2752 117) u118 118),Z6843,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4032 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z5201 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,Z6176,Z2060,Z2060⟩,⟨(R u57 Z2947 57),Z7010,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4624 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1429,Z5395,Z1429,Z1429⟩,⟨(R Z2266 u42 42),Z6386,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u95 Z3257 95),Z7294,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4822 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1668 1),Z5586,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z6674,Z2507,Z2507⟩,⟨Z3539,Z7462,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3791,Z7834,(R u68 Z170 68)⟩,⟨Z1114,Z5074,Z1114,Z1114⟩,⟨Z1961,Z5868,Z1961,Z1961⟩,⟨(R u53 Z2817 53),Z6909,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4161 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,Z5254,Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6224,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),Z7181,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4672 u48 48) u112 112),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u95 Z1476 95),Z5423,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2319,Z6450,Z2319,Z2319⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R Z913 u66 66),(R Z4881 u78 78),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1761 u66 66),(R (R Z5690 u48 48) u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u116 Z2644 116),Z6728,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3577,Z7518,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,Z5106,Z1158,Z1158⟩,⟨Z2001,Z6002,Z2001,Z2001⟩,⟨Z2857,Z6929,Z2857,Z2857⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4288 u48 48) u112 112),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1349,(R (R Z5296 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2196,Z6278,Z2196,Z2196⟩,⟨(R u64 Z3071 64),Z7216,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z676,(R (R Z4745 u78 78) u79 79),Z676,Z676⟩,⟨Z1520,(R (R Z5488 u48 48) u112 112),Z1520,Z1520⟩,⟨Z2356,Z6510,Z2356,Z2356⟩,⟨Z3422,Z7373,Z3422,Z3422⟩⟩,⟨⟨Z968,(R Z4909 u79 79),Z968,Z968⟩,⟨(R u4 Z1822 4),(R (R Z5734 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2705 116),Z6775,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3633,Z7624,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z7639,(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4930 u48 48) u79 79) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z5750,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2713 116),Z6783,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨Z1165,Z5113,Z1165,Z1165⟩,⟨Z2008,Z6018,Z2008,Z2008⟩,⟨(R u116 Z2892 116),Z6938,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z512,Z4328,Z512,Z512⟩,⟨(R u95 Z1368 95),Z5310,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2212,Z6294,Z2212,Z2212⟩,⟨(R u116 Z3098 116),Z7228,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z710,(R (R Z4750 u78 78) u79 79),Z710,Z710⟩,⟨Z1533,(R (R Z5493 u48 48) u112 112),Z1533,Z1533⟩,⟨(R (R Z2374 u42 42) u48 48),Z6538,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3443,Z7385,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7679,(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z5008 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R (R Z5819 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z302,(R (R Z3973 u78 78) u79 79),Z302,Z302⟩,⟨(R u96 Z1217 96),(R (R Z5175 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2027,Z6074,Z2027,Z2027⟩,⟨(R u121 Z2935 121),Z6979,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4508,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),Z5339,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2234,Z6340,Z2234,Z2234⟩,⟨(R u64 Z3173 64),Z7268,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R (R Z4792 u48 48) u78 78) u112 112),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5565,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2421,Z6618,Z2421,Z2421⟩,⟨Z3498,Z7431,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,Z7755,(R u4 Z154 4)⟩,⟨Z1090,(R Z5047 u79 79),Z1090,Z1090⟩,⟨Z1942,(R (R Z5845 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2758 53),Z6864,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4092 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1265 121),(R (R Z5215 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2077 u112 112),Z6190,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2955 57),Z7024,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z602,(R (R Z4652 u48 48) u112 112),Z602,Z602⟩,⟨(R u96 Z1438 96),(R (R Z5401 u48 48) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2276,Z6406,Z2276,Z2276⟩,⟨(R u64 Z3275 64),Z7301,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z877,(R Z4845 u78 78),Z877,Z877⟩,⟨(R u65 Z1700 65),Z5661,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6714,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,Z3808,Z175,Z175⟩,⟨(R Z1126 u118 118),(R (R Z5081 u48 48) u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),Z5970,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2822 53),Z6914,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,Z4196,Z387,Z387⟩,⟨(R u74 Z1317 74),Z5277,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6246,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z3036 121),Z7189,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z654,Z4708,Z654,Z654⟩,⟨Z1498,Z5443,Z1498,Z1498⟩,⟨Z2325,Z6470,Z2325,Z2325⟩,⟨Z3359,Z7343,Z3359,Z3359⟩⟩,⟨⟨Z922,(R (R (R Z4886 u48 48) u78 78) u112 112),Z922,Z922⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨Z2665,Z6757,Z2665,Z2665⟩,⟨Z3585,Z7571,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z7646,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4945 u48 48) u79 79) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5794,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2717 116),Z6789,(R u116 Z2717 116),(R u116 Z2717 116)⟩⟩,⟨⟨Z250,Z3879,Z250,Z250⟩,⟨(R u95 Z1175 95),(R (R Z5131 u48 48) u112 112),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2012,Z6038,Z2012,Z2012⟩,⟨(R u57 Z2914 57),Z6943,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z518,(R (R Z4393 u48 48) u112 112),Z518,Z518⟩,⟨Z1375,Z5319,Z1375,Z1375⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7235,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z718,(R Z4756 u78 78),Z718,Z718⟩,⟨(R u96 Z1541 96),(R (R Z5525 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2391 106),Z6546,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3456,Z7399,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,Z7693,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5027 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),Z5823,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6832,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,(R Z4004 u78 78),Z323,Z323⟩,⟨(R u96 Z1222 96),Z5185,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2031,Z6086,Z2031,Z2031⟩,⟨(R u121 Z2939 121),Z6988,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4540,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),Z5369,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,Z6362,Z2239,Z2239⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z7275,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4799 u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5569 u48 48) u112 112),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2441,Z6638,Z2441,Z2441⟩,⟨Z3521,Z7440,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,Z7763,(R u4 Z158 4)⟩,⟨Z1101,(R Z5055 u79 79),Z1101,Z1101⟩,⟨Z1948,(R (R Z5849 u48 48) u112 112),Z1948,Z1948⟩,⟨(R u53 Z2762 53),Z6878,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4113 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),Z5229,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2082 u112 112),Z6206,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3002 57),Z7173,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z611,(R (R Z4660 u48 48) u112 112),Z611,Z611⟩,⟨(R Z1469 u31 31),Z5408,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2293 u112 112),Z6418,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3321,Z7309,Z3321,Z3321⟩⟩,⟨⟨Z888,(R Z4855 u78 78),Z888,Z888⟩,⟨(R Z1734 u42 42),(R (R Z5680 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2582 u52 52),Z6719,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3551,Z7475,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,Z5087,Z1132,Z1132⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z6921,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4240,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1325,(R (R Z5285 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6256,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u121 Z3040 121),Z7194,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z661,(R (R Z4733 u78 78) u79 79),Z661,Z661⟩,⟨Z1507,(R (R Z5457 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2336,Z6480,Z2336,Z2336⟩,⟨Z3378,Z7350,Z3378,Z3378⟩⟩,⟨⟨Z938,(R Z4893 u78 78),Z938,Z938⟩,⟨Z1808,Z5723,Z1808,Z1808⟩,⟨(R u116 Z2697 116),Z6761,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3593,Z7582,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7660,(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4959 u48 48) u79 79) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5800 u48 48) u112 112),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2723 53),Z6802,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨(R Z1203 u32 32),Z5146,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2018,Z6046,Z2018,Z2018⟩,⟨(R u57 Z2920 57),Z6961,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4413,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u95 Z1379 95),Z5328,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2222,Z6312,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7244,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z729 u31 31),(R Z4764 u78 78),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z5535 u48 48) u112 112),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2413,Z6553,Z2413,Z2413⟩,⟨Z3467,Z7418,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,Z7720,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5035 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z5837,Z1919,Z1919⟩,⟨(R u117 Z2749 117),Z6840,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4023 u48 48) u78 78) u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1228 96),Z5192,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2055 u48 48),Z6170,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2943 121),Z6997,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z4616,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u96 Z1425 96),(R (R Z5390 u48 48) u112 112),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6378,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3237 u31 31),Z7283,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4811 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5582,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6654,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3533,Z7449,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,Z7812,(R u68 Z163 68)⟩,⟨Z1108,(R (R Z5066 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1954,Z5856,Z1954,Z1954⟩,⟨(R u53 Z2808 53),Z6905,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4128,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6220,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3012 57),Z7177,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z644,(R (R Z4665 u48 48) u112 112),Z644,Z644⟩,⟨(R Z1473 u31 31),Z5417,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2306,Z6434,Z2306,Z2306⟩,⟨Z3337,Z7322,Z3337,Z3337⟩⟩,⟨⟨Z901,(R Z4877 u78 78),Z901,Z901⟩,⟨(R u106 Z1746 106),(R (R Z5687 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2634 u52 52),Z6725,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3570,Z7483,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1153 u31 31),Z5100,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1988,Z5990,Z1988,Z1988⟩,⟨(R u117 Z2846 117),Z6926,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4265,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u122 122),(R (R Z5293 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u64 Z3064 64),Z7198,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z668,(R (R Z4737 u78 78) u79 79),Z668,Z668⟩,⟨Z1517,(R (R Z5481 u48 48) u112 112),Z1517,Z1517⟩,⟨Z2346,Z6496,Z2346,Z2346⟩,⟨Z3385,Z7358,Z3385,Z3385⟩⟩,⟨⟨Z964,(R Z4903 u78 78),Z964,Z964⟩,⟨Z1816,Z5730,Z1816,Z1816⟩,⟨(R u116 Z2701 116),Z6769,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3613,Z7593,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,Z7668,(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z4977 u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u53 Z1879 53),Z5814,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z6814,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3887,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1211,Z5168,Z1211,Z1211⟩,⟨Z2023,Z6058,Z2023,Z2023⟩,⟨(R u57 Z2926 57),Z6975,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,Z4420,Z546,Z546⟩,⟨Z1391,(R (R Z5333 u48 48) u112 112),Z1391,Z1391⟩,⟨Z2226,Z6330,Z2226,Z2226⟩,⟨(R u64 Z3169 64),Z7252,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z759,(R Z4778 u78 78),Z759,Z759⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5555,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2417,Z6602,Z2417,Z2417⟩,⟨Z3472,Z7424,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,Z7748,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R (R (R Z5039 u48 48) u79 79) u112 112),Z1070,Z1070⟩,⟨Z1933,(R (R Z5841 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u53 Z2754 53),Z6844,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4041 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5207,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2062,Z6178,Z2062,Z2062⟩,⟨(R u57 Z2948 57),Z7013,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4628,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1430,(R (R Z5397 u48 48) u112 112),Z1430,Z1430⟩,⟨(R (R Z2268 u42 42) u48 48),Z6390,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3258 u128 128),Z7295,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4825 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5655,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6676,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,Z7463,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3792,Z7837,(R u68 Z171 68)⟩,⟨Z1116,Z5076,Z1116,Z1116⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z6910,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4164 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,Z5256,Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6234,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3026 121),Z7182,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4685,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1479,(R (R Z5424 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2320,Z6454,Z2320,Z2320⟩,⟨Z3352,Z7333,Z3352,Z3352⟩⟩,⟨⟨(R Z914 u66 66),(R Z4882 u78 78),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1765,(R (R Z5691 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z6748,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3578,Z7525,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u95 Z1160 95),Z5107,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2002,Z6006,Z2002,Z2002⟩,⟨Z2859,Z6933,Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4292,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R Z1363 u31 31),(R (R Z5297 u48 48) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨(R Z3076 u52 52),Z7217,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4746 u78 78) u79 79),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u96 Z1527 96),(R (R Z5489 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2357,Z6514,Z2357,Z2357⟩,⟨Z3424,Z7379,Z3424,Z3424⟩⟩,⟨⟨Z969,(R (R (R Z4914 u48 48) u79 79) u112 112),Z969,Z969⟩,⟨(R u4 Z1825 4),(R (R Z5735 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2706 116),Z6776,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3635,Z7627,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37114 ok37114)
