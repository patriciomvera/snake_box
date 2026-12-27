import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s30108 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506539) (lf 6936804525309719674918) (lf 90119)) (node (lf 88859811120682653817520134) (lf 6040420398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 131948912263252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161873) (lf 5534662810227242549260) (lf 7584161873) (lf 7584161873))) (node (node (lf 1812045835) (lf 126452897726510) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 8855464075059188760628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 46734814781461) (lf 1022418279878557708) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 7305604285601620901902) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 16644087928) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1080966172667183162) (lf 1499191) (lf 1499191)) (node (lf 8523604047) (lf 1022431474689376278) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 6789149498030877360148) (lf 3416479) (lf 3416479))) (node (node (lf 1220749) (lf 819749695416352812) (lf 1220749) (lf 1220749)) (node (lf 105015911211163) (lf 16644014200) (lf 105015911211163) (lf 105015911211163)) (node (lf 132506789388489) (lf 1022420481317765168) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 8191075029336124031002) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3375485) (lf 7674737344151785357360) (lf 1335435)) (node (lf 7046766629) (lf 8322236462) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 1035945568885227606) (lf 14027399367) (lf 14027399367)) (node (lf 1085497268139327664) (lf 6493974566855176880140) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9731940491) (lf 98962086723591) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914660876304) (lf 12214501430) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748119) (lf 1022405085873045518) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131065) (lf 6789140487533087719438) (lf 8121131065) (lf 8121131065))) (node (node (lf 963853893275631750) (lf 131948912148487) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107859607) (lf 15301640268) (lf 101717107859607) (lf 101717107859607)) (node (lf 843875) (lf 1022431474957811738) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 6789095455934860443670) (lf 3178773) (lf 3178773))) (node (node (lf 6375563287) (lf 136350985551916) (lf 6375563287) (lf 6375563287)) (node (lf 103916332548268) (lf 117656066375756) (lf 103916332548268) (lf 103916332548268)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 8560181047596826542106) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 3309953) (lf 8191210156016643063868) (lf 319495)) (node (lf 3959791659) (lf 12080283700) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1117024657037197402) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 8560262104693537964044) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 12483354682) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 100063880265782) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 1130522263255973902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121530463204868280) (lf 8191183109130111352846) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805780631) (lf 1144031962157006934) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 737364) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003074085041039229092) (lf 1022431475360464928) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260709) (lf 7969714098252183502870) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 819754091852234798) (lf 1335331) (lf 1335331)) (node (lf 17047216314) (lf 139646433460300) (lf 17047216314) (lf 17047216314)) (node (lf 1859755) (lf 1022424880303865918) (lf 1859755) (lf 1859755)) (node (lf 3473751) (lf 8560081971703559094304) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253511) (lf 1035922481221517356) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 98962086936628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396576851988690042896) (lf 1144040757646032998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566549) (lf 6936651389728249266190) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 1106004) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905995) (lf 1022431474555158548) (lf 52232909905995) (lf 52232909905995)) (node (lf 140203773386943) (lf 5903633724897170210836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805797005) (lf 126452897906790) (lf 10805797005) (lf 10805797005)) (node (lf 1116994424628740248) (lf 16107044954) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66527500755045) (lf 1022439172210409508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717))) (node (node (lf 99517413499043) (lf 1080966172666970158) (lf 99517413499043) (lf 99517413499043)) (node (lf 109964384813188) (lf 136347495645262) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906676909) (lf 1130517868967493702) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 7674737335355692335136) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 7010609516003201613862) (lf 286739)) (node (lf 819747502366670982) (lf 8322138158) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 1117018059967332436) (lf 1646665) (lf 1646665)) (node (lf 132507192074449) (lf 7305550241306580729868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476770955) (lf 136348502523950) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 9150620987438333214772) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308434414017740820) (lf 1130512367516958732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114800375) (lf 8559982882616152113166) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981044251920580612) (lf 1015815) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 9150548933142830039098) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827025) (lf 1022439171270885398) (lf 1827025) (lf 1827025)) (node (lf 3178761) (lf 6936768486617095995412) (lf 3178761) (lf 3178761))) (node (node (lf 2214813719) (lf 8486322023603420708908) (lf 2214813719) (lf 2214813719)) (node (lf 9224218816401005428890) (lf 117653516173388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136905372803241) (lf 1130512369932877872) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 6789194537325686030362) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3473789) (lf 8191327243009885143088) (lf 1597603)) (node (lf 11342766245) (lf 126452159529006) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1144031961552732246) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 1116991672560844852) (lf 1171471) (lf 1171471)) (node (lf 131953275011240) (lf 126456051843126) (lf 131953275011240) (lf 131953275011240)) (node (lf 135804250415303) (lf 1130494775464869902) (lf 135804250415303) (lf 135804250415303)) (node (lf 8120901689) (lf 8560027918612425900046) (lf 8120901689) (lf 8120901689))) (node (node (lf 1253401) (lf 131950321729614) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1015884) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859747) (lf 1044959918455324698) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 7305604289999667413014) (lf 3293461) (lf 3293461))) (node (node (lf 4228046863) (lf 94563637755948) (lf 4228046863) (lf 4228046863)) (node (lf 69823216705591) (lf 139646433181772) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 1130507972691607612) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 8560289133987883630618) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 810742499986800684) (lf 8191237178713918963774) (lf 1368199)) (node (lf 11611234467) (lf 126455917625396) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 1144050653250650202) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056403) (lf 6124985643284297842702) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1080966174210916410) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 963870381855916086) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 1022399588717477908) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007707) (lf 8560136005003482988558) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 131950321729626) (lf 12416393365) (lf 12416393365)) (node (lf 94300641405253634983526424) (lf 16643981396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892455) (lf 1022439171941974048) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 6936723451720333836310) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 98962086723630) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 136347495596110) (lf 13356277955) (lf 13356277955)) (node (lf 7584194661) (lf 1130522266477199422) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 7969822190140798730272) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253509) (lf 1116987274648551468) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 1116991671688134708) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948497) (lf 124807858315334) (lf 16174948497) (lf 16174948497)) (node (lf 7852433461) (lf 7674521152677973508110) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 737287) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 131953878499386) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765696388194831515674) (lf 1022401787874983958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1148555359906676926) (lf 8191029990041315360788) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12684845205) (lf 1117024657037197319) (lf 12684845205) (lf 12684845205)) (node (lf 34638710399003) (lf 126459138850916) (lf 34638710399003) (lf 34638710399003)) (node (lf 66527500738633) (lf 1022418281623388198) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506487) (lf 8560181045397803286550) (lf 3506487) (lf 3506487))) (node (node (lf 125906229502117) (lf 688174) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357748953220) (lf 1117019159478976590) (lf 125357748953220) (lf 125357748953220)) (node (lf 7584211023) (lf 1130525565549002822) (lf 7584211023) (lf 7584211023)) (node (lf 3359079) (lf 8560226086891635212320) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 8191210143922015158310) (lf 1138821)) (node (lf 1035927981061849222) (lf 126450682986542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028807) (lf 126452159529044) (lf 7047028807) (lf 7047028807)) (node (lf 132507057856689) (lf 7231790286609372577804) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624270987) (lf 12080021509) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 102266795671606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775720983) (lf 1044959917515800588) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 6936696425724523053070) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 17046683655) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 8855464078357723643962) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14966988961) (lf 1130491477735243802) (lf 14966988961) (lf 14966988961)) (node (lf 3293449) (lf 8560117993903508357140) (lf 3293449) (lf 3293449))) (node (node (lf 2214780943) (lf 11543347244) (lf 2214780943) (lf 2214780943)) (node (lf 68723570860085) (lf 131948912164940) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150634525732254580904) (lf 1130525564072607792) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 8191183115727181119514) (lf 3211591) (lf 3211591)))) (node (node (node (lf 303109) (lf 3408255) (lf 8191201146618365050936) (lf 303109)) (node (lf 11879653541) (lf 819754094268170292) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 9372026971011221946454) (lf 15638143177) (lf 15638143177)) (node (lf 679987) (lf 8191147079233580695564) (lf 679987) (lf 679987))) (node (node (lf 81605370723237347941498886) (lf 100064618446902) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 139650191573046) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118211661586583) (lf 1022420479036063758) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 8191102044336818536462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972893719) (lf 139647037456462) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 737358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280612) (lf 1022418281220735008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473695) (lf 8559982887014198624278) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613844508694) (lf 1144008871808434220) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4228309039) (lf 125352647884876) (lf 4228309039) (lf 4228309039)) (node (lf 2056429) (lf 1022431477239513148) (lf 2056429) (lf 2056429)) (node (lf 3375445) (lf 7674584212968361459744) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598023) (lf 94563100622855) (lf 7674737355146901635140) (lf 598023)) (node (lf 12550758539) (lf 139650057355316) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 9371981942711529554020) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 7674512145478718750734) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 1089612) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 8486529194683838267446) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 1022408384810631188) (lf 14564384969) (lf 14564384969)) (node (lf 8389566525) (lf 7674728318260832927758) (lf 8389566525) (lf 8389566525))) (node (node (lf 14564139161) (lf 1035953267681312868) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974297) (lf 125358687682646) (lf 101717107974297) (lf 101717107974297)) (node (lf 108203214782563297027211302) (lf 1022413883442593828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 7674638250666331865110) (lf 3408175) (lf 3408175))) (node (node (lf 8338730055520019054755) (lf 12214255662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 1035945568885194830) (lf 14161600707) (lf 14161600707)) (node (lf 8389501029) (lf 1022425980218163268) (lf 8389501029) (lf 8389501029)) (node (lf 3391835) (lf 7674692299359418548256) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384593) (lf 102263641554990) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 963869284625989684) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1022398488668962828) (lf 6107603027) (lf 6107603027)) (node (lf 136355885383860) (lf 5903651735997144842254) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 102259816497210) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 1022408384944848918) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523817073) (lf 6936696429023057936404) (lf 8523817073) (lf 8523817073))) (node (node (lf 1548443) (lf 1144008871808188460) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665754) (lf 139653278580836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 132506789404901) (lf 1130507971215212582) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227961) (lf 8560289131788860375062) (lf 3227961) (lf 3227961))) (node (node (lf 8412526040113556504708) (lf 15435874350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834057990211) (lf 136347764326478) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449927727) (lf 1022439175163199568) (lf 7449927727) (lf 7449927727)) (node (lf 3506535) (lf 7010510435711887654948) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 7969840213335401267248) (lf 1138823)) (node (lf 3825541159) (lf 117653784674350) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 1144046255204073556) (lf 5973352521) (lf 5973352521)) (node (lf 1085498367919587504) (lf 7674521151578461880332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1155085) (lf 98964972601396) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 9150422830154240180278) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 1130485979371716622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 7969714093854136991758) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 8926216268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 639052) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564335777) (lf 1022420479841370138) (lf 14564335777) (lf 14564335777)) (node (lf 3260685) (lf 8191210134026410508308) (lf 3260685) (lf 3260685))) (node (node (lf 6375612431) (lf 11543461932) (lf 6375612431) (lf 6375612431)) (node (lf 103916399665325) (lf 8322187340) (lf 103916399665325) (lf 103916399665325)) (node (lf 893003) (lf 1130507972423172152) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 7969849208440028119066) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1351813) (lf 3539327) (lf 8191327247407931654200) (lf 1351813)) (node (lf 15637815465) (lf 837768491972378676) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 1035953265466703962) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 7010609501709550452748) (lf 2007267) (lf 2007267))) (node (node (lf 9597698182) (lf 1035927978913873974) (lf 9597698182) (lf 9597698182)) (node (lf 3557187603) (lf 100063880249398) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061571270) (lf 1130512367651176462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933528) (lf 8560081961807954444302) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3825475609) (lf 1035945571099918422) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 16643981390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705812644005) (lf 1022424878290599968) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244321) (lf 6936696430122569564182) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 8486466138791496826924) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 1117024657037197388) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056431) (lf 1022439173821022268) (lf 2056431) (lf 2056431)) (node (lf 3490133) (lf 8191102054232423186464) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598057) (lf 94566926204972) (lf 8560226106682844512324) (lf 598057)) (node (lf 33538393350181) (lf 1116991671688069172) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 9372063007504822370404) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 5682272792713718054926) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1105998) (lf 11879456909) (lf 11879456909)) (node (lf 33538661834789) (lf 1116992771468492854) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043033) (lf 1022421578950361108) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523604031) (lf 8191291195521168441358) (lf 8523604031) (lf 8523604031))) (node (node (lf 12550627475) (lf 1144039658738401380) (lf 12550627475) (lf 12550627475)) (node (lf 136901614280873) (lf 14362312790) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076870068535266394278) (lf 1130507971080994852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 8191183113528157863958) (lf 3211569) (lf 3211569))) (node (node (lf 88255274378863047984037892) (lf 1116992771199516718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 1144031961552699470) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389500973) (lf 1130522266879852612) (lf 8389500973) (lf 8389500973)) (node (lf 3539291) (lf 7305793446681575456800) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646761) (lf 9060335662) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 1116991671688183860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1130491476795719692) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 6789095451536813932558) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 16107044869) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 963872580610670650) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523604059) (lf 1022424877619511318) (lf 8523604059) (lf 8523604059)) (node (lf 211114555015280) (lf 8191075026037589147668) (lf 211114555015280) (lf 211114555015280))) (node (node (lf 12684894349) (lf 8412526040109193527340) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559987) (lf 139653412798566) (lf 105016045559987) (lf 105016045559987)) (node (lf 132506789404841) (lf 1022431475763118118) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391803) (lf 7010483408616565243930) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 17046683694) (lf 56628540153895) (lf 56628540153895)) (node (lf 118210990497987) (lf 1080981565829988436) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175194343) (lf 1130525566756962392) (lf 16175194343) (lf 16175194343)) (node (lf 3359083) (lf 7674674287159932289060) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155655) (lf 3539307) (lf 7010591501604692099110) (lf 155655)) (node (lf 88859811120685952419553286) (lf 8322121774) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 136347495645268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161841) (lf 5682236762817187397644) (lf 7584161841) (lf 7584161841))) (node (node (lf 1812062219) (lf 131950321729582) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 9150611980239078457396) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 1022420478901846028) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7674539167076483022862) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 16644104312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1116994970223018042) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114587351) (lf 1130517865746268182) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 7010510426915794632724) (lf 3514795) (lf 3514795))) (node (node (lf 1548437) (lf 819749695819005996) (lf 1548437) (lf 1548437)) (node (lf 9224227824150620029098) (lf 139654620758136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789388457) (lf 1130507971886301232) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195197) (lf 8560009910810986151962) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1597579) (lf 3391869) (lf 8191246178216592326704) (lf 1597579)) (node (lf 3825606697) (lf 139646433181742) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 1080981565830021206) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 6936696424625011425292) (lf 958563) (lf 958563))) (node (node (lf 11610988683) (lf 1026919680013271092) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 117659958689846) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 1130491476929937422) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528305946681) (lf 7305649321597894688782) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7896026202252887867526) (lf 117656804573262) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 15435874380) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876195) (lf 1130517866014703642) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 6936669408524805292054) (lf 3195157) (lf 3195157))) (node (node (lf 4228079631) (lf 11543740460) (lf 4228079631) (lf 4228079631)) (node (lf 1564735) (lf 126450683035724) (lf 1564735) (lf 1564735)) (node (lf 909355) (lf 1022439173552586808) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 8191291202118238208026) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 139647037456389) (lf 8191237177614407335996) (lf 581639)) (node (lf 3154468899) (lf 117659824472116) (lf 3154468899) (lf 3154468899)) (node (lf 59928551661581) (lf 131949717749850) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 5534689832924518449166) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 963872583899070522) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 100061598613558) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1022439170734014478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 7010609502809062080526) (lf 2056315) (lf 2056315))) (node (node (lf 12416393367) (lf 125353251864666) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 15301640276) (lf 66524279136281) (lf 66524279136281)) (node (lf 8707908163813707907236) (lf 1130517866417356832) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 8191075027137100775446) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 12080021550) (lf 2617548835) (lf 2617548835)) (node (lf 17047216310) (lf 117653516222542) (lf 17047216310) (lf 17047216310)) (node (lf 2056363) (lf 1130511271360757822) (lf 2056363) (lf 2056363)) (node (lf 3490135) (lf 6936804522011184791584) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 1035922481355735084) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1116991671688085556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226540187664) (lf 1117024657305698416) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566517) (lf 7010438366023221690382) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 14362402902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 12482986042) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844703002698) (lf 1022435872601735188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1148555360443678942) (lf 6789077440436839301140) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12684894363) (lf 1144040758115811430) (lf 12684894363) (lf 12684894363)) (node (lf 1116994424628641944) (lf 16643981402) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 57731273498697) (lf 1044959919126413348) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 8191237156723686408214) (lf 3408183) (lf 3408183))) (node (node (lf 125906229436579) (lf 1116994970222805038) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 8322236494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 1022435875957178438) (lf 1957999) (lf 1957999)) (node (lf 3424613) (lf 8191246169420499304480) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 7231979452087373643814) (lf 548883)) (node (lf 1035920284480454790) (lf 117653516222510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 125352647884884) (lf 4899528773) (lf 4899528773)) (node (lf 132507192074417) (lf 7674485122781442850828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624254603) (lf 9060712494) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 9371981916323250487348) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 6125039686479826386958) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981059645284720644) (lf 1106044) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 30239992635415) (lf 963872583160873018) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826977) (lf 1130525562327777302) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 8191147083631627206676) (lf 3211529) (lf 3211529))) (node (node (lf 2214813711) (lf 9150404810258172526636) (lf 2214813711) (lf 2214813711)) (node (lf 9224227823600260169882) (lf 6040436812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150666052579048063176) (lf 1022431476434206768) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 7674638252865355120666) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 8560289146082511536176) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 131949717749806) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 8486529212276024311894) (lf 15638012101) (lf 15638012101)) (node (lf 974899) (lf 8560009903114404757516) (lf 974899) (lf 974899))) (node (node (lf 3154255887) (lf 1144013270325116980) (lf 3154255887) (lf 3154255887)) (node (lf 1080961228892078224) (lf 131953610063926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 6936723447322287325198) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1677910037) (lf 131950455947342) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 17046683724) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1022407286104293408) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 7674539171474529533974) (lf 3162391) (lf 3162391))) (node (node (lf 6375530511) (lf 94564040409132) (lf 6375530511) (lf 6375530511)) (node (lf 4228341807) (lf 1035953265466703948) (lf 4228341807) (lf 4228341807)) (node (lf 109412288176133264657432618) (lf 1022424880169648188) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 6789140497428692369440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 11543814188) (lf 8191246185913173721150) (lf 1630343)) (node (lf 12550774955) (lf 131953475846196) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 139646433460314) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056371) (lf 6789068429939049660430) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 1116994971229945914) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 8486466144289054965814) (lf 12550856883) (lf 12550856883)) (node (lf 12691760790363645214744) (lf 1022405086275698708) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 7231979438893234110478) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 136348368306266) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 1015892) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 57731273252903) (lf 1130525562998865952) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 7010510428015306260502) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1026919677798285358) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8322187342) (lf 13624713411) (lf 13624713411)) (node (lf 8389533805) (lf 1022439173955239998) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 8191183119025716002848) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384581) (lf 94566926483500) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 98964368687156) (lf 103915728511141) (lf 103915728511141)) (node (lf 131955422724240) (lf 127558583541864) (lf 131955422724240) (lf 131955422724240)) (node (lf 16712114405) (lf 7969669057857863204878) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 1106010) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 136351925076026) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825607806998102042) (lf 1130488178931875862) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9408965512754617893054) (lf 8191048004439824875540) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269909) (lf 131950321827952) (lf 1269909) (lf 1269909)) (node (lf 33539064487979) (lf 131956697071716) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751456828358694338600) (lf 1022420480646676518) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522871) (lf 8191291199919214952470) (lf 3522871) (lf 3522871))) (node (node (lf 6641602578041397330052) (lf 14362001454) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 126452159529038) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 1044959921408114758) (lf 7584210991) (lf 7584210991)) (node (lf 3408231) (lf 8191327234213792120864) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 8191246172719034187814) (lf 1204357)) (node (lf 1384489) (lf 136347495596078) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1144040757645852756) (lf 5436416069) (lf 5436416069)) (node (lf 132507057660081) (lf 7674512144379207122956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476885643) (lf 12080685108) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 837769591349788726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 1022398488803180558) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7010483402019495477262) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 9371972912422530613306) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777873) (lf 1022407285701640218) (lf 1777873) (lf 1777873)) (node (lf 3326217) (lf 7674692292762348781588) (lf 3326217) (lf 3326217))) (node (node (lf 4228128791) (lf 11543363628) (lf 4228128791) (lf 4228128791)) (node (lf 68723570860077) (lf 8322138188) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150666052579047833768) (lf 1044959919931719728) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293511) (lf 8560117997202043240474) (lf 3293511) (lf 3293511)))) (node (node (node (lf 565253) (lf 3441023) (lf 8560136028093227171896) (lf 565253)) (node (lf 12416524453) (lf 8412535051706494795828) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 1117010363654537302) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111830139851395718072385586) (lf 8560081960708442816524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79174434898054) (lf 100064618463286) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466419) (lf 100060793241654) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1022424877082640398) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238745) (lf 7305703364793423233038) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214797333) (lf 117656804573268) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 15301640270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076771388835266596) (lf 1022420480244023328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 6125039690877872898070) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613844508686) (lf 94564040474668) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 69823216672815) (lf 1080990361923141708) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941707) (lf 1130517868296405052) (lf 1941707) (lf 1941707)) (node (lf 3391829) (lf 8191093047033168429088) (lf 3391829) (lf 3391829)))) (node (node (node (lf 204817) (lf 94567060308012) (lf 8191246189211708604484) (lf 204817)) (node (lf 837764100167843978) (lf 98961281613876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465414) (lf 1080989263216902244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056518695862450) (lf 7969660050658608447502) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715087) (lf 622599) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1026920778920919094) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 1022413882368851988) (lf 16711885015) (lf 16711885015)) (node (lf 8389500989) (lf 8191237152325639897102) (lf 8389500989) (lf 8389500989))) (node (node (lf 1269787) (lf 1080989262411497479) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 126458199326806) (lf 136901614297269) (lf 136901614297269)) (node (lf 128108608413863) (lf 1022418281489170468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440943) (lf 8191147084731138834454) (lf 3440943) (lf 3440943))) (node (node (lf 1351717) (lf 100060658843694) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1080981565829988430) (lf 14161633475) (lf 14161633475)) (node (lf 7315693645) (lf 1130512371275055172) (lf 7315693645) (lf 7315693645)) (node (lf 3440987) (lf 8191201133424225517600) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646737) (lf 1089582) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 9371909858729212428340) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1022399588180606988) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 6051225688587089690638) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 963872580610654266) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087639) (lf 1130494776001740822) (lf 6376087639) (lf 6376087639)) (node (lf 8389599345) (lf 7010483405318030360596) (lf 8389599345) (lf 8389599345))) (node (node (lf 10805747853) (lf 98967589650476) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 131956831289446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904835916005) (lf 1022424878693253158) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277113) (lf 6493974574551758274586) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113757855876) (lf 16107044910) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151012419) (lf 1144050653250650190) (lf 56630151012419) (lf 56630151012419)) (node (lf 8523735119) (lf 1130525566220091472) (lf 8523735119) (lf 8523735119)) (node (lf 3211625) (lf 6789194542823244169252) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 8191201142220318539824) (lf 1204359)) (node (lf 7046766631) (lf 1117010363385823278) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 136347764326484) (lf 7047094345) (lf 7047094345)) (node (lf 8892402629997261095088) (lf 8191029985643268849676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887652990688889487364) (lf 98964972617780) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 837769594571014198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038389123694614) (lf 693632414584619022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577650871) (lf 8191075022739054264334) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 9060433996) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 688204) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060287901856) (lf 1022421579353014298) (lf 122060287901856) (lf 122060287901856)) (node (lf 3326221) (lf 8191246162823429537812) (lf 3326221) (lf 3326221))) (node (node (lf 6375858209) (lf 125355869110316) (lf 6375858209) (lf 6375858209)) (node (lf 12685107381) (lf 139646433132620) (lf 12685107381) (lf 12685107381)) (node (lf 892971) (lf 1022424879901212728) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 8191210137324945391642) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 3211649) (lf 8560289150480558047288) (lf 1613957)) (node (lf 15637881001) (lf 7896044232040197341236) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 125352647884890) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 8191201122429109239820) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 100064618840118) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 963870381587415094) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 1022431474152505358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521933496) (lf 6936804512115580141582) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972959257) (lf 1080981567239487574) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1015886) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 1130511269347491872) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089))) (node (node (lf 158331889188880) (lf 9150620983040286703660) (lf 158331889188880) (lf 158331889188880)) (node (lf 12819316918) (lf 131949717749836) (lf 12819316918) (lf 12819316918)) (node (lf 1958091) (lf 1130525564877914172) (lf 1958091) (lf 1958091)) (node (lf 3359063) (lf 6789194540624220913696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605869320014184452) (lf 94567060422700) (lf 8191291226307494019142) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 98964368621620) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 1144039658134405220) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131093) (lf 5903633721598635327502) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 688133) (lf 14026940557) (lf 14026940557)) (node (lf 33538661834773) (lf 12482871354) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885001) (lf 1022424877485293588) (lf 16711885001) (lf 16711885001)) (node (lf 115457101795695841518534718) (lf 8560226076996030562318) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627467) (lf 1080990363332509798) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280857) (lf 139652339056726) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076870067985174806694) (lf 1022424878559035428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 7010609507207108591638) (lf 3260721) (lf 3260721))) (node (node (lf 88255274414891845003001860) (lf 100063880069166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 125351037190222) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315497005) (lf 1022439174357893188) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 7674728328156437577760) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 117656804573230) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 98964368736308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117661905731730) (lf 1022407284762116108) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121147447) (lf 6936669404126758780942) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 16107217008) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1080966172667134010) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418639) (lf 1130511268676403222) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 6493992585651732906004) (lf 3162371) (lf 3162371))) (node (node (lf 1319053) (lf 8486313016404165951532) (lf 1319053) (lf 1319053)) (node (lf 105016045559979) (lf 136355548954736) (lf 105016045559979) (lf 105016045559979)) (node (lf 136904835915977) (lf 1022435873809694758) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440955) (lf 7231844337501482516506) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 5235114030) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1117010363385823316) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114734831) (lf 1044959922616074328) (lf 17114734831) (lf 17114734831)) (node (lf 3391851) (lf 7674692301558441803812) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 7231952430489609371686) (lf 548871)) (node (lf 127005875314855) (lf 6040436782) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575462789254) (lf 8322236500) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454063665) (lf 5903597691702104670220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 131950455947310) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 9371972909123995729972) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 1130507969470382092) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798647) (lf 7969687072256372719630) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1015813) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 102262903570490) (lf 34638441930791) (lf 34638441930791)) (node (lf 17047478486) (lf 1022435872735952918) (lf 17047478486) (lf 17047478486)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 1548429) (lf 7896026213243641315372) (lf 1548429) (lf 1548429)) (node (lf 9224227824150620029082) (lf 17046683772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835899593) (lf 1022424879364341808) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309885) (lf 6125057707475405668378) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335443) (lf 3416479) (lf 8560181059691454447664) (lf 1335443)) (node (lf 7046832169) (lf 1144039658134208558) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1117010363385856086) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 7305631306099873546252) (lf 958547) (lf 958547))) (node (node (lf 11611021453) (lf 1035926879268028468) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833297) (lf 12214550582) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 1022407284896333838) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121032793) (lf 7674584203072756809742) (lf 8121032793) (lf 8121032793))) (node (node (lf 963870386017198214) (lf 9060433998) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642841255) (lf 16107044940) (lf 105015642841255) (lf 105015642841255)) (node (lf 1892579) (lf 1022439171539320858) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925))) (node (node (lf 6375563279) (lf 139649520484396) (lf 6375563279) (lf 6375563279)) (node (lf 34638576148527) (lf 136347495645260) (lf 34638576148527) (lf 34638576148527)) (node (lf 811083) (lf 1130525564609478712) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 8560226083593100328986) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 94566925844524) (lf 8191291220809935880252) (lf 1171591)) (node (lf 3959808043) (lf 12080332852) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 1144046255204073562) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023603) (lf 5682263785514463297550) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 102263641817146) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 100063880314934) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1130525561790906382) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 7969840194643703595022) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 125353386082394) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 15435874388) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003056068993060733092) (lf 1022435873407041568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326245) (lf 8560009908611962896406) (lf 3326245) (lf 3326245))) (node (node (lf 3422904355) (lf 98961147199534) (lf 3422904355) (lf 3422904355)) (node (lf 1597507) (lf 6040485966) (lf 1597507) (lf 1597507)) (node (lf 9224444023323630321834) (lf 1130517868430622782) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539287) (lf 7010591498306157215776) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1646727) (lf 1080958477495304236) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 1144013269854961716) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226405969936) (lf 1144046255204171888) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852564565) (lf 7231799294908138962958) (lf 7852564565) (lf 7852564565))) (node (node (lf 1204243) (lf 737285) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 125356808634426) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696389844703002650) (lf 1022439171136667668) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1148555360443678910) (lf 7674521155976508391444) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1319067) (lf 1144040758250029158) (lf 1319067) (lf 1319067)) (node (lf 1116994424494424216) (lf 1015898) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66528037642343) (lf 1022413883576811558) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 7674737329858134196246) (lf 3424567) (lf 3424567))) (node (node (lf 99517413531813) (lf 622638) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 139646433181774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211047) (lf 1130522267014070342) (lf 7584211047) (lf 7584211047)) (node (lf 3457381) (lf 8560181050895361425440) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7674701309857208188966) (lf 548899)) (node (lf 8486322021408760414342) (lf 6040485934) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 1080990361923141716) (lf 5436416071) (lf 5436416071)) (node (lf 132507191877809) (lf 8190993956846249820172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403045515) (lf 139647037456430) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 9150666023434607001652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106587159) (lf 1022435872064864268) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 6493974567954688507918) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925139) (lf 17046683653) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 102262903619642) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054545) (lf 1044959918186889238) (lf 14967054545) (lf 14967054545)) (node (lf 3227913) (lf 7674674278363839266836) (lf 3227913) (lf 3227913))) (node (node (lf 4228128795) (lf 9371765739143089799212) (lf 4228128795) (lf 4228128795)) (node (lf 1548349) (lf 125351037091916) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063144) (lf 1022435874480783408) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 8191147086930162090010) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106501) (lf 3359103) (lf 7010609525898806263864) (lf 106501)) (node (lf 12416524455) (lf 136347764326446) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 8855473100950141190230) (lf 14564335817) (lf 14564335817)) (node (lf 811091) (lf 8191093036038052151308) (lf 811091) (lf 811091))) (node (node (lf 5301739535) (lf 12214902838) (lf 5301739535) (lf 5301739535)) (node (lf 131953275011216) (lf 136351656640566) (lf 131953275011216) (lf 131953275011216)) (node (lf 135804250415255) (lf 1022418280012775438) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 7305658328797149446158) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214797335) (lf 136348368306254) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 688206) (lf 135801968320663) (lf 135801968320663)) (node (lf 57731139018789) (lf 1022408385615937568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 7969687076654419230742) (lf 3211543) (lf 3211543))) (node (node (lf 6375858199) (lf 1080958476085723180) (lf 6375858199) (lf 6375858199)) (node (lf 69823216705583) (lf 1080989262411497548) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958125) (lf 1022425979681292348) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 6936714450018637217824) (lf 3260753) (lf 3260753)))) (node (node (node (lf 139271) (lf 11543830572) (lf 8191291221909447508030) (lf 139271)) (node (lf 11611234443) (lf 136351522422836) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 9150621013826612281444) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859795) (lf 6936642382528994508814) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 102263642095674) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 963870384137617462) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495359512) (lf 1130491477332590612) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089211) (lf 8191210130727875624974) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 9060712538) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 17046683732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 108203214782563847118798918) (lf 1044959918857977888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440941) (lf 7969741119849947774998) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 1035926877187244078) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 139646433132622) (lf 14161584323) (lf 14161584323)) (node (lf 7584194637) (lf 1130525565012131902) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 7010609512704666730528) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646725) (lf 98964972404782) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 963869282344288308) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1022395190134030348) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 8191029986742780477454) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570207763) (lf 15301640197) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 12483264570) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826911) (lf 1022405086409916438) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 6051252713483388846100) (lf 8523849849) (lf 8523849849))) (node (node (lf 12684845197) (lf 11543101484) (lf 12684845197) (lf 12684845197)) (node (lf 33539064422427) (lf 136354743648356) (lf 33539064422427) (lf 33539064422427)) (node (lf 108807751488355205487591464) (lf 1130506871703568422) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178809) (lf 8560226081394077073430) (lf 3178809) (lf 3178809))) (node (node (lf 8412490009117514285188) (lf 737326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 1117024657037197390) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735143) (lf 1022435876628267088) (lf 8523735143) (lf 8523735143)) (node (lf 3424615) (lf 8560289137286418513952) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 6936804530807277813808) (lf 1335429)) (node (lf 2751782949) (lf 8322187310) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1117024657037197396) (lf 5973286981) (lf 5973286981)) (node (lf 132506789224625) (lf 5903633720499123699724) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13624369291) (lf 12080021511) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 837769591484006454) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 675618016075104270) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 7231844330904412749838) (lf 17114783927) (lf 17114783927))) (node (node (lf 5838675991) (lf 9060335692) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 1035930177198932026) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777825) (lf 1022413882771505178) (lf 1777825) (lf 1777825)) (node (lf 3195149) (lf 8191201126827155750932) (lf 3195149) (lf 3195149))) (node (node (lf 6375612439) (lf 11543412780) (lf 6375612439) (lf 6375612439)) (node (lf 68723570810925) (lf 126450682986572) (lf 68723570810925) (lf 68723570810925)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 7231979445490303877146) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155205) (lf 3473791) (lf 8191210153817619808312) (lf 1155205)) (node (lf 15637749925) (lf 102266661453876) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 9372062999808240975958) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 7969822179145682452492) (lf 2023669) (lf 2023669))) (node (node (lf 79174434898054) (lf 963870384875814966) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691421747) (lf 100061195894838) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 1130511268139532302) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905641107641) (lf 7674638246268285353998) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825410069) (lf 117656804606038) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 15435874382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307766132933) (lf 1130506871300915232) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522847) (lf 6493974572352735019030) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613844475918) (lf 94566322176044) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8523341879) (lf 1117019159478976588) (lf 8523341879) (lf 8523341879)) (node (lf 1941675) (lf 1022435875286089788) (lf 1941675) (lf 1941675)) (node (lf 3424597) (lf 7010510433512864399392) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335889) (lf 94567060324396) (lf 8560181070686570725444) (lf 335889)) (node (lf 1417261) (lf 98961684267060) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 9372026978707803340900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 8191020979543525720078) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 1105996) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 9371972910223507357750) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 7674737325460087685134) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107127819) (lf 1080989263955099748) (lf 6107127819) (lf 6107127819)) (node (lf 136901614297257) (lf 131955757547606) (lf 136901614297257) (lf 136901614297257)) (node (lf 131407143297191) (lf 1022420480512458788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 8560081966206000955414) (lf 3457327) (lf 3457327))) (node (node (lf 55528894341157) (lf 100061195714606) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1117010363385823310) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 1022431477776384068) (lf 7315693613) (lf 7315693613)) (node (lf 3473755) (lf 7969849211738563002400) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384601) (lf 1105966) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 1026919677798596660) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1022401787203895308) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 6125012664882062114830) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 15436128358) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1026922976333365306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364451407) (lf 1130500273559961622) (lf 69825364451407) (lf 69825364451407)) (node (lf 1729451534465302640) (lf 7674566191972782178324) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 12684894357) (lf 810742496027377708) (lf 12684894357) (lf 12684894357)) (node (lf 94905178115550791936065562) (lf 136354877866086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136905372803303) (lf 1022425978204897318) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309881) (lf 6789122479731647971354) (lf 3309881) (lf 3309881))) (node (node (lf 1368103) (lf 16643981358) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 139646433460302) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735087) (lf 1044959922079203408) (lf 8523735087) (lf 8523735087)) (node (lf 3309929) (lf 6936768495413189017636) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 8191237171017337569328) (lf 1597575)) (node (lf 3288670245) (lf 117656066375726) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1144050653250650196) (lf 7047159881) (lf 7047159881)) (node (lf 1085498367919390896) (lf 7010456379322219577356) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9887797105876965343236) (lf 963869285229969460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91882494582086001678942224) (lf 12214435894) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 1022401787338113038) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 8560009904213916385294) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 125351037075463) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 14362001484) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 1130507970409906202) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 1812127759) (lf 126455380754476) (lf 1812127759) (lf 1812127759)) (node (lf 12685107373) (lf 117653784674380) (lf 12685107373) (lf 12685107373)) (node (lf 909411) (lf 1130512370469748792) (lf 909411) (lf 909411)) (node (lf 3359055) (lf 8560172040397571784730) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 3244417) (lf 7231979464182001549372) (lf 122887)) (node (lf 1400875) (lf 12080218164) (lf 1400875) (lf 1400875)) (node (lf 13624688778) (lf 1117019159478976602) (lf 13624688778) (lf 13624688778)) (node (lf 2007219) (lf 8191246158425383026700) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 1144014369970962486) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 100061598564406) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 1130517865209397262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 7010591488410552565774) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 17046683726) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705543946405) (lf 1022425977802244128) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293473) (lf 7231844335302459260950) (lf 3293473) (lf 3293473))) (node (node (lf 1319065) (lf 9371981911925203976236) (lf 1319065) (lf 1319065)) (node (lf 139650796044470) (lf 1144046255204073548) (lf 139650796044470) (lf 139650796044470)) (node (lf 1958059) (lf 1044959920737026108) (lf 1958059) (lf 1958059)) (node (lf 3408215) (lf 7674638256163890004000) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1106053) (lf 1026915281966759980) (lf 8191327255104513048646) (lf 1106053)) (node (lf 33538393350157) (lf 1144013269854945332) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523155985) (lf 1080990362728530022) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121131061) (lf 6493929531958414721038) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 1089620) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 12482887738) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 1130511268542185492) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388927) (lf 8191327224318187470862) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102264984453258) (lf 1080990363466727526) (lf 102264984453258) (lf 102264984453258)) (node (lf 833265998702641304) (lf 15301640282) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1908841) (lf 1022431475628900388) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 8191201127926667378710) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414894044227608580) (lf 12482723886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926090784102505085681668) (lf 126450683035726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175177957) (lf 1044959921273897028) (lf 16175177957) (lf 16175177957)) (node (lf 3514795) (lf 8191237162221244547104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 9060433966) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1144013269855060020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369477) (lf 1022408384273760268) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800679) (lf 7010456380421731205134) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 16107044871) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1116994970222968890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054863) (lf 1022425977131155478) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 1548449) (lf 9371756731943835041836) (lf 1548449) (lf 1548449)) (node (lf 105016045559963) (lf 16107143280) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904835915945) (lf 1130525563401519142) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473723) (lf 7674566195271317061658) (lf 3473723) (lf 3473723))) (node (node (lf 88858040197222780681601030) (lf 5637767214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 117656066375764) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718439) (lf 1044959923018727518) (lf 17114718439) (lf 17114718439)) (node (lf 3441003) (lf 8191201135623248773156) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 8560118003799113007142) (lf 155659)) (node (lf 127005875298467) (lf 136347495546926) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 139646433181780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7583965233) (lf 6936615359831718608908) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403029131) (lf 136348368306222) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 8855473082258443518004) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308436063486623764) (lf 1022424876948422668) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986667575) (lf 8191048001141289992206) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1089660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1144016568389894202) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827033) (lf 999881587292880918) (lf 1827033) (lf 1827033)) (node (lf 3383707) (lf 6789194534027151147028) (lf 3383707) (lf 3383707))) (node (node (lf 846764701211852940) (lf 819749696221659180) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 5637783628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803273) (lf 1130511270421233712) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 8191093043734633545754) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3441021) (lf 8191291214212866113584) (lf 1597587)) (node (lf 7046897705) (lf 1080990361923141678) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 117656066408534) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 7674566187574735667212) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 1080962875541815348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318323159184) (lf 125356540198966) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610110881943) (lf 1022408384407977998) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121032761) (lf 8191093037137563779086) (lf 8121032761) (lf 8121032761))) (node (node (lf 963870385950048390) (lf 126452897726542) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841239) (lf 16643981388) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859779) (lf 1130525562596212762) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 7231817313704694988822) (lf 3277077) (lf 3277077))) (node (node (lf 6375858203) (lf 94563235102764) (lf 6375858203) (lf 6375858203)) (node (lf 4228341815) (lf 8322236492) (lf 4228341815) (lf 4228341815)) (node (lf 811051) (lf 1044959920468590648) (lf 811051) (lf 811051)) (node (lf 3178833) (lf 8191327230915257237530) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 810742499852582956) (lf 8191327249606954909756) (lf 1237127)) (node (lf 3154468875) (lf 125356405981236) (lf 3154468875) (lf 3154468875)) (node (lf 12249124497688531386380) (lf 136347764326490) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056419) (lf 5903624714399380570126) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 1080966174076698682) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1144014369366638646) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1044959917650018318) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040507) (lf 8191201123528620867598) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 126452897726554) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750364184) (lf 16107044948) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9003074083391570215076) (lf 1130522264463933472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 8191093041535610290198) (lf 3162407) (lf 3162407))) (node (node (lf 11208532131) (lf 963869282075574318) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 131948912214094) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 1022435875420307518) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 7674674284960909033504) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1187973) (lf 1080958476085460999) (lf 1187973) (lf 1187973)) (node (lf 103915728511147) (lf 1026919677798547508) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174948553) (lf 124807724097604) (lf 16174948553) (lf 16174948553)) (node (lf 7852564533) (lf 7305586271203111387150) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 1089626) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844702937114) (lf 1044959918052671508) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1148555360443547838) (lf 7969669061156398088212) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10403094669) (lf 1117024657037197317) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 17046683738) (lf 1531963) (lf 1531963)) (node (lf 66528037642341) (lf 1130500274633703462) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 8191246163922941165590) (lf 3473719) (lf 3473719))) (node (node (lf 125906229469349) (lf 639022) (lf 125906229469349) (lf 125906229469349)) (node (lf 125357547602052) (lf 1035953265466703950) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523751535) (lf 1022439174492110918) (lf 8523751535) (lf 8523751535)) (node (lf 3506533) (lf 8191291205416773091360) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 7969849215037097885734) (lf 77978150488493595035746308)) (node (lf 1035927981128999046) (lf 125351037141038) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286983) (lf 1117019159478976596) (lf 5973286983) (lf 5973286983)) (node (lf 132507057856721) (lf 5903624713299868942348) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1144013269855338548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775721031) (lf 1022439170599796748) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 6789122473134578204686) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957909) (lf 17046741118) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 1144016568389943354) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967054497) (lf 1022405086678351898) (lf 14967054497) (lf 14967054497)) (node (lf 3260681) (lf 7969822183543728963604) (lf 3260681) (lf 3260681))) (node (node (lf 6375612443) (lf 102266124582956) (lf 6375612443) (lf 6375612443)) (node (lf 33539064504365) (lf 126450682937420) (lf 33539064504365) (lf 33539064504365)) (node (lf 8855486620552901755048) (lf 1022439173015715888) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 8560081968405024210970) (lf 3162439) (lf 3162439)))) (node (node (node (lf 172037) (lf 3383707) (lf 7674692312553558081592) (lf 172037)) (node (lf 15637749927) (lf 100067638165556) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 1080981566635507798) (lf 15638077641) (lf 15638077641)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 5301985295) (lf 12214919222) (lf 5301985295) (lf 5301985295)) (node (lf 131953274978448) (lf 12214829110) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631447) (lf 1130504671069667342) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 7674593210272011567118) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410071) (lf 9060712526) (lf 3825410071) (lf 3825410071)) (node (lf 7010591510958326464662) (lf 14362001486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 107598678076773038304280644) (lf 1022413883174158368) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408159) (lf 8191048005539336503318) (lf 3408159) (lf 3408159))) (node (node (lf 6375858191) (lf 94566322110508) (lf 6375858191) (lf 6375858191)) (node (lf 8523341883) (lf 1117018059967332428) (lf 8523341883) (lf 8523341883)) (node (lf 1941731) (lf 1130512370738184252) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 7305649331493499338784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335879) (lf 94566926090284) (lf 8191327250706466537534) (lf 335879)) (node (lf 12550758563) (lf 12080611380) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 1035953266943115364) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859763) (lf 7010429358823966933006) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 622597) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 100063880364086) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601361141784) (lf 1022407285298987028) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2056379) (lf 7305793436785970806798) (lf 2056379) (lf 2056379))) (node (node (lf 14563942553) (lf 1035953267547095140) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974313) (lf 14362034262) (lf 101717107974313) (lf 101717107974313)) (node (lf 108203214782563847118798886) (lf 1022408385884373028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457325) (lf 8191102048734865047574) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 1144013269854748718) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 117653784674382) (lf 13624729795) (lf 13624729795)) (node (lf 7584194605) (lf 1044959920871243838) (lf 7584194605) (lf 7584194605)) (node (lf 3359067) (lf 7231970441589584003104) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 100064618266670) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 8486466143189543338036) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1130481581190922252) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 8559964868217642598414) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422773267) (lf 15301910628) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909938767) (lf 1130491477466808342) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523849841) (lf 6789122476433113088020) (lf 8523849841) (lf 8523849841))) (node (node (lf 1269901) (lf 94564040163372) (lf 1269901) (lf 1269901)) (node (lf 94905178124558541550665770) (lf 15301836900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108807751488355205353373736) (lf 1022421580158320678) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211577) (lf 8191327228716233981974) (lf 3211577) (lf 3211577))) (node (node (lf 8412526037914533249156) (lf 15301640238) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 131949717749838) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 1130522267685158992) (lf 7449927759) (lf 7449927759)) (node (lf 3457383) (lf 6789149506826970382372) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 8191183127821809025072) (lf 1597573)) (node (lf 3288670247) (lf 139646433132590) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 131949717749844) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367919587536) (lf 7305586270103599759372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7453250302387237781643) (lf 12080701492) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 7896044233139708969014) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 1022399588314824718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7674566188674247294990) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 117656804573260) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091763) (lf 1116994970491748410) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712289) (lf 1022418280818081818) (lf 1712289) (lf 1712289)) (node (lf 3244301) (lf 8560136008302017871892) (lf 3244301) (lf 3244301))) (node (node (lf 4228128783) (lf 117659287601196) (lf 4228128783) (lf 4228128783)) (node (lf 1423171021246464044) (lf 136347495596108) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 893027) (lf 855785090914435128) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 7674701303260138422298) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1220741) (lf 3506559) (lf 8191246182614638837816) (lf 1220741)) (node (lf 12416589993) (lf 837768491838160948) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1144031961553010774) (lf 5302231115) (lf 5302231115)) (node (lf 2056437) (lf 8560117989505461846028) (lf 2056437) (lf 2056437))) (node (node (lf 9664848006) (lf 100064618561590) (lf 9664848006) (lf 9664848006)) (node (lf 3959857203) (lf 100061598548022) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1022425976594284558) (lf 135804116066455) (lf 135804116066455)) (node (lf 136904835801273) (lf 8191147080333092323342) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893717) (lf 1026938371845161046) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651826838) (lf 16107044942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 130307766132901) (lf 1130507970812559392) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211553) (lf 6789122477532624715798) (lf 3211553) (lf 3211553))) (node (node (lf 10551960982613441822734) (lf 1144008871808499756) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8523341871) (lf 126452159529036) (lf 8523341871) (lf 8523341871)) (node (lf 1958115) (lf 1130522266342981692) (lf 1958115) (lf 1958115)) (node (lf 3473749) (lf 7674593220167616217120) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598033) (lf 963864887317676076) (lf 8191291225207982391364) (lf 598033)) (node (lf 24741897609229) (lf 1026919677798481972) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 1117018060235931748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389599349) (lf 8559955861018387841038) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940559) (lf 1089614) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286643) (lf 1035927978175676470) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 1022420479438716948) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089087) (lf 8560181040999756775438) (lf 2089087) (lf 2089087))) (node (node (lf 6107389979) (lf 1117018060974129252) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297241) (lf 136353804124246) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076870068535266394310) (lf 1130506871569350692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522863) (lf 6936804516513626652694) (lf 3522863) (lf 3522863))) (node (node (lf 88253503491431971867082756) (lf 1035927976698888238) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 117656066375758) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389501005) (lf 1022435875822960708) (lf 8389501005) (lf 8389501005)) (node (lf 3490139) (lf 8191210140623480274976) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646745) (lf 9060319278) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 1035926877187555380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 1022405085738827788) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 6493947546356924235790) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 102262903504954) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087631) (lf 1022420479572934678) (lf 6376087631) (lf 6376087631)) (node (lf 211114689233008) (lf 7969714097152671875092) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 1319061) (lf 7896017206044386557996) (lf 1319061) (lf 1319061)) (node (lf 94905178124557991190806554) (lf 15436054630) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 132506789404873) (lf 1130512369261789222) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359035) (lf 6936696432321592819738) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 1015854) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 117653784674388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 1022439175700070488) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 8191147092427720228900) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8560172052492199690288) (lf 1204363)) (node (lf 3825541157) (lf 125351037190190) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 139646433460308) (lf 13490512069) (lf 13490512069)) (node (lf 1085498367650955440) (lf 8559982881516640485388) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9887797121270329483268) (lf 98964972716084) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914795094032) (lf 12214452278) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 1130488178395004942) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147481) (lf 6125057700878335901710) (lf 8121147481) (lf 8121147481))) (node (node (lf 819738705199775878) (lf 126452897726540) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505339063) (lf 737356) (lf 135802505339063) (lf 135802505339063)) (node (lf 827491) (lf 1022424877887946778) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 6493947550754970746902) (lf 3211535) (lf 3211535))) (node (node (lf 4228079639) (lf 131952938975276) (lf 4228079639) (lf 4228079639)) (node (lf 12685058221) (lf 1035945568885194828) (lf 12685058221) (lf 12685058221)) (node (lf 1007727) (lf 1022431476971077688) (lf 1007727) (lf 1007727)) (node (lf 3408207) (lf 8191246166121964421146) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 3277185) (lf 7674701321951836094524) (lf 188423)) (node (lf 3154485291) (lf 12080234548) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 126452159529050) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 8560226075896518934540) (lf 2056439) (lf 2056439))) (node (node (lf 2214731791) (lf 12483338298) (lf 2214731791) (lf 2214731791)) (node (lf 3691405331) (lf 1116992771199713334) (lf 3691405331) (lf 3691405331)) (node (lf 9076770979996205891734) (lf 1022435872199081998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531562716496056) (lf 7674674275065304383502) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10268893333) (lf 117656804884566) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136309) (lf 14362001492) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003074085041039229124) (lf 1130512368859136032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 7674566193072293806102) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 9372026947921477763116) (lf 1319057) (lf 1319057)) (node (lf 139650796044470) (lf 136347764326476) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859787) (lf 1130531062436134972) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 8191147090228696973344) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 1026915279751708679) (lf 8560289168072744091736) (lf 1187975)) (node (lf 33538124849165) (lf 963869282075787316) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1117019159747559526) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 6789077437138304417806) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 688135) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 12482936890) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117012018962432152) (lf 1022425976996937748) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140204310257855) (lf 8560289127390813863950) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805797013) (lf 126452159528967) (lf 10805797013) (lf 10805797013)) (node (lf 1116994424628740264) (lf 15435874394) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 62129454243941) (lf 1022435873675477028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 7969849206241004863510) (lf 3424565) (lf 3424565))) (node (node (lf 99517145063587) (lf 1026922976333217838) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 131948912263246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177901) (lf 1022431477910601798) (lf 16175177901) (lf 16175177901)) (node (lf 3375461) (lf 8560172043696106668064) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1006739467) (lf 125353386082350) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8486529193584326639668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 1022413881831981068) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 7231817309306648477710) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 16107233392) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 102262903521338) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604055) (lf 1130512368188047382) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))) (node (node (lf 12684796045) (lf 100067101294636) (lf 12684796045) (lf 12684796045)) (node (lf 105015911276699) (lf 139654083887216) (lf 105015911276699) (lf 105015911276699)) (node (lf 136905372803301) (lf 1044959919260631078) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 7969714100451206758426) (lf 3506491) (lf 3506491))) (node (node (lf 88859811084653856798556166) (lf 117653516156974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 126450683035732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1974385) (lf 5460875833932270125068) (lf 1974385) (lf 1974385)) (node (lf 3457387) (lf 8191246171619522560036) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p30108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c6d485c307222dba6d4c6cf15c9170e3258637148e0be45b780370b860e4c479899b00f60a946b3c0a504f932166b3857f1909359e31f86370d72054435d4c858ec216e46b3861716de32141ab86cd0d9e0ef48a68da9212e0e445724d6796de1b345b886cf190a0d6c5238b5d15ca0e4459984f50a1236ea642c63f0c6e137435e494588d218724a1c945128601ea3b0c6370c7e1d8435d85750b0e162435e912d16de0e3436185b90d9e32144778b5d15ca2da426984dd0bda19f45a88b43228e450c27886610c3a0a944f7912f075a1b543ab86da990b1b345b84761a25a1b342dc91350476161c2ba86b70ec232140dc91470c3a359c5b8514583f635626b3c295228e1b0c36788ef15ca2da428d91430bda19f427682a513de0e8412283ad06a643640fd8aa6990b32143b091350b0e08ec89685b90d9e451c1d0861d06a61b3436788ef229a450c06e914a990b1d8489a8587047644b42dc91470c3a0a948a447618ec244d435b8575047644b436686cf0bfe0184094835b029a0d5c1d08255190a45346b3914522970ef469b514581960a843ae81bb0fb61cf26acc6cd0d9e0ef48a54c8584aa1b34367861504e209ac1de820f229a37246b880411b8a32146ac8419005a03240e1805b03b2360e39f870a9acf1b3c1ab912d0d9a45346b34761a26a161c11d912d16de1b342dc86cf228a18748a3835b06ae0e848a68761042e359e1de8d828ec308ec2c3914706b60e346b3821d0aea157419d86cd0d9e2b945b88b69212e14842f6867d0cc60adc173854f22321d826b3c5c31ace42f48a7c18504f5453636686cf15ca2dc41d48aa6a297083c6b8514791de11a48a151458d6e15d42c3823b0d9a1b3c30a914707420d4c1ad8b71052a23bc8a180dd2289451e14a82a5228e45264779142a28f1b340a6835716e2451636186cf15ca2da455389ef0a3617b433e83a903f2091427690d8a28723cc03d51418e1a20543d5513f854a01ea89ad12d0b72186430b88ef11e644d2896c6470b721b3c31b857f225a18642a0826b074144f636686cf078144ee06b807aa27311a403d5137906a44648875135846e18fc31b861508ce11a435c913382a201ea898c4f517ad44be5b785d9133544b6323863f0cda15fc35d82ed0a8144ae1b9912509d544a619c833101f2050c090506f873a41ba893c6c90576055c83c84e5224b1e043c487d8a2471b3434885fd0dc944463439110a1ff43fc37251218fa6126c3dfc81b0f7d1e963ee87a4a23f054411b80e100f544763c48780a2371d9c88cc8070fdd435636583a921a9445e36582bb074e0dba88ad03f10411e76417879ca1bb148486e511381aa02d2888c1170629443e1fa854ca21b08dc1b2510b85960f0a884c42b00f5441e39d870f8e1e016a882c739220720543b847758fb61dd2880c473093143fe3228382a1fb1ffc2d550fb8bf61b8a411c66114d11c063808822a1ef43dc3df50f9905e1f3a374c5fb0dd1130607c8126855b08e415342a9855a01c415444bb8982190c25d50f7903620ca2a8c5210aa143d634986e2a1e708bc1148540a1e31494294820a8e0f1c1c3fc85aa8ff716ac14687fb104a1d42877c5ab104220bc3fc506384560a9a3ebc7d720c6422a381c7030fad43b641287d0a07b40f43e850eb812a0f4c080802aa1d3438441950e78a4e14a401550cb90521e6640387988eaf432c41647058e0a1d5a872c54f21c71d4c870c81b0fd9437e11f829905190d861b085aaa1bb0fd42a850db8fde201c3e050d98db6432414650d78b561f5440387fea1ab0aec1b750d3848a0aec1bb50d1828a047a867c46f092d111e27184470f9e20bc3ca502b8c0e180481550cd8f9e432e41788208eab201c3aa50c98eaa201c41a50c7817202dc00f806f024143160788110a187012410450c18696016c3b9870f900a1c3a85fc2cf0ca603f419950bd807208a40e381ee85ff0c741ae42f585ea18f417f40f7809208ac10440f581ee03d432950bb858a0e0a85cc11f0d36048285bc2c306651296210846a893b12742528652a16b00dc0a4807aa16714942aa85c4a163071c0f650af846a16427f0c04b215d3f6e115822904f13f667ec840d08163f6a7eccfe108263f62857c3cf07fd42b6367824b0b8942ae024822d00f542a61118344a14f207c3ac50a58096109403d50a38c06181c7f450a184e20ac284fc5250d9a1a44329509d86c60d7433682fca137057c0b182fca13305cc0bc82fc8e7f207c39f50958452425284bc35b0afe291a84ac049038e0832849c0490456083a3c7c81d0f1d424638388210da9189636287770efe1c1c38188210fae139427386250b321b52847c3ab015e06ca846c24b04fe05bc1c4508b8d8e1a041da86daa11310bc03d5087a10e1b5441087070eee20241b785a70c65421e2cb859b0c660dbc842c80d10361dea841c79b0b561c0c400503f905e1dda81ec701106138e681e8e39088240fa838c51f0cce17548385081858a0bf283fc5230a7d41f634d8652a0f710a435c507982ae0dda83bc83120eb20943bc5073856e0dba838c1d50a6541be1258386a0db055c12284e50c620dda835c5ab10620d8641287fa86bf0d8403a835ea0d31b2423884e2a0cf1b240ab8372a0cb20bc41650638e0620da830c6950dd5163603780750561162e2c580790b19) (ReplayFast.packedGroup 6 0x1b3c3e584010046009c3248d4302ba444c691818b1979192647887610aea07dc3ff847f0b861f2c20080230b72187488988f10ec216243ff847f0b7218740fb85c30f9615d420284010046009c426864898df134c28d48978956146a426c6cf02ba2134227818f193d21364268cc5193e12cc0c48c98909b06440c58ceb0966349a324c6370c7e21bc367864902ba444c426486f912e202c35e484d9a96344465184b3033a33ba324c6490c7e18dc276844f10de1af425e880b02862132437c89709b221366428ca28f9707dc3b087ff08fe170c2dc861d0b1223c4366863f0c6e213443786bd10161f2c637844b191214146a5472b903a1caa644c63f0c6e1af4637844b089a1b3464480d50a0a3312644c63f0c6e1af403d814306ae1b343678505077e342c0c98dcc98df202c36686cf1a8631bc03d814306ae340c0c981950a0a0efc6e64c6f8d9a32223e5c8f10ec216242dc847f0c3a07dc3ff85c30c7e18dc426886f0d7a202c32485ff0d3a122c25f814300f602ec06c80d518de37bc6a1840f027613343e588150e7211fc47887610b1216e430e81f70ffe170c40581bb1a8531be295840d089a33046518c6f027613343e588150f56119422083e9196921be2c484d310de1b3426e807b1913035465e84510a0a37ca4c7c0d51167137403d486f8896113426e807b01aa141c662484d83ee1d843ff847f0b8616e430e858911e2378442684dd00f6035465c844f0a0e37a2426c47f1bc207dc3b087ff0b8616e430e85890a5623c4324863f0c6e17fc34e86bd1bca10644058d3f019a04ec426848b097e13340a187cb00f6205406c87ab1912119422083e91ba5213647887610b1216e423f861d03ee1ffc2e1863f0c6e1af440586cd0a0a146a405c14d10990c2e2f78685221e1fac18587e9904a202c31945c38aea1fa42e1464b889a22ca2e1c0470c7e192c02483350b8623da3f4c65f0ba215d467a447f83ee1ffc3b088f108d211fa270c4e1131e0e444b944e187260e5451a447f90de15d42c4847f0c7e18dc35e865f0ba2147c270863f0c6e1af4295869d00f642d4094814d02860fa46668cef01ce00bc6a38d591a7511fe31f863710de1af430a865f0aea16242ae852b0d861b3c2ff869d07d233fc03d90b502520d6c0a183571b0e11fc5af8ae7168a29245548471056e0e441d48681210d11fe32f851f0d86192431f86cf0cfa11fc5a08adf14822a8415b8391075236fc8438473167d11fe33e85ed0cbe1b0c367847f07b628f454e8b1f15b60ad41c883a908e2421a23fc65f0ba2147c36186490c7e14bc6ec8cdd19f61f7c3f1847f105e206c3f48809104e14242a686330daa12f424982db1485361e36686f7169a2cac42083db0fb6361c39e8d7d819606ea6bbc0331ab3120c26781090f921c8e40f872299ff197c2e88cf58a3e138602484e08e2b1c5485382a0899f10542674cf39b5e1c2a654c739037521be23486b70c2a162426e850d09a636dc8528047008a32a44378cf51a16326467f828508a221e2437c04510de32e46798cc490df32a4023863f0c96012419a8d5919e636944378d9099e712546794d59808e18fc3258049066a36244378d9c99e71b34491894109ea24d2654c049008a011c6548cf31aee35f424a8451124521be184828510dd1ffe31f85b90c6e1ffc30e8d590a261af26dbc4dd227135666ac86cd0d9e2bb45c283ad13ed1d9640d87649ab31d842ba858911e2441c6ac8db6a20f16e43ff89449b53199c406c81b101a18ca6acc06106ae35626abc8150f951ffe3b085750b1207dc478863f0d9e18dc3ff86bd1b52355c0308357220e35666ac8b7713ee07ec557510795da0ea45574dbf8cfa17b425f84bd09da0fac36d90e90a99355e2c485750c7e18dc35e8da90d9e355c1a98aed121627dc5bb8aaf075a45126abcd571b6f242c03d4d578a561b3c15281f315da1b3c1d089a3149e0e3c6ab4da98d9a2e126abc1d51aad2336341849721b615323ffc6cd170a1d8435b85750aba07dc28f88f109a635b45ac8da90cfe1b0c3678049119a25843ff85ed0db644dc4974da99ada2d642838da89b671ea46d7c81f0e2936661e08d989b532cec2028b7707ea37a26b8c3c1066135b66b684f1226135b661384fb17c5321606a807a912f053c426c0dd00f51ffe325863f07460ea41d6833113b51d8631f85b90c6e185c28986b889c323dc36689130cfa17b447586cf11821b0c43a83ad048a170c1a9889707220adc1b7877d0ef61e04403881b0f121ffc40688390b5618cc27086da8b871b3448986cf118221d41d683bd115e07ec6b841f791e2191c31f85b90d9e18dc3b08c8503ee15fc30c86170a7e1aec2a0823701c200ec03d90ab0096156448588c111ee170c1c98391109a07a444b45c39b7e35b42a58dae83ef23c42dc85c303ee08dc2c4861891e318fc2dc86370b0e185c476c42d0d7107de6428761225a2dbc31f86cf0c6e44bc6d486b90aea18546db8db308320a5436686c30d9e23bc5b88ae511e223b48a18b6901760a9406e851b0bda19f44cd8d3513de13b4120813b075a43640dd81f7220d44be8a482a5225d44b664285b9225944be5728393133544b68a3861ca12f037c03d45c38b861d8431b863f0d7a36a63668b7116ba134c5a884f10a0e36ea2e1c761190a18dc31f86bb0b12)) (q (ReplayFast.packedGroup 6 0x351e23b8479005534fe2e08d3e9a8704dc6bb4d3f8b7e025c8734d3b804e007c21e43d387a610f400f847a9a470f3c2004d038c72190435c4cff8d921b2c5864cb58cd6148c2a086bb046632d267dc5f50a0202bc84590c9052533d6335857f0d7133ce2ea81d504c133be36486c7189533ae02584ba998b14a42e081ef04f5322628f8521189d22961ab88a48a7f19ac83d853e9453046c64446c18bea17b451446bf8d7e18d436048b389b622ca65cc14502861af265ac6b90d7605441ae4c8989b212ea455c779004a03e41058338914b0d5403d489d96ee0fd45ac488f8d1e16241aa86ba905b3ecc77c82e11f951fbe766904d089a412a3bcc04700920ce23bbce951e7a06747bd47718a4217c434281fb0a9d1d3e31d84a10d791c76292882c8c931a243614209900e1d3a02ec9070d8a00ec0fb80370072082431c85250c9e017432488ef10e622fc47a88930ba2197c3f682fd05f622b41c6833b074a0aec0fd86850daa0c3c3b288268c9301741048907007607dc02c86630c821b144778873117e17441c886d5104220bc3bb8caf07460eb4662437b887641a202ec05d00d60824878852500ce00d401c887311ea0dec44987ed111e0e6445682a7109607ec6b28c7d04b6353a1bdc2090a4a23d4439805d00d643c4034803700720b5438e88ad06ba07ec6b48cd105c2353a104c03b03ee00dc02e8015007201ac02c837b0c921b5c3b888ef10e622fc449851f0bea09141d687ed041222b41de882d0d020aec47a81fb20163fc4296854f0fd61fbc41288070ef21d9c86a830f071a0cec17a489b8736223e01b80390cda4202324c64919721dc601b8039112619b464446498d1e1fb445590fb199a1dc42fd868f00ba005c03685750ab2155c32483fe8ee30044033805d016621b4452888f0026004402e801700da140c44f815d0806227444d8157015e0fd4740437b80ba00540358771041220b41bd806905aa01ac1ae805d002a082401b803910e622b447a83b303f632d48018f0305c23fc265ac6d707850dee02c837b121e1a2465a437b8ee201641bd8cb9921e1a241dd86c2995f0914839437b80b2243c34485fb0d86004400b8cb906f632ba65cc037006a004400b8187070232be21e85c4905b15d434585c28ee300ec0fb882d0e3a23bc48385d10cc61b1465788728e3b20b4483803b03ee019c035871d054e33ac47786630ee120b602c882d0d1e243c65ac50b21f520b601d81f711de1a3c48382d500ce01ac02c8cb5054e33ac41683a1006e00d4009801102ba061a416c663199a243c3b8c84b03aa21cc1db85d10d8a23d433e88730bea01ac02e80150416147c033801101661dc42ae85310fbe20bc4168cb90db51dc647a805d002e00e403688d7080202bc3b84ceb8aea33762fc8618999b0ee43614cc58d86243a660c227218132e628088d6996b241c2e8868f0cc61b1402c8cb50d86243c4398cb9195f22fc1c88245056e0eb46574cbd88e613c427247a3900e1e8a65cc2cb04960e741c14cb58746241c2e886630d8a1c7445f88730722091415b8caf86de42443bb449f893e194a3f6c66d0fd9328e3658245074a0dba38ec03500721c7264fc03700723226162839b05f931e61cf82a68e9b1f8c40d874c931f16f430e48f18eaa1df23ffd0850c651fb601b803905861fb23fcc5f10d0a07ec87282908fdb0d4c17d47e583aa35523e7ccf300b51dc674f8ea90a963a8a3b0c05b19e6027a38ec24b073a09fa361c5fb0dc9192687d912309460c6c35f4637807200ec7f790070a5a40122e1c5f90ab111fe34684d30d7107de29181f687c71fb440d87a086db0b2c19841f78cd615fc29f4083900e1f9202cc0590ec215d42ae81f7120e197c2e8851f0d9a1b0c36788e7121e22fc47a88d10bda10e446e83db08e214bc3ef87e3105e206c3e787f9104e13a42d5836d0da9016602c86490ec2162423f81f70ffe170c29586370c7e23c42dc861d10de1b34367808301aa01ec89e8d3707c62bbc1d384dd15620d5c35e43e38c7e1b3c31b84dd0d7a0d5c1a5c3af076a2a42041c8f10b72187431b863f10de350c36686cf0bfe1a7465180c306960f8c1e087a70f5a34dc40e88050e3a20fc37b877100fe020c63c816f1a211dc601e83b701610d2e36686cf078234dc2838d4b0db22cf202cc1f70ec21ffc23f85c30b7218742c488f1193e01644c78cbd09ba06640c8818b1be6340c69184a701f2048202cc0cd11e207dc3b087ff08fe16e430e85c30c92327c64481390a561b3436785ff0d3a0f040dd87390e761cf440a88050fb61dc43d6884108c61bdc02c841306960fa41da8dc2993f192431b863f11e21d842c485b908fe18740fb87ff0b8614ac36686cf0bfe1af464f80bb01aa32bc1f187ad100a1cec65a8cc1032e0f046e44cb5827606ea657c5b908fe187447881f70a561d842c487ff0b86192431f86370d7a327c06a86cd0d9e32f40cb83c11b89327e03d8caf0286340c64f81931b8932be03d81290bfe03341f187ad100a1cec0dd43e388c6106420684131bca37641e483e2993f0d5c36686cf07791c3640a870d00b53266231914100b532262c486b709ba01ec06a8caf0d9a1b3c0cb8d98990b016c6c181d6909b1f8c40d88268f97050c03d46498c6e18fc47887610b1216e423f861d03ee1ffc2e1886f0aea) (ReplayFast.packedGroup 6 0x12628c1c5d72189460608b83f5093530b63428687185945fe09f811e903f1f64381911d106e204c2d1908a8faf055c40f84e50b461f5a8bec1e90a8145ee34087d30e06203441b859d211526b62ec89aca2f31a140fd87712237446c1875177872a1b528bac5210d0a20328b9c2c5070937ce2fb8df2972310ec21c8b90a22f09041c99116a2e302bc2fb828e9ebf06240c68f5e8e4b1c94083516f822e44028b6c47308e22fe28b5c1170d0e44028b4c43b015e17dc22a5167828a04928b2c1b30e6a1f628b1c473048a207a8b0c22d041d457e0a68362a2bb0b1417c50ff873a43fa7b7cf6f03223b728adc141023d449e2379126a2b307a42f08546a2af11bc242515584960e0a8a9c2c50ca5454604780b8a29b092c6ce514b829a01ea8a4c5730d71451e1e683e0a28b1a442fe86e2a287054c1c551418cd2203287bd0f7093144de041852e892f0fac24b51358aba1ae2898c3db0ba6199423784850f6e1ec404187ad0a5e125c2ae83eb0aad44be0e581ea8cb3196423984c7221d44b60b780e2a25708bc86151298d7219b41ae5127898e125a2c2c423084a1ae229fc5850a7d444e36383af056e1b6c3f48830a21f0f6c80551078476163a87fc24b071143f61cd8388a1f708dc1ae50f5887611cc3f587f121da1e943e184eb08ae067424d50f3a1da41a2878c473098e41a4872c49721bf1efc3e950d98eba1c2a86ac3af0c560dca869c08d01714346385875d053d417e2b08f3d8ba63cf281dc6a90d4a40ea81cd05f2071402e8058d86a19b07a417b50c99062431e8768d86a18b433436a50bb8cda0be285cc1190e561bfa858c08d1bc9429e04680b4a1431a2437150918a5e423624290878f721f9a842c0d7016d41b621d906d20d141e63d187d4a0bf1a9c82f507388e641be21c84e2a0db1f543d18454a0c308c40f9504d8472163a825c43b09c5402e24290078f6a1f4a801c027023d3fc607c811e9fdf1c2c3ae82a09ef712ec25c8479023d3cf61ed852e9e07174436a4ea9848a0dda751c2390b253a7e3d087bf092d3a5606a80b69be708fc3fb4dbf8a0e1b8a6dbc1392181361e21c9068861714841854cfb8d8e36fa3b0c02d0ec13336365912a998b1b1c86c44478d92111a65ec6cf211932be1d5906c919b1b1484348ab8482361a059c045016521062918cc4859f0b3c455482f8a422332412c4671b6d207e1d39126903b1de4894481b876233ea29fc5230a7d1fe629087f890331a0c88748158d9a43fa409c6cb20f11d3e321874e90231b34666480f8d9632ba405c237101520263638cbc85ff050c17f48078bd6437a402c047218d1f861d290d28fbb0364850452f8a3e14ba083c02f020d1536290854c83b300c40ec41db8062076a0ebc03103ad0f7e01983de87bb00cc1ee409b805a026a04ec02d0139027e016809e823300fc08c40b1807a02c20ffc04103fd0806020820083fb01040fe410b805e042a0eec03103b9080e0208202821300bc08443f780860fda2a7c5210a9d1ece41287b28fa320943f047bb905e1f423d6c82f0f751d0640287408e33201438c475b900a1d6a3c5c8050f591e2640a878a8e4b2054392476b8f121daa39ac7890e691f0e3ee87c28f731f743dc479b8fba1e6a399c7dd0e651fde40390fc8fc7206c40c475f90361d7a3dac81b0f691e3640d87e28f0f1e1c3c647f58f0e1fda3d7c7870f5d1f6e3ed87f48f0b1f6c3c2475d8fb61d723a5c7db0e951d0e3ed874290071f6c42046fd903e1bf23c1c81f0f051bee40e86fa8e8f20743a34633902618ca400c8110c651ff640786328fa3202431945ab900616aa389c8010b551c463fe85aa80b71c4c02d470b8e22016a384c70b00b51bfe384805a801f1bfc00746fd8dfa003a3c0c3db0ba61994224809904fe074c299462b8f021e2441c86da86e713e41d7815706e218c436383730b5218ac2d186db106220943e884ea86df1b2c1b743778d960dda1b8c6cb06e10dd636583748dab1b1436a46db8d8e1b6a273c6c909cd13ae36484ea89c71b2427144e58d921392274c6c909d114c628f85308a67147c2994d238096348a6f7c04721a1192636686488d871b343614de5808a444a2e1c5250b853786367906e8dd31b343744dd98d9a43ea6e9c6cd21e9372602390b89b8b08a48614dc38a4643ca6d2c0372189130602384c09b3b1b3c85d4d99845242c2105c04904150836024820c8423012410844038096100a203c04b080d1006025840087ff012c1ff440580961012373c6cd0dcd1b9636686e48dc71b3437146eb8d9a1baa6c8c6cd20c1083e024820e83db00e40f6438b8d9e0e2a0e8c52903a102e602280b88ab714942ad4121808e0482091c0470245049e0238126824b011c09240b7808a02da05ac0450169029e01a80a6822300dc088411f808e047a2a0c5230a81151629185448ab314942ac45578a4a155a0f5c03903d507ce01c81f283df00e40f741f1807207c21f0c03b07c10f9e01d83e687cb00ec1f243e980760fa21c1c6cf07050e163678384870f1b3c1c343898d9e0e222a1c5230a85151e291854699ff1b1467f4cef8d8a33ba0fbc5dd03ed362602490f09b0f0e4c312c1570c4a419a37dc6fb001d360e4f981fb16e502ce059808f012217126bbcb7d13ee0a644d14d598806149c1e8865284a31704128824f0ca6))) (q (q (ReplayFast.packedGroup 6 0x3702604c5230a4a3054604855f181d4aae2af8b74951b157c54652a99482291c1ed8a3ca54f181c6a852a58a46149411d859100ee0d92940c5230a524a026cfcd9f1b36110464052a382a20d92950c0cb1fdd4a7e021803f19f94a76320864d0a4a149c20084bea5374a6c35286a71b414a6e6d386a91bf54a662188590a52f16a427452958a4614a411a81eea123174c1ed9090a52734e42418d44a5230a9430e528f8a46149c1f2528d8fb61c2a251c5250a4e128c201429d850a0a72945cd6319ce0b846d352898a46149403280630b1d4a1e6fa86071b254a161058334a507161c30b48ed8c8218e421788ec8b0b190431c8584a50308cc0f74de79bce37dc2498d08a4ff08ac105527d84760d7293dc5230a4a01dc03a858e86e31f6488e8370a2fb19bc8be52798bc241fa93bc1450956108c26f44b787920f92258c4b1096e194a93ac22d0419369609f8da4a4e7071c0f5527185a2093c1c1526f8ab644ac2ab526d8a8e08d483f501b9c763ff412d901aa4d7184c30685c4a4d311cc2754d9187723642933c5f90aea185a8c1c68f066518868c190728c3f18842d6861e9033148440c526582820482931c60108a549860a1812499531c34654525f8d1e2bea92ec5e104f92bee3678afaa4b7082c198525984620a9a92bc0e1054d49561658382a4a715c42fc8616a4a317ec6e9524f8a064512926c7f70ff9492e8a383e1079212e23f3c0830fa91e6e29784450f361f9a83dc3e9085641ea0f9c23503e5492621583e8a48f1e8c22952458d9a1a54921c2c30ca54906120836ea47f0b2408682f8a16f1a3c1a990b6a2fb17848be51a78d9e469a91ec58900ba01ea91dc0fb01fa48e635986af0ca50a2614481fca46f0b840eb5235824648ce07e80fb0ca548c6168824f071148be08383450eea1ca2916c54b03fd1bfe01680c90dfd482690487088c13183c30485c4a4570bc408852298bba1642913c5130c39489633785468f0f010c01f8f668ebb17f4375429d8e161d7414e43dd87ba1c6e3c3871aa25310bc216807900ee44a41b152238cda1ae28e0c07523814886157823704721afa90fc42508094876118827ea4371044386521980f20aba8fec2c323f90cde34a86e6865f0cdc322832ea42f04dc07384930231485688c87fca3e703448f940ff81fe194a909c1cb03dd484629c81eea41f041c003809aa41b0c8c18c8652821303a4084520b89660ffa904c7230211481e3a18728816301fc0585205810a034405a52038c9e190419a5201846207ba8ffc23303d947f63478330a21300ec88451fb8832033464c51f98a760fa28fbc6cf23eb138452789a3071e2bb28f9c085014d47c64d0839315d547be239846f180947b633d8679159947ae15d88cca3d30c7c18d85c29dfb00bc01980311df9080e10b8202a3cf052417e51e5863a04928f1c70b0fb615ba8f0c31d02860d8a8efcd47097947760e181d6a3b709b40f651d981aa0a9a8ebc1fb103541f636782cb20f947561258386a3a7050409251d181a602da150c2a116c1473e1db91cd8bea1b6a8e5c19d1d25472615a9174a38f19848c4518788de461a8d9c2cb077246cc8da51c58ba646828e1c7190e4d470603782aea37f10e4224519f8d1e467a8dec0f9024146ee15a8310a37308fc8b8431586a60c528dbc24b073a0e0a8dac69507721b928d9c5bd071546c61229066a26b0eec3724afb8596194a40fc4c522690a861508b7f16fa141c8d88ae915f61f6440f911d15561bb41b98b7b07221a3c525919f8cda467a8d8c50716fa0a845bf8b470cc211c43768b7b164a175c6c387d50fa61c0c04187b510561b548d8866b0cda2dac52583db09120b8c29951b1968e1984381882b0daa0e3441b87d501062dfc3768b7b23622d5433f91b5155646cc84551b585961a3c35e8353149645dc4cf824b07060e8c36d91b38bea27ca8d8c6cf11fe23ec3468b370d721af48c585f30aba2aac165825107120e0c0ad815907460c6c87386db0ca619f46a38b7303a215cc0e9853116d533162fa8cc4a177075433385308f0b0e444074315858642ea150c2a106021b5c18a400f8f0a003a150c2a116f946be33b880c859b0b3410551ad87560914409519f86a61af286cc2c306a60bda47ec66f0ca50a868d688fd11f22d1c574847102ae13943ea87d90eaa1e8c39a8b3713e60eac455824502ae10ec2fb80af22d2423c22b9171036e0a4c066840d042e0a8409690d89603055c1ba4afba33e055c580837b15f546b6555919587720b2c34a91950dc926b62eb89aca35711c42724315862a2dfa8d0c3db0a6544060f482fc97230f0c8d443159556140c8d0916d1722138c3ea87d30eaa1d943df831489930e6c6ce4315a2da2d5459b8b47022e1a1c24d918722020fac1fa8b7b09922dcc37b86890bfa156c41e89f303ea440c05785f7062a0c4c14882b504460d328d4c39b22e5469e16282511b39469638086d4a34710ec2fb8456a3430ec44f9519f89ca139c238843b178d207e15d83a7103d46760fd91108c671dac3194705815e10dc14985ab8e0a16aa866c66f2199466e1288388a33319bc83f51978b4a138a8bbc6630bb245da8cac5bd23270e2c0b88382a3231a24373518f810a00aa513c5f5144d463606681baa31717cc84551498cd645228c4c5d70da9461e08b9185898e) (ReplayFast.packedGroup 6 0x1d403782a6a7ab10dc22453d381b2029a9e8d0d727654f3e7df8f7303423cd29e6d0ed0ea14f2e2ed87f6a79308dc15353c79e8206ac74c53c59d223ce40d58fd2a78703e499343cb879610f27aecf5d032a06447635369a6d23f2c79b81ab1d1d4da69b48f590332397a9e0cf751f96068479b53bf9dc23be40d58e469c2b38a470281ab1c2945361cc914ca77b11c427b843b09d53eee27b8d869f133e247dd501780e201bc1b14f899f12063c80b4c5398c6314c2b08c5ca777159c62f53b98a421a149adc1fb26b514ce33283db0a664ece23893b2a76f02bc75a53b581061e643c053b3887213a2299c7e70a654ec611b8362a75f078c01553ad87860e129d5d30b0a890f261e483e0a753052c08853a7845a082a9d2c1450241312611c82b0986b11c42744bf398922fcc2778c34a747137c0a28151065d15462f783f521ea15429d0c02308f54e7e3e1849aa73b151c93681eaa73744642a853998bbe18729cbc1fb061e0a349cac7550ecd4e4e86980b9011e0e229c8d1e5024a04fc17c538f83a614c62e8865f0a614e3601c806b006e01a484e82f4a71700a41e8936aa71307840e85387858a43fa2d5c43b0b5645c29c2d23121fe07b29c1c6890dc9446e0fd911b270315843b8537f8496177c7ed537d849649529bdc2cb07114b6e2e4855f25b64dd29bcc6bf0a32187a89cc46722714dde34281fb22364dd62af8770a4830adc1c79240a6af199c3be877b01061d7c29886a705cd1c162fb8704a47b0b2c9ab522f8b0e48f28cdc6cf233533ee2908cfaa3f704d49175187827647ea87ac4f721e943c633c90f0a2f71b1c8bd42518d9e09426acc04b1ab1111e21c8446995f1b2c65751578cc2455a887c687230d1f5e27c87d6a1ab13e486a500b88e2402a81dc665221d40e681d9038908316bc420536b8bfa4daa9a1c1352685425e0239096a5cf04d497348fd8a4623f2965c215259548b610d922ca46f087c91b42a189da0a829b9c42909bd3a8e2178ea2a42308d490852ef84664bba97cc13f25f14dc621483e0a3bb08548ee52d38b5e4b4a915c149245547f61a991fc903317bc40c52538bba494a905c421241502c605e80b0a3b708c48ed51e5828647924d6c5cb1359462e280918a8fc31b2c3f047dd846e1f72408c69510214dbe20f84b6a6db10a4947475d8d221d728acc66f22b1348e2108d2280b316c402c4dc5838e37126ccc0391b314dae348926ea6d306440ca8ec0a67b0ee492a42c985924cf28b4c4f722d14d9e3448dd8a6cb15fc0fb85f926c74c2c2ab5361a07a1b6a9afc6990ab544ce11b9132a6bb08c40f5535b8fd21d8c1875359885a137a9abd0ff054d4d5603c807304da476c01080a6a6a700fc098870ca33307ac8cc81eca6a301e403982a6a69f086c29681c303b14d3633585408e371c6c1ef534b81ae429a9a4c4d3097547e621591f8a68f04f438653458bbe186a9a1c2e102154d062d685bd04f14cfe06d80a6a11308e48444093812a024c2e24ea38c2a3a8a7aecf5d033239826e1cdc304154cf6163802aa677038415553398bae10e422250978282425a8a9c6cf22a54cde2d485a30f46446422986010a994cd687f90ad2667056c0ac90e6a6630354059532f886e1112996c63b0c861af2995c4bb0d1a1d3c25c4c298a4e1494326864109722f96210840097b32f945ec84f718512f9627e84f317c90a3e2f5828e905f0fd42b0882ea65312cc090532782860c7408f53258e1e1f3426640ff820203fa04ec07f017a0272991c01b0026052c216807aa643108c03d531f8d621ad407a531d819a32a298dc08126110a0600f80b484ef09dc2da8280a63306ec9078736a62f05441b15315884a1002989c42b07c949e60f5927903dd4c460a886b70862137a987c42507fd4c36245812491fb0b0c47e530b8792107c1f053098192110404e530781020272982c23b00f54c0e116835ca60315fc97fc5dd0c314bf69198120a5f7108c1ff52f981e2048218bc31f062e194a97bc23521494bd611d8364a437010c90d52f38026006c03d42f38022006403d42eb85e60bac329520f9b5e483a978c3cb07c94bbe17581eea5db08ec2c8408b8112022c2e25273845249ca904c02f24114a462ef9290a5d705148de52e9879a0f9a973c0e905c2041a972c70b0eea0d12257c4af01fa0482971c0f91bdd4b8610a81c303b54b7e11d82330a8142260709088a5bb124c68652db8a624b663e887eaa5af023487352d38b824b4a6a9c3532501335602380492405333e6678d531b2a0b8c66a52d5817e32ea969c27f240209f2968cccb026e351204fc4410192027a604c8d507b623ca5dac56516d12a062928a8118120f6c5dc8bb38abe2ed2540c5670ac22ecc1ed8c0c94ff148c2928a7f1506159454052cf8206439a966d2bf1bba104c6fa52cb85c64772964c13b0266338a963c039006a09fa962c0c52587020404d52018a4614a49004a8d951a2a22667d2c319ae0b7466752c385be0b846aa51e786be479c1b152c1806600c46ad52bf8836105c6ea4c8583863212645c0c5019a322a95ec70d0e121c5c907c723241d4aee017803319b54ae606a82aea56f0bc494052b5810a02d214ec60505394ace9598d93042e35fa959c22504363592251c42309454ac630a9106a55f03a46a152ad8bfe441a607ccd90906)) (q (ReplayFast.packedGroup 6 0x1b144fc9415134a37cc28f85210c5a2dc45bc866f09d21f4c3da86f316fe47ac2b8944508d24f248d044e99226243c82584e909de054ca198b5aa9572cf43ea94ab08e22d32a55c4f7209547ae28f852123d62dc2a54c30113f20f0c05c80af07623af2a2ed177072a0754a2e8826a5bf054c87e51a1969a0b141cd82f705f2074c08291a116e2177483f83d525be2d9aa53c1770a35529623984ef2095528e3e792c4a94351e43dc8b4ca93f13bc310549d88721fdaa4dc9a503aa2942a39c39114a1468633291a0a5df19fca3951c58cca471279ec6651e792ec62e58bb0a177175485d41cb83964bba88ac5031ba51ee63dc949f0d960d9c18083bb2246526c58f89ed1662527488a8b5ea3d7494c5bc47b9a8f22d9ca4f947916561bcc5bf865b0cf60aec36584710f722dc44fc83a523d60e441c98a51134a45f42ae857128da2de2a4fd49b16c952761d289eca26f0cfc52847b98cb6147c3dc83db0ba644daa4dc65b28f219ec15d836706020e9c0ab85a527d62caca4a8b1c8b2f11c48cb86d50b2e166440687d320d152662378b4ea8371a44a0d549788e24a5a3a8c7510525525628186932925445e2ec9116a9270eec373548d80ee52329d5cdc52755125e3489145283613b424b549180d600e401b806906c60bd2a47c5710a85420e21b9082a91b01bc235548b9496270c14c8972a9130cfc4e15487888a116428d5297874e4a5a651c2bb194552162819250a907146c34984bb084250a2409d07521da204a4d7c5cd135d52062f993caa813175ca04547f8d9617d412287f6a8f31bb41d4867b057651e2409c4eb0b52204aa3ccb6528f220c483a91ad13ed432686486daa85b51d427a942ca8fb045c613547ba1da139a41cd11d10721dfc381847309e21b6c2d084eaa8f32ceca3a8b64a26f1ff43529136a8ef13ec5a754758be613d436d54738be613ec36d5471819e1c22a37c5b30b761862137c26504de1712a36c521242a1dc2a35d1190ee10fee2bb86970bf20fec2ab5469898a146a3dcc51f07b61ee2a33c3eb08a546e614c91b8a4bb092c92e5465815e14047665463815e468a8ddc33f237551868b790c789e6431c3de545f84960a9a2a0c5dd0cde15029f9c24506dd4b662fc86970ae2155a82fd38125b2417a8b7c67b098e13cc8b7529785761b240ab944f27e64a5aa29c5df0c314456122945286df44541b751178726445c88ad1150da951162fc94448b4b13cc2d2545d8ebe0b9a7e7c65b1f9d514e2eb9452a8b70ec4a29c52128a5516611b90b4a8af131c898545584be46faa1dc43b2875465e4138821101a43e48cb539ba7361f028ebc23f23ad51162ee9444a8a707ec3825297a52e0dda9e5c4372795417e32d905ea8a308bc10747ff83f64fe22d2c3a705761b2c2388157289e13ac2d485a50ffe204aa27c3a70576055c2d34cf39b320cd23a6c74d19e551366e18334a89713e486491cea89320343e984e2a00f121c80384e2a6af0adc1c7924103aa4d5a9f8d03f0fbd1dee0ab86cb235a169c3bd93f109d5511e0cc8ec2a88b15c430c508787b63cf48439156a80f10eca0354438b7a09f2a20c5dd20fd50fe2ef827ca87b49c4105543b87ea43c2219c3e7086550e681f8b00a3630eac8d850ef848a10dc2fb90eea86f1a4c32953af8a4217bc8774541a75e1502a1ac039006e0bf29b1c5f926c550ce34b919a8ff714842f881fb0ff54fa63cc80830a3e174c9f48780a7eb17849fa53638ae24d8c83f543189ea0deaa17d0ed232d1a6634c85c2a85b40f4825542b884a12eaa14c4bd097611dc200521980e64862a13c3a30d85509605784fd1db94f369e69170a02f405c9e45423884e0fa2a10c1572765507e125933ca83b0b0c087835105f1506e2fe8556a7df10a41f45083a1064cba2f5c1570bd54fae23893eea75f00ec01c8546a077148c81d4541a75e150281dd153058a11dc8cd854102b6078c6a34fd188e240ea7e7c46f27d5388e7118fd108823f3a8c2c46f2309506629085ef08761fda8d7c521235d4fd60f4922527ea4402a0bc69b04a150561e191b6a827050c8865411883a4c92a07c6610d8a11bc9e8540d89de0dea9cec66b273943f616290fc981f303c6e3540b8d16155aa04c4370fed501e2fb87f6a80b0124025855aa3d719ec8f554038a4237caa00c07904154ffe27b837a900f07ec40344619b6611829fed3b3031e361a9fdc1c704154fe62f285650cee153a3c4c02f006612221efc7ab0f120f7a9fbc15727794e7e3418521087613bc1fa939f0e254f4629093d0a68b116c99752df88e2122286cc66d21b120062fc93448f7312143dc8800a19b14842f787f688570e7c337915922fa07a488090cd25be10ac13b80a521694fd61ea810509114fce3bd84e927e3169440653ef8b4e4eca9e8c68310194e2616393888bd711c42f582450d9617349d993d10c4e18bc2d353ed8bfa1a442ac53eb898e121a9f4c23d0fed169e36587d30fb2203488e85a706ed4f9e0ab8ccca1eb0fd487a8818a7cb04dc99253e38d96055c9e8c43927a13d167f68e9d03563d129c4c24927114f869d0815ca7bb00e401a82768a8348949ee854091fb45648be88fd27bf0f349ee51858cf246129eec42b07c12ec62e685c917614f6e013815ca7b303fc0ae51018cde440297ac14325e94d6e290935aa7af) (ReplayFast.packedGroup 6 0x2ba2847c5d120eb147c2b44b018ad22b82406c66f165e1e5c0aa94850d971bcc59b466f8f2e14bc1dc943b0a3e2bb45ac89f7167652145be85c916ca15a6365866e8a5f14bc3cb81550c6a1b9c28186c30de62d52297c7970c6a1b9c2818b5887b30f642b4852e8e5f055c580863109c906ce239815709d5003e596943b16961744007879702aa147c31a8adf168227a436286f3168e376427681b28df75304275466f89ee06ce0ab843b03661df43ea83f1a35a18c4275424382ae10ec847872f21da41d427586311d51003e0078b4b02aa1bcc5a3400fa8762d2c2e8839b0f2e0d9c0aa851f0cde0b5432a863d0c6a17eca4286e50dc6204427686fb27261b145a088db11be27a459f8aa1165a19e423981170bee10ec0578e6120961f543e987a30fee4e6c40684570486091c1cb82bf07e2003aa60c7d90e6a06daa40d46b0fa91e5e3cb9481169952fe12293cca9630e4c4d2548182aa50ec3cb8b671656441427b8b3ca107147c841547f8392094aa33c679224d501e27b8c4aa263131c33c9130a7d30354831524fa7d2234e58f8b1b1652234c8a284ed15b650ec2e886c50a3e055c8d587d5163206cc4f248d396524fa4891924f07722c7c58d940702aa50ec32a8b1d11a6233c54e89e5098e1bcc0778b18a80f0e8c89193e996561e5e0aa86ed0f2e140459d53bd876a2a925fbc4f909fe2fda9cdc23f280e2d02997c263018e0982946c1fb144144166c38fd10faa1a945d2c0831e791e5e3cb89f70f2e05545d28675239e20c48768b291b0e2d92841c5d51be541b687486da9f7704e40dd910506892fee3788c16974b2d2c3cbc6ed02a919b61db89e882ab19b40aa87971705286e27b81b0870708f41c1483f887217cca1893e90fa91e5e3368b490f2e1f5441f47979436020ca1d91c503a60f6c3cc8ba50ba21b143cb851f0cda2ce42f9843717f6502422489a1047a02642ef827f13ea0e64a3f8aea97f71e6421b94b129012c0e2d494b0943719b459349d9847e0d8241fc66d164e2d8c27c8d868e630f6c84141b3848a501a0aac66d16720554336943b0f2e2e9431a8dd909da174428f8731169226844fa823f03651e9e45589a08e6319b45b146fb8982479409292f900ea4e1417a41558caa19b4a1d8797174a18d46ec84ed02aa2d8c59c85df0dae17442ff8b4903621bdc1c6883f0f1627d41bd87d50f4610ec36280af0bee41b406693e908ae103423241b1a18a0dea0aac7970c6a376427686c307465214336815510222d8c1cd943b174a174428f866d0c7a2ce421d81b102a60e2411e8b4903671b141bd87d5280e27d20d8c6fb0fb21cd40d981b1015e286c08b89d88df70dec275847317f505563368b630f2e18d46ec84ed290a50ec5d285d10a3e19b40aa847315d62ce40ab843b09d61f6439a908f13e905565ea8b091436055c0aa908e857b169c27541558e5e43b439886c506f6501c1228b0281df02bc08b868709e611c4364851f1fa245ac3e087bd0f8a1e8c87687e90e6a45a48d193bd01de0af40da80cd081a0fc40aa86fb0f4e11922d2c6870b4932be2c8861e98c711c41ed8488988310e423885d307b61b1c28f93011b0e3f443ea87d301061e643fb87b51e7a112422285ed0912088420d80c9026e4a3260ac7410ee5300e9cd849a8f2f2e943cb866d17db1bbc5bd4bc98d0250b25dcc55f0ff12e963368b80972f1a0c87a47978cda1e5c516866d0f2e318c3368c1b177e2fc422d8c4712d34d847dd47978cda1e5c5cb89691805284e070846a92d319b460a8439179217a422d8a1309ee50ec2e886c50a3e19b432a863d22d21e7c87690750e020d842738caf0daa08f40a98b03071a0e224b3c4f320e51e5ea5f896912ce50ec2e8866d17c22e942f4845b086e0f6c99787970f2a1e343ce8f3d0aba157c61e9145283613b4a33496992ce19b46204967a876174433682d50caa11c4a60896712d22ee41ed8bed0faa1f4c38180830f321ed441591c51e7a4ce48df8489090a1b5420e8221019204dc12f92bc97db4ffc5f654c1a87619b4a6087d501061e64a5b8b26a98319b49ff8b38a97f19b45c154b99e7a213436a54b787b63cf43009338a87719b43378b6d287619bc5a1543ba96e1bb431a866f296e52e4a1d54bd8c2217129e6d3cd27fd52ee27b93ff015e1f543d191a2a9731bcc5b88b6b0bfa448c8a29485074613b44f78b3316a22d742fb843b06f602bc87887d50fa60fac3aa87bf0ab645bc0fa8aa7052620441228ae4a87752dc337943b0dda2dc2a1dd4b70cde2da4a1d85fb0de62daaa1dc63516ba1b8c2768503166650ec5a85361a0f245a2404c4f126c22022a5bc66f16dd315e2b2855f18ad52be33594aea96b419497754b38afe187aa58c257089152be2fd86890a7d4a36946856ca603361c3f391c4a23f108c201453f8bba15fc9808cf50a7e185c88f86ba9acf177c6b353d981264f62a56c0dd056152ae07c808d02b94c162179304a9530ad433487e8a90f116c27b8fa2a907134ca4154338456073486151eb8f46115a642c21519094686092811f0d1a48ca89bc4c50906521a6cbc1fb16f113a65c28b67167a2cac21b85d70d8a5284577869d060213a41af913714a227e41d894a90786056c6f08d97134a37cc414917689d32cac59e94a115de0c04a558083058a0e6c21b85d70cae)))) (q (q (q (ReplayFast.packedGroup 6 0x209601c8cd50c8216dc2df864f0a4616bc2948825046207b46c48331266a0f02651c43b1945209641285c90b6e16bca6f823527ed209641285c90c8218e435d803919aa19042db85230b5e14a431c85870b121f8c948861d00f632e4a054825904a190431c86bc904b172401c8cd50c72223c4124c598c8218e42ae94cb0d763162a71c5c10b5e09e452887e58fca269289fc5230a5200e4118913f03d9537629285270956100a62cc52318b21494a6e54e18c82193c1518d891ae1537e2db85af0c31532e2ae85c90b6e16bca6586188fcb0e543f254cba9961494a6e94cb0a46316629293cb18b153765bc85611705532e2e485af122601742e4855d298716dc2d7861711da0384452540b8a4a14a493f9202a54f17042d7827b05463622018c031043e32a22e4d40b16fe17241a994c28b932dfc5c2852316e2294433385c929964a9c577839129b72caca5c8b4ca54f502c5bf92a729b3244c48785b70b7e193c2d79334a9af0adc1c882e6a54f294494094cb0a462dc429289a503aa358c883823b29a210bc15892a71ab9534ea698a50a9ab334c2418d84a9a707546b1540ba8161494291858b0c8218e435e84d3098a1574843cb71170a2d345ad8b2b0cbe421aa68c5230a4a533e03980710b1d4c562928527262953360b28388a997148c2928b710abe2de2a64c9f905322692a05d40b2735531e291852904d6531611881eca73f11cc9cf54c397061bcc5c254a39a72321c68f80c50266528aa60c6bd08624132a1dd29b16f54b5e07c92d6a81b10c42c7540b8c8218e435d54058d360ee487853f78c3a4f96217882ea7972de42b08b70a75716d42de8618a7372e145bf86f31705469e0079435234d2fb63768bec97f72fec60d5395887210ec58c538f81ba4f2289dc42d22754e064f682991331081e014820708014d7e37788faa6830bbc1ae53218b0e162403d4871815e21c297bc5fd0d2250127f1cfed0a963f8a931c575281527662ec89d8a49f2ba457686f315d548fe01c92f68987011c02584c2a3cf07a482641558cd615cc0aa51b9875e473c83b8ea891bb2374470807aa2ff03c48bf515f80964c828a0d111272a0a4a893c14323790a4633491c885170a442d1828a851b17c414646ad8d5a20d2878c5030dcd41e621d94a520f2115a41cc18b1d990dde27884731072204c1bb88310b461b6a870c2b70cc60dba86ec67f09fe1b6a388c6830e21423e33e86daa0bf490483b92ee9f9f11c48a04ca389ee139a478c24522e223c483348d381924f92466c62d0c46189c31788cc905f14942918590902f20a4406c083217515662ad8559079e4c3a146c3a5194607ec478828c8fc708d40f642d185a2093c1c547ad85ee08b48f34797801e0bf417c823322bd1c462f790dc8d5b020c8e2462b810e00aa297c6310c520eb43158ea886c317bc1fa85210e220d84870879f24c62062274c00f007200dc17d4497801e48fc08691ff210110ae2748ab082ab1a442fe941b27561562077c5e10855003e007849716c9003e24b879701de18d4007852f08de0554263943b0d5a376427691050f5a1c149278bb68f5b125c59d46ad967613cc23784c70e0a2ddc2fe86ad236a1f549fb8aec8e0b17bc41746ad88761b242fe91b516fa147c2e485e90fee27dc1228aec892f50ec0aa80ef0de61c14007852f09e644143cb8655163213cc88285d108de19e4263940d0876286c3ea87d321e20e3404187b50f7e1f8c1fa8fcf020a423c356855d092e2c8a382c7ad2876174436287970c6a003c297846f02aa19e4263851f16c217ec3618dd915c627b459883a309da09142fb882f16be20343e0912707d64d7c0fa870511a520360aa85f72876003c29784c708de1e5c31a8dd909da20bc12286c50a3e502446947ad8f2e20445b040ef82aa03bc36286f3101a1eb4598905f16c21e5c31a852f001e13f40aa8117230a1f1439a87c1223250ec28f86c313da0e8c05785f7270206dc0a99387102e266282fc00f02aa1ee45714817847e4f2c46947ad81de003c0aa880d0de650ec2e8852f0caa045c279916f220a1f043de87c50f5a020c87687b30e021dac40b940d1f9e1b54082838d211e417c59b508f86761a9c9c782f4a0bf18d43cb86c3074617ec0aa852f0cf2003c263943b0caa0c4c35681f50aba15842ac8b8e901b055407786f328761e5c31a800f155637642768aa5220a2a72077c00f0a5e0554263943b0caa24244828b3b101a2abc4fb83b1022e02bc27e91850f821f143aa8735036e054c5b2938701de46e44d148d38f2e234c5d14fdb9fb6083a58ac5670ac22dca54dc6770cf62b5a297c52f16b218d43cb8155001e50ec29786f316aa37642768b4f220a2c72297c79702aa003c54d8503228a5214379908f0a5e50ec5558b7320be2c9254dc797211e14bc0aa943b0caa18d4a428b7d0ace140c37391450dc60e8c54d8aaf16762ddc05792db0ff2074c14a8d7707324d0254dc79702aa003c297943b211e52145be8503228a2a6c3dc8b1520be2bda54dc5c90a3e2a6c5608569159d423e3cb815513d6423c4fb4b0195c21ee4551466f8cde2b32406caed0f722aba337c7b9161514be406866f0f2e14bc1dc815528762c045a781550de61e5ca428b60990b01046424b01960227ac847d4850de627ca580c5d10a3e2c04a42908f0de6) (ReplayFast.packedGroup 6 0xc2c0b4845f0c8218e49b6928f0d72323603b807906c53216a648b7e98d334f4696854b1a99315620b841d1bad304e292852924e92ec6292852708012b1e2a589658802374245ecc87191a120c638445f88be22f418586410a46149431c86b912b34f2c5c1445f88be0c2c2db85af0a26185a45ec30b0a4a05a429485af08be16dc30c8237041a35fc3208617225203846ee888d216a339c45e8dfb09062b1c50b48bd861616bc2db8619046e054464e488d917a25940fd888c928308dc99d4843a526332a2e4c48319cd117e18585230a4a2dc45bc8b7f0abe37745a683db165510ae2158b8287cb365c4fc430b82d2148c292823b1a521adc185928924f6441ca689109081210bc1ae85c908be0bc442182d50b8216bc0c0827f05620f946c689591bd90f9629281690a5208342e085af04fe0ac41f289411aba362c12c89a492834b044ac8177128125663038b7e9283354463f8d2f0192097c09d8c84908708ec18594d124f6148c2929107085e05a41ae85c908be0bc45a685af0aba17046d88181182609fc30382b11b01117e69485c9047605a4185927b06ba0b542918525220e10bc204928929a2442435b8529041a193c84e81ed169a09542918529128224c48ed92bb02d2148c2928ab116e22de44888b7f16560f6c6ea8dd71ae6336c643845f03f2210a4a0cb7f0c0e2502421c1372579172611d8169061649ec1ae82d50a461494883842f08124a24a6891091a521adc294820d0aba0e3417782ed10860ac43ee8255169a304c5d889590b921f945e04c1398aa31945de89bf8cca33a24acc5231762172462d8bc107b6375c4ac8dd48b9319842e48b7092b34aec2918c5b1782117c1ed8d7319b604dc642484386164a24a68823b24f64424694816906ba0bbc2918525220e10bc35b88431282181c4988b4c928337b46ea92c719c124c6a6a8d8c90870c2c5bf46f599a64abc68a448d8b82193ca7243e58b5e170413c8d651af2353c6b5860704b226fa185cd290d6e1a7429281690a5208ec106855d0bfe0f949208c1302d2190432685230a4a011c022804b108622f44ac8965097e24c44a083f518d2377c6ba8cb71bc633f420c81f9018612349a9830b107a197c37a4c1387ca490469485870d6e14940b48529047608342db8c131af633440a490b5227e4d0494880d91a9e35ac8438c7c99a3148c2938cd126264b1c6b94c1393f205a499a4ac7982607ec5634d979b2e2ac21f2cd290b0e1adc29281690a5208ec10685b70a4616bc293861d08d20f9498a92b1216a4c9c4fc9335a66a07ec55853358a4a2de2993cd7b1ae63344963c48316994ac60b48525008e22f44b2888d253a07ec4a08d7b19e2124c6ba52418a46149421792b0a29f050c9799326a1eb2bbc1d28ab09b9f08ec32085230a4a18e4883886f299534a62928523047605a42c8807706c5344e85d93f1248134362188c5898d708ec9f24c59847220ba4a2c5230a5253123f2cd5d18f611046ad41698a4631645b88b850ba2197c0b4838d29b51726a5c8b2a82d3243c5c289130a462dc463581690b9234346a9835306ae4c845288945054a1f924a2c1691a1a31ac48789130b920d5c4a293209a1b2cf4291852518d605a411d8591086210945c18b8516e2174462c86410c9a170428e8d0d16b612fc18e8b6724aa2bbc2b489f89a1b14945bc85ef0cee43d45b34c6b970a31ac0b48c590a462dc44d28d0d2502534a686c91302d234342e44c6b8b6e16fc32785af1226243c99a81690b92244c6358d0d869e0d4464ec5b70b5e344c30b4c6b95de244c0b48c590b9217042d7928128e636f464e8d2902da31aa64ecc5915de51cc6de81692502244c2e485c10b5e32746a6817918d5327662c8169031a06246e7831d1a1931ae13d8c9d18d5421e12f89a49ae3320c6d584411b610f9e291852707cd344e487913899d31744a5c4c6b82d231642e486410b82193c2d79281254a31ac13d92a7221a050c1e0833898d70e846358b84993b16bc02e94c298d713846de49458b6e16bc4a2482586ae48ba2d5cc771a5e096c695425799ca368c1708d6082d320940b485ab0c9e18e412b818305f52a2e6748c9d0322343a532c22f0415095e41281690b5617042d7914f14a2243c2918b71104a095c0b485ab19aa17242db85af0742269499981d51a56344c0c58ca5210a18722d5c64f0a4618e417b8b7129c62e120b4c82519aa170432785230b5e18e4a05816905ee2dc45c2890f14a2333c07890e70b5635540ea89a5014609fa2d5ca51121e16dc2df864f0b5e51cc1ca8aef266a26920b4c169073a1724a708169904a3354320864f0c7216ac1d084e905f605a4086817f1a7e4fa46b849cf845636222d5c97d2816209466a8c590c82148c2928639073616ac53282a723b201cc06c8d3f01e204744e785910d7a13148434a65847236944e7d28b14a125f60358067054d16ae66a86410c9e0df4999833100ce418a12bc5250a52537c93f94df01ba209466a8c590b9219042db85bf0b82193c2d7833104ae16ac1e082a7258e4cd22d5c0dd02c648f41e0425787460a542e0864f0a3a149403582a304720f046358d6326660e2487e817902ea3244945897d15162a3c53e89cf0bb2095c2f885ab14c953969998388a9bf17242db85af0a2e1872a65c5b70b5e18729fbc42f0c31)) (q (ReplayFast.packedGroup 6 0x377214fc5c1026e375c97183bb21fa0d7a091cd73042e034c0068dc1028607f43ac802f0b6e048c6ee9087069204dc6eb81250786129c6e94123a9a217fc14f40d3828607f46b98041005e148c29281231b0a085c1428cb3023e007c05a80730176034c06b8d391baa04cc384828988324b346eb86b725d9048e0068dc103fa0f0c09186410b6e1b8a006c3a3001a0a241db8168851319042db86e4801b35cc3ac82891b0a085c0068dd5019e181c14f400d9ae60a246c282170b6e0e8c0a181fd0eb2190429185250dca05a436c8ddb210a00346598ddd018210bc956829e801b421c3a487910a4e482c6e8854b245a003498683f685130e8c32085b705121b940b442898db2376c091c237028607f46b980410fe600bc1ae83630246375410182891bae04dc20c8369829e1c22144cdd50d3a128c35b8dd11bba4b342a5821b0c0215b2091c143046e0d8c32092412252038468192f3094e048a101c64f0a4614a431c80cd019234e464391db213107f66b986410b6e080c18e8dc10dd607f409981371a72143c6eb41fd863a37041808749005e148c29483ef029e07f46ee908706920a240e18d5b00724a0411981ed05da45346d583691966030405e870a86d3011c292852725ae347c1b48ae70a963744259840685130a24141c0b7196507f61f7831d1b82050c023830100821d2411d87471ab6070c14481fd19660a0c05a8d85002202141798c870812422438447478476148c29480391aa601ec9f284091baa1c2406480cf0e17321c8ed8d84829f148c2948055042a085c10d8d5b1b0a3774a6391db2482053c64343ef8286011c291852500e60fbc10a82170436356c6c28ddd227e441a1f7c0bb00e60c746e0830100821d2429185250e12421c6ee92ed1aa61adc6ad8dd7038610641448dd501ae32ca101c3011ae601043a4872d005e190432786470a4a18e467c812b01ce046424581751b0a085c3858ddb0dfe01cc05d876d1ab21c246598dd1050a0fbc10146ff8e8e1bfc3b9ccb3032234e23b6c6410c9e191c292863900e602ec06b8d5925261c223a3c6ff1a7206248538d1e8e17122c2928527092212546eb911f1ba11bfe28785111bae375420c947082eb05d40c8819d1a72192e0b28d1e8693010410d87088563010401f8d73064233e20a7c1051b56053c11b87a90e6e02642d781bb1a72053406e8349250244349698d5b0562097c1718849245d0d2606e814d1baa193c29185250c720d4c17e858b1ad648fc2ff8dd108c611340bace951965053e11b87c90e6e193c0dd8d39029a03741ae909d271a4ec491f814f0d3a1adc6e88dd7099a122c249812519f1053e2948523046607b42db85250812051c6ee9241220e4a446ea923f251d051e62a92bf082203848af8dd08283051c1808309060a353467c8dc10026006c0a083bb024a0f0c246839d290a0aa20a3cce101ba08642928527028e356c0e1814f1bba05d41a4864b0eda09543a382a7040201e4563464b869230540eb414f8472190431c814f00ee01a4030886f105d053e19d85230a4a053c82687730c2a01140258cd51baa32cc3258dd0829f0cec0a781471ab6070c96080dd0432190429185250c7201b42178425086237546e88dd70d7a162c2ff86ff190e1c2c06192b519651c2e020870b264a32643a58d648dff010437f90890e8e4c9464c8d6587ea08023b9c23901ba148c2d78525105e48bc826414f8472037432085230b5e149431c8409105e413435e8615029e37542068dd1009648ba0a3c0dd04320cec0fa80410a4614a401c823123b648046b78c8705aa051c01683490ee64aec6b2908921821024958807b240622ba844c0c9017a375465980452111359601682190676010432086391bba1aec2a58d651ba201ec20484210e1e03246ea52bb81ba0cec32085250c724aec35d8c8511ee4c8295dc52516e94ac620480370c8218e4023813f210e377462c90890d7a5374949cdd5251f10346e85109810a02ec05a5087881231542088d97a9ba37426b7c64f0c72531c17c920082eb0b549008d5b05c205d2670cce10d3a316421886a91bad35ae2048c592599359629280650096335445c8c591ba2152c6ee4d4d86020c248ad8cf882eb0b7466d81751b5534a665992b5190d33a60bc8daa99c31a9c6ee4cd18a4614942c58c590bfe0a7c6c24cab9ab23742375cddb0dd61b640b44ca196ba07544cc4c9d817e032c65549638ac2157c5bd430b92c606240c58c9682d327e40b483b1061505a60b48ab0861705a4558830b13f1321632085230a4a18e4a6086ba98931494294822b0419258e676819d1941223615d824106dd1fae26981248fa35344624445f8a4a14a41f2c22f04190c2e0b485250a52084418583bd07ca35ba185c1690b82193c22f830b0712531c29285290422148c5b88d971a9e0e6c87f949a88bf149429481690422117c1e18d6e88bf05a4292888d03f6258c999430b82d214941f2890f1226149429481690422359418586410b6e193c29185af0a4e18e45b8842b08be00aca6c89a5190a186430e86bd08621f8c2c48d4f03aa096c5288c7d05f6036c0a582f288bf05a4215852516f2148c5b885290422359418586410b6e193c2d786390d761af42ae87710fd61f44a6c89a5190a1f8c85d861d0b12353c528825b05f631f406d93228617) (ReplayFast.packedGroup 6 0x41c39487750e4e1d04069812901da096467440ed801a366c09a85230a4a25e44bd91dd01da35cc6ee90a90602117a094c0eb0b8216bc0bc827881db00346cd81350ac20d32075c08d1a3e03a40068d9b026a02c408387290eea034c94a8ddd0d4e0d32040c081018e026a058c08d1a3e00346cd80d3026a041401785230a4a14a429382e105be356c6d58d6f03de4a540f882751b0a01e46ee8255190e031c96180b10e2d023604681651a71023604680bf269632ca069c5230a4a084c11382231bba361430a842f0b1d02360068d9b026a06ec0068d9b026a04140178c670a3a148c29287370e721c8c881808d1ab635bc6c2822301a60b54083834d00061a74353870d1bba102485740d3801a366c0828d6f1b0a088c09a802f0a4614942948527252a07bc6ee80790163486c4b2408d8e72440c39b873f0e4604d4017821f05c24d0c083834d068a000c00480ed01d619ec32d870d03ae076c3dd85d50fbe0f62042c5d30f3500360068daf010a02346c281291a72032c06981470161034e06d80d7190e32cc069807f0135053e13d83a0828f34e46c2814702de321a0a3c0cb01a605d2094c08d1b0a02c4042800d1b5e037c0b181611b56321c12e80c7013601f403f80b519650236058800d0e46148c294808d190e00d404391db02da356c6d582e302c234e4099810701ca039c873804719f102360a3800d1b5e0234659807f013609540a78084811b051c094808501620034391804503fe02340fe8d390266483c083825501ca25f487341fda48219043278639029a146484d86b92219051e04280e1016202f40a3412981620b549408d5b05c636ac09480c502c634e2094c08501c202c40068daf025205d604d807f028f429c659412985aa4a046ad8085248237741108175005e09540ea89410bfe051c09481511bae315435291e2828f0b549408d5b05c636ac042823704aa49044a085ff03aa377411080b102ea00bc2d7910d0d3a058c69c813323c601740a340b1810a00346d78d1f0162321c1448d8503fa49041418ddc83fb07f469c800d1a3e03a404287230536041a141c00d1b5e347c0588c8705120a0c6c2429b826e14646eb4289818e034c961428383fa34e416a855d010a053488685191a0507f668f80b1190e02140068daf258a09540698d85029f08dc92b40b19a3e053c058417580820ac46098d72829f053c6c2817519d203a40068723020e0b5417192811ab505d60a6808501b600d4006873f026e04ac6eb8cf9085a42ac84b8d730466356c0bc8dab04b24b2a0a7c085006a03a40068723046e053c08381370256375c67c842d212d053e294852323b6356c1718ce8816334e468f9205031632ca055c18f1bb50216006873f005e02ac6b98041024602146c28217029e34e40998175050a32cc90281fd029e02ac6b980851b0a085c02080b1005e321c06994a283fb02146c280ab1ae600bc020800d0e7e048c10b814f1a7204cc0ba828521a632ca0bacdd50c0e02c4868414f810a3614006873f015635cc0918daf029e05ec643414f81a64b0c32540d38a4614a412a825b23fe356a042c00d0e7e02ac6b981231b5e021465980d3190e01fc0a78d39013609544a281fd1ab5053e0428cb3032e37040ba818b19f24f0c68f40d3846e03640698271054d034e294852323b6356c0558d73001a1cfc3918dab05c64b2c12a93d3010e347c074810702664e3c69c4085801a1cfc0558d7302461c8c02281ff1ab6034c69c8133029e00d404290e701ca06146d582e3020d053e01780ab1ae6003439f812303fe356c10a80b10082034c643814f1b56080c12a81712945080e06a93c883ff011411b800d1b5e148c2948039250207b48ed82d504aa321c90792c30256347c96b8cf881a7003439f80ab1ae6356c0698c8703fb05f46d5814f84be4b2a069c17923e6034c6d541239baa148c29480cf018603240668d851966321c69c817923b647cc6d58d5b01a7095496540b18812034a006c00d015708b46c4400d816235cc0068cf90256053c017804102461c2405d80ab050502c60588c87006a35cc0068cf90256053c017804102461c24082864d0c9e05d46c280cb018234e46598045010a058496741238a4a149c20480d3024607f46ee841112c907f611d86b727c9048e20486410c9e191c292863903fa375a058cd73001a33e4095814f008200bc09180b083fb103c94e8caa824701cc05d870901a6035c06f877281a7148c29282891ba902c66b9800d19f204ac0a78041005e02c46c280c70eb21bfc6ed81a1032a347c69c81631b56097414d40b1801a05d467c400d83fa1c7c0a180d302463614058800d190e0da465980b5003e047a006c71f001a370406981231b0a0a7c204806d016208dc0a181fd06ba4ec40238d7300821d24082802f0c9e148c29491db1ab642740e182150fba07fc9908ddd0a96374421184211bae375409b82030e110da638f800d1b82034c0918d85053e10240a181fd276235cc020802f017a049426b8dd7026e0da214fc0b1046e453a058c5250a4e01cc06a80e101b232cc6ea8c87016211344b24123824602ec06380c11a51048e6b98217001a37040a181fd008200bc091829f07de1c2409b87eb1bad0fbe20490871bba08ec8a7429f801a37040fe8d73008200bc2918525053e1c24204908725da))) (q (q (ReplayFast.packedGroup 6 0xf247b143e787de0f6470d80411e9e1e1c6cc83e71e8e3dc41e38953124214b410384b71ec50fbe1ec8e1b011e01047a787870bbe17841f38f7107de10841038f6b078e24821f7c08f0bc2177c01e8e6d0f0e12dc7b183ef1ed6035c23543ef8f0e01047a7808f0bbe17841f38f7107b2386c1e3844112410f9e11784250aa6163a1ecc03d240a39b2103c421083e3dac2208f6281a34dbc7b1408f807a39b404780d71ed6034470d80d51ea601c40208f4f0f0e081c861820f1b8a07342aa85531e8e09ec7b8861b04b60f1c4334207807a39b4047807100e601047a787871a16081c01e91511cd9081e103820b2166024405c408f807a39b40208f4f0f0e342c04743c7878e18147a9408f816a008c010808f012242cca008400878f17fc01e8e6d01aa1e1c30084a51ed50da691b920725cd0d264fc8345875e2772158d14508090a7e1708f16853b1a14a36427584ea415c226905284eb114422790508403293c3768a4c81a708040c0820102de08040ed864d0c9e040c069827502f6080213ac30b1a1d034e01a85290a4e034a100c20104ea144c06380bd019232ec74a8d8a84eb080406481db0c82193413a84bf097a0a6c2858d4084eb08040ed8275053a0ac414f851719d90ac628b8d44853f031c0ed805300ae002429185250a2e34bc69e8129139e0f1c2498c6907ee2e7c615878f07b61f1c265429d840202f406481db1a82340465d850b1be202ec0d090a71a4109d62928527080d08066398201017606840d58c75214e31b2100c1db18ee142c64741db83b6031405f8c6d210a322a0edc2012212076a100c52904ea149493f80bf2212080465f829b196e002413a8129198e14a429191db194a14b432085250c72329c2a5829d0d72313214ec1290d4a331a100c0bf22120a6c65b800904ea04a466385290a46476c652852d006a02ec292842d0402325c14e8ca70a962544899940b195a0c245684201885a002405f9109053632dc1e382750252331c294852323b63294296803500ae02ec3208525008e0514899807b195a08ac653854b17ce0804235850d1bb21e4c661816909f60fda100c1c300ae01543a587430fb60804970833f0ad50a760248c492266502a14dc5250a4e2f92094c42f025109d664e920504e90a268e19306824707fc091929e81d303a49044285844a08741118d63256e369a141c5230a4a159c2b28950811b011c04642758196031463f421f827604b468241ff808601046ba41fd827236820edc0cd25a905e66fd92dd1bd5051e2928a7f028e258c2b38a8682eb08ec85a416d8c024a1a0a3c525151a29fa094c5230a4a04a20a0c40f268d04a630a904c82470c84609400987ce0022083c46f091103b630e858a815716dc29185af0a4a162c62c861c801b379c006848f092233f2006cde3092a3412004c00919b605ac0bb8d1f1a72003409d8dd70a0e02aa006c00919b605dc69c8181190e05ac68f81831b560034075d2c51b5e1cdc06281ba81cf190432680e5808e012c25f40d3808a463a058cae716120fd457e408d81e2439a006c25504be09746ad89451b090026004800d1b360414111821f1b0a35bc6ad4009811a37540068d9b026a002467c80e701a6321c07281070e4e02c43a080cf024636146b9940b189103960068d9b0a4614a416a82e105be356c6d5827503e1034e0048cf901ce00fc0468dd5001a366c09a8105005e148c29480c90162041c16a82e11ab635bc94a81f11b0a377496682550c0a3fba058c0e7007e37540068d9b026a00bc29285270e421c9c395870f08124b342068dd10806122c08c83010612117c6b94009811a37540068d9b026a00bc02380b101a61c9c07580ed196600f4384873f0252356c17092e7020e347c072800903ae0504643825f02e236aa0a0c5290a4e00d43154129811a375407580b1001a366c09a80ed1966034c39381050c9e18e409482d505f2041c07481711a3d04a600681051ade361401e8d9b026a00bc2918529217a4a540f88d731bba095414e40ed811a375407580d30e4e02c4023800d1b3604d401785230a5203b46c281291ab600e496b8d1f01d2041c16a82df217a4a540f88dab1ae6377412a82750692321c6d780808253034c39380ed1b0a02346ea80eb0162011c0068d9b026a00bc17092e7020e347c001800925ae1c2401a873f190e096c0eb40ed801a366c0828d6f1ab64b9c8588d1e81d702ec06180c91a51034e0468dd50e82034c06781231b0a273c6b940d3811a3754058800d1b3604d4017870f008235cc06980791b11034e017808d1baa02c40068d9b026a1c3c0218bb11ba102c62048419081a365c6eb408d801a366c09a8105005e193c292863901a6023468f80e901620b5417d81071ade1c9c3948d850eb61dd40758cb3007a0304387840923f60d34180869d212a35cc0ce828519f233448438ddc81d7035c0468d1f01d200346cd80b105aa0414327863905f6034c29291fb060242546b980eb1a720a046a640eb811a347c074800d1b3602c416a81050c9e18e417d8135020e1c8c39b8d6f1afa3612058c08d1a3e02c469c818b210a32ca058c00d1b3604d429285290162050493f8d72816303ac6ad808d1a3e03a40068d9b026a02c408387270e3236140768c8704b60202076cd8501d6356c0468d1f01d200346cd81350162) (ReplayFast.packedGroup 6 0x1aea01cc5dd0afe4d3201bc011008e1f2a01ac661218a30d200bc5770c2d00562d685bd04fd004600b801110e622fc00a84e905660b0c01b83a51159005601a8901002a0ea4487806b00d200d41b186950022035c1c68017117e21cc12289070076197c2e886d5104243e481f8dd911ce13b43974037806a004406b838d002e22fc4398245120e00ec32f85d106dd00d601d801700220ea43f6805d006a243c43988ad0d120aec1d2803706764ddc47a85fd226900de02e887300221fb445683a505760914483803b0cbe174401b803905ea0e341b7403580221fb400b83a9121e00d447d405d802e22fa01dc017117e004401d805d22b223ba02ec011007200ec02e922511dd0176425805d11de24042ee801480bb241c1c980110fda005c0078039007623bc2a285dd0ae60a3447d40358776192200bc011001e327a008c01111a1005647d86f3120d004e33182668023235c439801710960174033801300d6005c155806d08d6005400880b5047e451414f80af00690b962289020806b00d401c8e0b1d4a096c75a429f8bb610dc449801308b625ac4ad86c50cc60e549d786d480bb005c02e80151126004c22d896b10ca198c1ca85031276527c4a4405d89da02bc033801300d6005c15585f7086e01b42358011016a224c01b8035007200ec7688e0b1d4a394475a84550886096c17182e50f3e469443540178bee10dc033806d002611ac00880b5112600dc01a80390076005c0578ed11c163a94728844305c60b841728ebf00ba13b422a879f0e021b54483405d802a0a7c34a805d0dc50a7e034806b06b901762d6843e802f005c009845b12d6175c449866300ba231c15b826787224fca00bc45b002617dc00a83a3015e448c00b895b09da140c49d894907ea41e200bc06700da004c2358015002202d401a801700761d742008275088238342258e0880bb019c009806b055e0e749ee40158752243a009c8930752243c035806900ba0d940338013002a00e401d806d120e1b1433188731202099c2ae829f11de177424a854711ba082c47a86350c7a0db42a188ac86db19dc01b803b056a0cfca3681fb200a1204780429f9202099c035806d0a56164414f88bf0d2217ec00a801700da204436c429f8d2217444398391048a509c8704267892223bc2e883ff053e22fc13394270bbe4d5c425429f892223bc1ff85fb00d2004c00a806b053e23d42e1855721860ee46c882cb26520cca14fc873002a01ac2a4820b06da0a7a1ffc873002a01ac3488695041623d414fc8ad067e18da133c8730bf61b3414f86910d2a23d445683a504cd0a7e2fd86cd002e01b4a13826711ea0ffc2ab426790e61e14122849111de00dc01c85f10ac24a2c689884b0ba2147c362877d01061fdc2988435053e171413393aa892300e401d849086db1a541dc836c8a870cd4a42812080bb241c01d81f711de234402e85df00d2019c035806d0a86237231bc1fb0c6d0ffea4283fe8db352141ff926e851b21cc4258299051910fe0338035007201ac2de85fb087d0a3643988f5117e22b4122828c8c970b2c19c429f853e40cc1718f108c5707ec388427584ea3b44769844b1d9d163e27685071b0e1ae43ea855d174915ae22d896887530ea44834555801e420214fc2dd053d0ea637783a8887f0abc13d43a9875201a4033806b00da2372131c3950bae147c0ea843f20e245dc414820904c61fda21fc78d104e45da131c43f04c5154e2fc92628a97198427a81b0892b177424a43a9a6be0ea4456854b0dda24022a5c7ed112600ec0fb805d11de177c4688543896e212a287c3ad0f09125601c803b291d0ea61d4806900ce00ec035806d0dda12544a4889f129607dc02e89430bbe246425b8858892b0ea43408495056a21b4a258898892b11c437683a90d021984363803b092a21b445388a90bea07dc02e88a30b8e177c28f8899108e10e411f924c892b11c437686810cc2143c2a1849511060ecca168928892b45dc238806b002a0c0486186810cc21b1c01b803b03ee01742e385df0daa213c422849510ba0f6c1d981fb26b60b7c78245438d02221c1d9942d1259143e03580150602430c34086c7104e465c8ba841f09ea24a4496803b03ee1c744a743a987521bb42878900875319842a1935f00ba171c2ef83a91095150ea3c89008a6b0ad420f451d8cc2175c8628d86896f0f6c25b450f913622fa1d4c3a90726223225bd177109a41c2259c6651881128e34585750d711256432871d10c112462ee8542891f13c43104489807e42e2230c5dd0a8d107e28f8da8883309747fb4411834a06747a144039d36068472d40d781ae52421fbcfab05c63f0a1f7cf7923963cea1f3c37109c90f6609c8f0e87930fd486743c78cca4242103d0bb071e1d3206bc00f058650d2068c049008e19443218338813b02742268460811f023c3c380d70bba03441038f6b00823d3c1f7808f01ae17746cc8f4707b2386c2208851123a096c2968f530c223dc2103c0411e9e0fbc04780d70bba36647a383d91c361e1c21086130c1e12dc7a98f711ec6096c296885e81af00f47368787040e3dac06b84a4840f0f6470d878707ce3dc41e38921040e0f221f3c3e707de0f6470d808f007a39b40208f4f045e14d429b8f631e8e1104428825b1ea6035415543c987b2386c3c389210882)) (q (ReplayFast.packedGroup 6 0x385c2268e00800f350c241800700160f72436d3df0ca513360fd84fd07ea133229fc47321ca5292174c66b0a7d037e0a680df05d11b6e23984f309c9165627c86ed0cc214744a889530e0620ac41b86d50e9621742ca86db21ba19cc4ad886d16ea2d4c4268b6892b71bbc4ad8bed16aa2dac269914892b72c9c58e884d1641254e27c8471272a138a4a8c4f90a3a1d9e1db89e4899b02bc2fb911122821d9c2d491ea892704c424984cc8fcf01143f3494f883a089c3559324929707240f54949826e04ec09e8eee928700bc95e442f81c21854217846a928314d44cd44118316104249dce771ee6064478f4253804a007c129436188de1a1c8c0420da66e0d820e7c1cf041924b67c88eeb05c23e1a494c6810cfa19fc56549219f2a3e5c2208e1c923b035403d49199232384c0668e0e923303240628ef48a7714ec0f9490f808e012419741198e5a0462483c4a10669106615a829c84b3406c20c825904be38c220cc4191c5924068218f150906411a47dc25f0a5a266a47ac8f50c0e180c7d248f59f1618047c748f18d1a50ac35c48ef876a0edc4e0430f8d020c3a473c55d0675239679781911d0d105e296841723c5236e54982b5146d235e8fe8d991145234616381ec919f1d0c3e948c7817202dc0108071218522fe00783530d7522ce1dc8336915b1a0c0fd855091530ee432448a7a48e1f52452c029004a11ea451c2c306a60bea44fcf1505c23ff244dc3db211a471244cc23504760bea449c3a3236e268a446c3eb0aa5221e12c82dd12e5220e2f685e7144d16762d0859d28910f76984844107b921ce592829913c921be27c84e490db1bbc5b9486b8a4619ac329481f871e207c7e8486785860bda432c3ad2399218611882f690bf1a2c2b9866b0d7521762f6908e90b34dbc97493ef09711a6611493fa8b87022c0534205840a15e434c4399847208ac2e141e987324e1c12582c5220217840f4816704fd2146364949c909f15fc30b4789920a23943c488ce909b1a342698cf48f131e2446d484b8d121af2424d0cb0da9211e23482a50c3d211633586b8901313fc08b90f71011210634286d8904703d49d44813856a45e219dc33b0d7d202e2ae8636901313fc84547ed8cca4b6a3f5c4730cfe50b23dbc02d00664f523c4c66108e21e243db8799005a00cc2eb91be8f9f2b6c1c88a3c80bb050c02e4081818e085c3e78080811b1a0c1fa85ef09de10ec2398e9f08a50046008808c8fcf004489d47dd80224cca246c01109191f6e0088dce8f97004499047c7802252ba29fc0110a7d1f0e00894168f53004481d479f802244e2164c01105911e6e00891328f2700448cd47918022477a3c7c0111a8d094600882508f1b00444204787802234fa3bdc01121d51dd600888a48ee70044459476d8022202a3b4c01121cd1d8e00890aa8ebb0044852402b802200aa03dc01100f51d6e2fa87008eb3191435e474d812a10f23a5c65f1e051c4636694368d471c4487492ee8c874214221420f841e458411786be849f190c0fa824e8c871d345918301271617f4321848b0ab64c3c9f646678a3e199c15a87e8849f1d3459183b109e6045c321846d0c761a1c127941b07d6126c35d87c506761dac189424f8e9a2c8c1d884f30d92045c321857316421a8c56d824f22220ad451e874b1631093e28f85fd0c8611b434383010ec61da43e1849b07d649bc594865f0fd20ad41278a3c8e9b1a1c0fd855116311d2e4f284f3022e1a1c18080af07c60fac1fa8b230bfa093c93746a3874e0aec08b846d0d0e055c27988130ec61ef41888561067613149968b270d46169c272424f963e451412785031639093e008824f11aa00a401082c9001e427c2369145224613b41d18b19272a02bc08b92df0df51d262fe820a8b2f1b142cb47478bde4e7a3a1c6c91f9d1d061d8919c84c71b141314013856e004a0a0c04302811cbe16291a68e572fb45fd472989de41e2393c6c513b10dde33f83768e430eac47842438756090a38fc13903751c663308a1a8e17166c5814497804a125a380c67f10111bfe28194828dd7198ca2e41b18cc206c236cc661292d01ae22d806a868b0edc1a242078482081a0b6c45902d915662dd85588a5f17d429746718cca318a31bc5ef172d1586279916a8a67174c2994557801e426a2a6c69321e11516007941c8a87003c8ae4531801e454a274c00f24890bde00782f685fb003c17e42f9801e0be225ac00f0ce1023e01f808e895f003c908449587561dea248c68522351206007939088bb003c84c44518d8a5022221c3b728c910fe2ee936288032a0400443ff8b9a4d12104c44104110f8e239849b23461e8c3e040ad886e1174056845487533d9c2268f6a874b065c0c98e6c871f361c3f38f3c86d3070c1b442fb801e0bea1b7c143095e483408f8125096a48ca1b6c57919b90d7612e808085d3004498242cd9a4649aa155c54d07c6114a14fc0110c861ae4996823b22950a3619782cd0665099e32b82618cc6208a104c0c5260d03a6209841b20a9035e017802d1c1d01b61a9800f05960c5417d83991b3101ae21b85e908a501a61c78241056e075433385d51052209c410808304121d7c81f907104c24cbca6b82e906ea105c111813501d1019e0a191a1001e0d7202ec31d05fe478400791a08077004403d91330472) (ReplayFast.packedGroup 6 0x6947f6414f8a0e020435985150a26053c65288051931053e47a8c41031e40aa040c507214216dc2d69145080a464434486cd0bfe14540c384db0f12144c04082a9007609ac5d58e95073a02ec0a786b712b5053e1dd8e95025e17fc35d812b209a151c43683250806104457e93691b361034654803104323e12040c5150a26141c85085b701021adc5d58ca4810314542898507228a1e240c390a10b6e16f42d6840523221a2436685ff0d762eac095814f1a8e0de468090a10b7a16b412a827b046a1d2465b8cd11fb2389c7db80811ef9351e2838d4686f3377405b893a829f21b48fc8379029d377e35b914727de0c5c65a495b88062bf4300895a9bbb038ca6780b900424e7201dc4dd09b600ea6a3c60719bb33749e74a8b9516351a6edcb4b0de62d226ebc5ff1ac9375670c81911c150dfe36f837e9b572d947e88b6e92a3002465489510816377a4b5c24512d513361d884cc9b5331b47f2844d1fd136467d28e89089a3e822cbc6610b2d2a2e6c88f0705ba3bea185c30b15152bf66d58da903162bf26d4ce83031239a264fcda9193d37463008607203e40946e08eb89b53180c0ce8f6c807700ec03182ae8dc31b842e24cfd81b200ea652cc4111ea062467e8607194933f66208cb70c0636a2645cd75016d286e645860314351dde3bb8cfd031606247324dc18882027264ccc4111ea062c6e74b0391ea062c64c493b92762c0a6d4cda911e92c0e6d58dc1160524ee303893a9b9f3ad43018eda9b8337040c581890c0e39a249dc93b1b8337040c581891cb93706746819d1e69035606a803a9b573cfc74b819d1ef936a60c48f6c8afb15f403d416da50e05b43018d8a9883428c6204da1946a290451787b9149935ae5498d6b1cdd366e7cf81951e51365e1dd8d9311460b0c0f192849b270e6c1dd88a3058633ca46bc8d707410b961728eb491a30be446882f48207193c326810285930b2417c46778cf219dc5a94d919a8e0b8c16f8ff29b13333c9544d85855e159a097c03f025d35ae0ca8ede80f301e46b54d7d80ca018426f4d7580e601bc26f4d738862164c6b5c07509bd359690c91c109bd1d260e3874899bb33740ca81891f192eae0a28baa9ab708e448e4d59a04e3ad40d58f509aa316bc2e0827e84e709a413985c4989b16bc2e0827c97571b3409091670d2a48ca2b3c5ad2885108e2b38565175504ae626812a880b108c2024d4d8d9a4fb4a0d8fe121650bce97982f302b9254e1d389529a8f3fd480a82e11e11327e7c58c9f1d69350e1ca897e861b3d5c816830d200134fe4f38299132534e61c88ae6811b2da45a88b33011a2d7268fc19903163e8a1fbc3f71dda3bbc16e8ef0935f26bc68f8f1305c23fea4d7cd1f05be0b7477f45cf8b96173c4d74c5798ae4eec6274cf999f23bd2694cae716162bfc0468b0c9a3f3fe478682e3205d344e0218041007a3ab2634c02118d133560178033005a3842643d27924263352565cc871a2504be0218aca825704ac770812f1ddd3406021803f1ec92ed66808bb516d9321e0658c869a27321c06780c71c4d342e21e8d0580464f6a1bfc37f0ca521ce439899092b7256c0c4818f1ee1256e79881951f5123ee004827718fe36046c988fb1aa103a620680e887df256c1f74c69804a05723b4cc691d2d040e08187689a03159c9554cd199a206240c78f6a99fb39fc0c88f2699f33edc7e38f7d06d23ec2674c1991cb13386066841b195133467d181951e55254601980cd19a10fbe1f789511ce206a478e4cdd9e3e063c7a941938312064c0ca8f9a99b73d640c78f20989b04cc6264cd58a52194a668c4131951331e523855f14911d86020876099870124115807a87ef0fdc16f82e11f5909ae13582a8997f09c41544cbb88e64a5a65bcfbd1f1606247a843dd9d160f7479943d992920f62659cf2d03263e62095c135026604ac79b491d808a2472655c2f3014d329e71386011c55256e4a8895b032e064c72c4ca58c023d5264fc19d1ea13276118823705e9326675a86011d71325e2749492991738cc3008e2e990f321c06280cd1c5d321e71080c91f79319e6438c971915318e6338c62992f03240618e049917389c05e8e96990f031406680bf1c1531ce7c186011ef931b674b86011d3922fe34788be98d33cfc0d58fe698cf06440ca8eb698c739740cc8f5298ab2a3472181951ca9313609c812d1dc531067de86011f8130ae7468f3503563efa60ac90b0dde244a5fdcae715ba20645704be7837a06fc03d4bb196b22cec5bb863716c91bc62ff86f0974b26644cb899d0c6e264a5cfc9ed13d627c431b89e6972f268414c89f496133bd477281911ca11bc69cd8bed0de22e02543c133150d2c0e7418afd83223caa565c03d1ccd2b1e00f80a6952706640c88f70951b06640c88ee8950f04dc0958f40950304b409d8ee694ff23dc2b28902946f2d642778b3a944f1bbc5764a1b8c0e38fa4ecc34b13f117862f089c18cd641fa1f4c53d07d125f613693d292f70b7c1cb4031827200c23e1c2cb0f85202633f880892f30edc1da89d28d2f1a5c25f496b88724f9a4b2ce911eee067479c495b9e4a3de40c88e7c92a70ec44ee495192a2068c0c6819f1cb525461f7818b0312398a208c403082206240c78e6c88072544208840292a339c478e81ab1f010f760d58fb88017))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c97841e38a6e078ca26428d8d1e0a32533c00f2485197e330865f0cc6299a472c5d911c923be1ca88ee98ab2654620c99b07b6264261cc2c306a643643478cf2985726541c98ade92b70d6c4ad4c258f961ae25f9c58906b21afa20bc221082d0926124802a81b7036c2e14be1948a0e544cc4bdb8d1e33d25eace9b03523d0a5dccb7b15560cfc5254bb38bf22eca4bac2e104b625d25d9cb09195d2ebe2db85af0156185a5d2c5fb27312e8e0a8910c971f3c8473c81911ee92e2e06580c51c612c26218842d0c3d2c0e54f833f147d2a4e5a38b6b07b62c92540c0d50fce187250dc471200d284e15182a500f516ee29591e28b6716cc2dd861c93f717b433e90c893c30ebc57649d98afe32d24e0cb8b07b62f6a4bdcba307b630e24adc35900f517862b985e0901b20341d689f2836317440d8493b8756004a432d07710c923d63a5875710b923962e8899a901b0edc4f04069905201a4406483f8ba2004a1b4cc8118ea31c463d836918f9035602280d49047069474947ed869643d44ec47a98f523a040c88f288f53062c0c48e668807104420188e5032a33a21a3c157068d0d261a48d4b1a22069c69b409d881a02723b4cf5d27891d1e364874681eb458407a43d982660f62208c1530821124e3649418881f103c249474989ee518a302c0dd24b115463418550848713dc12144978736125a2a3c133150110a6114874888470e6c3d443798d8e20fa155c5ef05550276064809c86930d240c7819b1a390d266e6818d1a4d0c961a4834507562bba144c0c9051103a621180e885d72fcc17584f509e22f52175cbe109f63092163d273225e0cc213dc27b019a032c813427b9f7e033c7f34213a6f60f0a0a7c0cd017e3b6207ec0bf018a381a07acdc504220b1c17b40e997662eba040cb290de62c9a01dc03b1bae00ec040814b26b217fc28391451ae603a40b592f9194903a601d8081029617fc28391451ae64d640af92f923a2053a01dc5070bfe020497c80e901ea059c01d40f58a0e03a42ff808125f242842db86cd030616f42d682a904fe03d498f922a81eb4284118874924320aa42db86890d9a060c0b585bd228a0bac41191e70d7503a604081810a0e42842de85ad0102060c13e85130102141c85085b70d9a1a240bb818302d64be42de85ad228a329435b86b301ea208c87e9493192e0b0c86c847b066a00a46e18d98810317fc0748d650bfe141c8a2808108520de40748d7325d64814289860481d3020421481450a0e0de42a38121004e4dc407d80fd004a4bac90285ff0a26451420286cd0d3a1a24850886b0b6e48ec13d800f0d6a459c180832b0c0a03640c291db055e084c689876901d226bc954905881d33bf407487ed019a0c946db8f928fdb0fdc6d48a3e8c0b310447a8c991606181419247698c0226bc6634547866e459a214c5ff0102144c28384291d2a03640b7837912b608e4157403b89ba036415482af04e208dc01d442986f20204289920502de24ea204c4f709e62cba1eec237055d0de60bd808080771a2485084db007616f466182eb8c7a0cd41c4949284d735ac7a2408184d602046eb426b8a2609ac0408c8a84d7145456580810a0e45142ff840504d6051497593731ae6137c50d84091ba23262135c507228a02042ff8d730a0e14541bc424f8d2a0eea0a7c8f5029e327c6e740818d1202040078507214216dc366826b062a0f74a4985bd058a0e2407f85550a620d6435b85ad05d6093c8cc802908f5093e1ee86b70a0e42842d686cd0d1216dc04082eb001e09ac18a94930b7a0b141c493930aaa074c298835904f60b542ff825504fa361414a92191426151c05d824f0ed22c246ea81332631093e85085ad138246441d19145049e10a4300897b15262e7c5998b3517722a7a214cb8d156627ec5c387ed171d093e8a2845b0c022e7c58f8a9d049e2c72175c6b70852451c9f782eb269925ee65384411fbd0f76283808104d60c542a183bb232109ae3448507214216dc040800f04f609aa1a3c47107cd09ee366814525f909ae0408507073646441358353077509ae0408507001e1a2435d843107360e7c00790a10b6e16b48c88689228a325c6c98d97228e49b2040c5072322020413590b10bfe144c85085ad0b7a151c63392eb0b6e451420286890d3a1b34154825502e209fc118827b0e9225eca498c69060207bc33589c101fe1adc0ae812b00fa4da41ee81bb1eba1cdc39c8daf2206026c1a382df174925ee28390a10b7a09ac2ff82a90b5a02048a2840523224bac8e0817104fe08c43a486cd0d1216dc13d82552162144c2a38c6706ce22cc87d812b26d20f740dd87370f063d744bd8c5487bb319c0978fd9278a38549df82df128608641ee4bab887200d25d2ca8d1bfd09ee8fc827a8a8f037415782a902c64872135c5470aba09ac283808125d642842de85ad228a05c413e90d3174a2e7c14c886d98c630aa2a3c26b0a0e020497590d30a260de6620814f1ab2373c3018a9284f710a49f7866b1bbe1aea135c1650101053e300860720563d540d58eb88103141c8a284052322020433586b50d664fbc28a814f09b6061c2ff8a13055209541ce826b1d2a0eec13d8afd065633e468f8e83031e3b6213dcc6701d209ec30083251f3a3e847448dc11c3d0c960c7818b1dbd09ee639860118da) (ReplayFast.packedGroup 6 0x320c0038cd6923316dc2e085af091a018407392890c3a141499e90fa8f1b1e34681480d8c9e0bf42e085af04f247d23c6c16f0d3a0bbc3e6864f0a4614a43c691db05fa03642e0838923ea028c406804710870114185480d847616dc081880d05fe4e0c0b4480d8476002432085230b5e18e40818cb905fe48bc66c83af144e2a4a3e6c0091b6a335c9578d188f1b1704177864f071216dc3c68d5308be0eec9c1470f8b561a7400480330e1e32a43e68d4507b2133a37ac6f500111e362db851b0f1a05a42819383240a4794185478d8b5e193c17785c104f20bf48f9878c8deb32dc37a8d8c8f1b08ec2db85af0c3a1704177864f0712146c18582ff1019089669682191a61087e10f822483fb33c40fe8d4486af105434e80091a8a35041ab8cca882b002420984151bd916ae96492d08b0b1a7400481db123235146a08357800e31da177c18305dd0d2e1de834b19b10bbe2d781710c72190435e82ef0a361ae411d85b706ae467c1ad839f07361f44941891d06164984281845f8776117a1abc5af02e218e432086bd05de1ae42db85c10c9e1614941835727060e2c22f43578476193c17f830b23b2356c87f83570775161632086390d721af411d8d4e88bf0c9466c43d980120f5442142ef8c72190435e878d233e0bbc1768171073e06141cd86410c721ae422f86bd0a4614942db85af0c3a441c2c281230a3613b468d8503270649841d183d90b56375c5a545ab9596002401983d50a4624c46208cb712a216aa6ebcb41132a22ac56f4dc7980a2f2c608863717f9346e0b483bf101b375c4068cd88f1b18e432086bd0d7216dc2d7861d0476146c0c2878d1bb9336634e80091b8e33649578d1a9bbb190431c86b90d7a49ec93e83a1232a05a41508dd78c82148c31c86ef16de2d2c5b2858f165135e611a82f69ac719042db86390d724a44a684cf1827a04ec6984caf9a9232bc6924c138b2a2cc2112cd45026233b201fc041007e33c210ed2b3044a08746098d531ac535766bc82151ab9353ea6882ae996f087410b8d4e98d709b492c4b8f8b6e16bc5c78618972f0194031882e971f31ac30e49498bf62522197c699065d2c5630594bc839b16d40e682108dc30c7c1df43818d9e0e043704a87971e2a1c747819d1e6d2a1e0c581891cbd0cce65b83328dd70ad4375498f9e46064473d49498c3e48a430e440b881610546f148f18d360cd2400c121024a009407d925a853f1a3425d84a9097a012c478829e87bf104c1ef84648de3374451e430d9702293c19f8aae86134e6c5f686f0860b0c141868f5b061240221b6d32b0eba1afa108c21121850c1e2da898e84230db41084305861a0c1c1828f488f2344ac40082108a8f12f425486510f250f662a383d88afb2e5c5bd44d98976012c3c844a98c6a18ec25e449f93a252244fa444f8952127a1ecca87162a04c4770413587b2252409a8fc88273113c2258eb2826b04d409c8ef689af136426b807a8af715ec2be4dd5808200f475543b3876626926e8cb27067e2a72581cb031671243e031806106ca243a1e4c6830791233e467837a9b9f35cc5c24dcda7022d82427c5dd109d37162398471167d36a65208b49067e2a825e9cb3108b62c7a4bfcda913c90ece4bf83b312d90a6614c89e889e3371427a84f117a537165ef84fb1845370e6e084f509e22cba6e0d477166136de0a992309b532cac1d98a9c9107220c4948b591b5213c48364da996fa2abc5b78b7726ea27da6cdc6ed1341365e29085f110a1364e5228aa5067e2d8a29ac6870a6936165b086f316c508361fa820c8c5308fc21d86c91b0a18a4316906b28e9361621d86c9209650b43ea86271be535ce4fb83b3155d35ae2eb899096032cfc5808b569acb2a945a087b916c52a6614c89ea93c71a0c1fa84ef294a14fc3ea84c72232278c3158a989ab310ec21c8af08e63147c3984c578cfe13c4864466f986619bc5fe4c5398ae314a4adc00f12b5351e58d87b91539256e4ad86bc9a6f1bbc5aa4d278dda2d8a68fd4b5104134763768aea9a271bb45934d118dda2ce2684c9f91a031bb44fa46f18de22df267cc6610cc62902679c6ef16c10f3e1e7874c99d311cc33c84ef07ea412c29f87d522321a9440c4cd1a07a2172663c43b21ae52923a1c833106250bc3a14cb7a74e0ce2155c3f505550dde15b837691cf239c9dc4c9988de48525d9c4411c1921965d9861c901f0eb4432880e913f227c81844178266105a645c02925f531b66368c991fad30ae0d08f79035a3c7258ac547150e3bda080c10127c12a0e5da8b6b162a2dea53ccb5915c20e445214a6998562d2a0cfcc8b1efe3f540cf8f408593150c68282c885e30bc41b24583864a32da2c0c5830b0201ea0e4c1c9298929665418a7914d20e3c52c4cc38c26183499847159fd60634827435d84ba1c541ae4c6d993231b265bcecd1f3606747b04a658aea299265ac68f14cd32ce16182f8995f06246844ca7808200f47584839994e063441c4ca79f36065c7434c999932064c797819b1e4906860d081a71e75329616a83f712fa09b4010935c993f03ec1938126817f031405f8e02993306340c48f60992f062c0c48e608b87036413985c299173d7c6594c7b951a395263ac0c5017e3832639cecd1ec206447eb4c6d9f02067c7a14c639d4e3d1c0c88fb28a6f)) (q (ReplayFast.packedGroup 6 0x1cb40dd8d45199634f490b8cec81db042c0768c7100fe324a0a3c5ab0c821494294852707821414167848b005601f407687370f9206ec6a283d9099503b66d7810b013631c206ac0070b6e148c2d7852501d902ae2e085af04fa193c291852901560be40f891f501a902ae2e085af04fa16dc02d861b05de2034067405b800e193c29185290fc60bf4952403180120f540ed805b0fca00c46cf403381d205c408194c70b56105400385b70c9e148c2d785250a3613b410d82fb0066185c94d814716f62ed49454033a98e001c055823900e60a9c00380ab084a07fc29285230b1600240198255254e0da474a8c67013e1c5c6d7870d0e6e085438f8d17031632b210dc0070c8216dc2d782370436185c18486e523c24ae4185421b846e001c05592a500e631e2081c185030205bc0814147800e148c292858b2536051c52c416d801200cc0ed8ca882071234003864f0a4614a407491db05fa040c0b691f5221a36d43e686a91b29040e32785230a52476c17e80070012028c08194131b1105b60038077175e1632074c007001216dc29185af0a4a18742c584ce819f001c00483d50a4614946b880cf1b7a03a45d6405b80b608540dd873b0f1611946ae405b801200cc02d8ca90f5e11946a04097800e0c22008c5bf0b82004474a8096813b001c2db85230b5e149430e858b02da50ea003c25b013a001c073804b008e142c006c00d08bd001e04e821b0a32001a10dc007013a190431c821b0d71001e003825b8a2a0272003c6410c72001c35e40d58c9e0be4969800907aa360466b8d55190635c44ba8d94800f190431c86b90476027400387db0b0e52b406a85b70a1642840b4816502ee12340bd92d3233e0d2a003c6410c721ae411d80d50b5e02742e0864f0a4614a40bb848d02f6001c13e81ed05fa47d210dc0df0d7903560be809c819f00246aa852d1b7902d605a8227043635a205acda7043235fa04ec0cf0a46035432086390d760274030805f047202d421880091812237204ec0cf0c8218e406a86bb047204a405a8431190a0bb42d785b70c9e149429384d309ba447c540913f142633f417b809d091a47d206ac0b50a2602d435b85b70b5e185c29180d50a4a0d4c004864109a636fc0b48a930dde373c4418b64843b036465540d5816a144c06a80b50d6e087406740d5819e0bb49008d5101b205bc05a80cf046e0544320863909b6141c06a8037080508762d785b70c2e0aa2091c0090a463152067c123043a02d417684d30b5e16dc30c864102d6141c2898dbf019e05b40b484f1030236e46c78d25191e0a141ae421d816a0bb409186b70012170432785230b5e14a40b58389030209f43f182f723ea35546c08c8304b63152091c0b50a2616140b686410c721aec2db85af0c3a02d400480330a4a149c26985071b7e447c0b4812309e217246f88d8f1bfa3524099821d19c1161617680b50012193c29186b705f216146c445c98b5e16dc30c8cd319ce339430184f0899f05b454942ed830602d428982ed0c8218e435d82ed016a133c2c2c5b70a4616bc2928d6f046a1874a0644cf85da02d432085b709a6141c6df825782d2193c17d80090a464aa46e1825685db02d428982ec882f110464842ed816a1adc2db85af0c2e0bb434e86410a4a149c26985071b7e447c0b48123082e13c43778d6c882f00240198d491be237f46728d6103b6180420b40f38c9e01d411a82f701e507fe4e781fe85db00241ea86410c9a191c291863904660bb4643435786ae3492205c5c91bf5027e00492c3013e3482177c00907aa16bc29482332331033e0ed8d41019e34ba05ac6410c721af405a816b05dd02d617780b50c82148c29286390a1205bc0b886b911da04a411d910708d20a6c6148037001a102c22fc0090a46245c49983db126d102e32086390d7214a42918c4d0fc61f7440690a70ed10bbe32086390d7a02d417781490c82148c29286390d7223b411d910708d21e7c01b884285df190431c82ef0d790d5e0048df7255e3392177c0b50b6e1704177835321fa1424850845e85df02d434e86410a4616bc29285290c724a0435c88ed025208ec8838469053600dc091821f01a60c2c022882524ea1bd4387421f8816002205ac6410c7202d435e409d80120f546b88db1190632c404e8dac81e703cc08840b586ae05ac05a42098b82193c1c48da523ea161205ac2ef0e460d5c95b81490c82149429486390d7208ec05a8353021a49d48bf821f0c8218e435c85c10c9e0e246a884150d3a00242db85230b5e034c01f85850e72085426781bb0412310439e87d1100617fc94186f9123a0e4c46087868e73034c20a8708816b190431c86b9256e05246d28111003e02d2384c00900661c246548daf1a82343c98d8c768b0b161469940b5847635442db85af0616476430e94d101691c8e0c08356842b34ac10a8d2c899f1a740048033037632a439c8d57099e357c10a8d7a8413002401981bb19521cdc65b8daf18fe362c1048d148b0b34640c48cf686af0d5c681440f80120f546e58c0f17ed0d5e177878d06ae10542c285ab0d3a148c294823b0a36061c0dd87370e72355c48c92951aa61f8c16a835b1fe209546b1875d0216338c66f840f1991042e391800907aa483c45e810a9233001c32782fd1aa224648fa4007882a1a740048db51b62) (ReplayFast.packedGroup 6 0x102a30dd1c90b5608fc4c640918122105a30cc5ed18ad179e2f38ada8c13174c2ed899a8bcf351c59345c98f8e467c52345c595b6525454e85a51639170e5258a3f0ad6270a2e0cadd0b7e25a44ee45bf95ba116c57445b7856a45ea2d7c675239d16ae29085f10e25167e12291ad0c5e21422cec0af09fa50943548ec08b1b2afc5f481fb140d161655281fb13d9158e08b8aae834306842798c3287031a0c1554007800e0e022acc0070c1114fe0038b14889f001c2274539800e170a298c007198514a60038cb484e7001c13940db800e036a293c00714cd149600392fc8a47001c91a405d800e0172033c00700cd0dbe003836e859b001c166426f800e09ba278c0070e2113a600391a089b3001c9ec4093800e024a267c0072661132e00385308117001c04540ff800e03fa18bc007062d130e003926a8963001c25844b5800e48ca24ec00715f5123600384e88903001c92f445f800e48e2224c00720f902ce00380b2885b001c85f4425800e1272211c0072159105e00385c4882b001c32944138d1a256a207c5d90bae26c2205c5210c661d02200d10f006230f21f1c33f10250f6601890db10310dfe3658b3886d32dd48878aa886c32f4455d8bc310822be21aec11709360fd45738c5f0f7230421abc3f529750cee5a594311675087e2f3821e861f1dc40fd855d06760c3a1a5c11d09b10d1610b92a086232d7447a8b5e86172f145068bff1586475c4d942ef8cae198460e42ed8e86422a175c3f522410b3e21b83ff08b61e543ce845485370e44407428599a2259a141c5b50b7a185a132cc5f07ea30ca12dc64519e9095e59689e908862d32112c1d30aa907c66b681f0843f422c557421b8dde2d9a10cc631007d06860d08c46819f001c2ef90ad0ab2033c01480210879085600386cd06fd08465988add1156264a106caa3154a18dc55441f9965e2a7c5988b352902259a083c1170d0e0f6c28f84370bae1b14330846f0bde0fd4018803f0f821ef40fc80830f321e8c22887b30cce471479e8449015a041c8ab870b0ac604dc4a142098be60edc314420397022abca508aec83fb2ce42f989f516ae2c9c5a483b703fa43720ffc539096907f63ab91c683e330dc2798c4a83b72e8455c8b9314062edc52d82b5099907363a58b20839320c421c947a83771f4c3b28a9b08e633a45738ad70576513c08b83a70d420c420d1c4ed17ae2bfc56091631411068658b8c3315b2458c51641938d0608320bcca3103f629da0b6cb5b16ce259c595416998f64efa0a3c147278e06640ca8e6a828f3dbc7f541299d2a2bf2091c9e907622a82085ca99132d027e6368c2b013e13fc280819b12422e22081cc6d013e30ac0c98f2481ef066c61540f381e603dc0d3819b035e39c207bc0f310723e040d18e9a81e703cc07b88231ef103de0c781991cf903ce41c8fd681db18f43ac40e99696039e3778b4681ab2ca43778b248013104c00440d381ee0842067c0f70f2102d664f8480815750cc0e6409f831e068204ec2650391025e0078422812b167c2ce405b89de0f8a01fc683180500de04a8d0a806713bc29f403189fa0d82006c6651135002622080c9261236cc23240078012012c02380070c82193401884c31afa0032018c00700122e5c025804700ca148c2838509175e039c018845f02f20a0c20089568063039c0038b970096011c2918525127a25544ae896302f10046070842d0f35002600480110066038409485b70c82142437185130a2e001c04b846728b20a6c61481fd2536087c0ff82eb1a9237f46d1822702d9002600880090a26142461485b70c821b8c246803102d100260198011025216dc00485130a1230a423380e10c821b8c28b800702e200dc94d82eb06ad00de2db86410dc605a411b80371b8632ba019c5b70022190428486e302d2144c00385c10c9e16bc019803f08ce18645c7882f185208d402d80f304f20bdc1c48dc323ea36e202dc183006500fe2db86410a121b8c04b40338022142428980070b6e16bc00484670c322e3c4178c29046a16dc32086e304ad002628985b70c8214243718169000e2fb429285230b1600243958c530815004600886410b6e36fc2d78033000e343430b8096806700442d786410b6e36fc9138096802319042db85af0022142c0be8177037a06fc371848d01d2025c30b82390b6e190437181690c9a1d7425c803187820d14207401180b600cc0b58183020610540048031013a07f401f8255139e02d40088d4118ee34b406484410ec100460818033030605ac02d8031013a076c008403f8c9e251417b8208802307f420a80112816312405a803f0e11027600392b7029244346a8810d04061e1a018c415000e316421281ff013a07f400880d32816312438482250e1202ac00385250a46162c2ff8529037600c439b87e31b5e095404f40ab9902086463e409d800e316403992b71aa24f2202dc0330306040c06a805b256e027202dc5af0b6e186c2e0827d000e148c29288fb019e048c541825d192100ce0818033091a02ac00483d50c9e016c17c8d6f25a647d46678db51ae2335c2418a5480b7040c019848d030e02ac02d85b70b5e185c00380090a4614945498a830102105c6fa405b846e16ac20a800718b24a9402d851b00ee323421282d504aa0c048588c67028e140c8de80ed0e6e))) (q (q (ReplayFast.packedGroup 6 0x2d7c122858510362cc2187cb410cc22a94571911713310a5e107806b052e146c1b3870d09f20c3a1b3c51b08b20c2e3148b4c852f13b42848325052e177c933830b06ce11c435d84711b0e1c0c41b885d15ce1f5c554436789da0c3e56f89e91542055c29787d6861713b45a68505165621342ef92670872361c28e830b0faa0e342ae861708fe16f400793b528e62c4a185cd87071e1f546288a2528d62b5214bc509072e0c9414b830b08e21414426868d0d7613b46c3851d0e0613841088837001e17cc845885d0b1e2b42185c4ed061d0a5e19284ed081e0a5c282884d1656186c28e4297960e22ac4db425b963e266452284b716b9083e1b3829700d60f0c12d85f50786146c2338469041e0c2c5b386191b82213420986f50c87190c5984619a77a40442c28b5e86cf01ac14b836687671c441d9892908e250b459a8b2f0c321aea1d9cbf707662c6a388cb4d17b21bfa387c0590d1a50a433381430d7e4cac69185588dff18c459543678786096c1b385f589461c7431e80ab2325096ea0a825b0be90d9e28d83670dfe1c3627c847107864e5483487d50f321c344bf86ba8e1b116499c83d507b607dc4f7864316651bfe27c830e86cf146c22c83670c532cac4fc896916790d9e314830e844b2d9c5a08b1f16be26645ae93bd10ba12dc1888835148a0e340418b9102d608948e2429786ce1424276806b0bfe1bfc14b8397894615d438e800f0c3e0e5c35f429787861e24107829716cd1bfe1e1806b0bea213428246f98bb2175c4d54297a77a2a9447489ed16be266434081fb047e475c806900f1f6a331414b91868dcb4f5c87d46bb953a2f2458c46318a3a175c30dcd870faa1e644d286bb16e10ece6e28b4519a241ba1b3c50900d60d9c251857524ce1c74007861f0d7e177c1cbd3d726050d9e1e1850909da01ac34e8cef0a0a21342fa830f050a2cac4f28a9d164626448eb8b18850b0f0c1b385ff0a3a0a141c683970766186a2fac5df04960e74a0a91d501da072c0b7827e861f0c3c5cd863113f90c3e5a689e9076e0c3c5a243b391de0eca1cbd271172213240b58307298a1552142c51d0bae19841cb86e482472c6c1428b4d167e17d48398703106e048c86e4285942e27541da82848deb280450f896f096e2722185c30b180d186e33084390bae361c28e87d50e0620dc30d83970bea217486486270d021fdc11f89888c37361c381883708e21b9442e89d70b6e27321cbcd870faa1e6438187d3087211c437b883b0f060e5c4de86bb18a10e5e2d5861b047e0e5a372cd870faa1e6451289710d770f6ca2a93008c632ad45ca8b8723ae26a2187c5f50872148442e8835106620c488c876521da1c9c837830f1305098e11f8262861f18c41874285942e28441428a0a8c8f359457145cd93ba27443dc89f48b872abc5e48b3a875b0eb44f642cf826e504210fc66b0ae611fa035c06b16ca01ac10f82cf16c246546c2919f0b962b8c22ac9ed12762912167c06b16c201ac6c2821f00d61aec5a08b1f166217a421b845b13da02bc5528b4f09fa0b3c22a83db0f422d743df815500622d7a150cabd179e28145ee846f07624ee2035c21f00d62df459482a10c8e170c8ca8b051796055c65145c38fb244743ea8b990b9a46545828bcb142a17a42cf42a18b822eec60b8aab05421aec61742a189e6361c3e987bf17de00c462e82a1228917065a5864716510dfe1cd854280d7087c035837f0a06146c5a38459164a2cdc4b489f286ff01ac8b6837f232a2d1c2e0919f16f6125659286610bae2ba45aa8b3713e613cc33c84950c5e15a22e0cb250bae1702252cb47164a2deca308b5486ff2aac150914516aa360c5b98551166d01ae03591950b860dfc281851b228a153437f831d10961afc995866b299e12922e1c5c306fd171687c93ff1631170e8cf85c50b861f3c2e587191631170e8cf85cb0b8317042d485c28b8b193c3728b1a80d71aec035837f9bb60204379837f0ad627d2035c6f90dea19842e286890776448c03546f98dea1be42e58709224645141d184ed0e1711c49ca8b1d153a2c644f28117297602bc38c83eb0df60e346db936a8e132c7458c89e506ae2c8a37cc6f9228a05542768d870faa020c3cc94b7166615ac4f746f98d1201ae2048d870faa020c3cc87a3296e07e42b5806b13e20fd44f541f993ce07e4599855d10891bd658d86cb228a13b4372c4391b8a27a459684e308b64d82365caa113d22cfc59688ad16891aee2818693228a146ca4686679ef610845f290032851194e5798af113c62b9a1b0c4f309ee0d82205c2b508150a3e05787550f4645a4303828e8c9f13cc27b8bc28c83198423886c915ce190454b91c91475190631b940f14720ad454a421f843e19045b2464d876e27b2320c641043e33ca320c21f16cd106615a88e7083118e633d91ba8b53055c33082b707221b5401a88210b5250e210fc639043e0354320864d182e0a84515851b08b225a45f7464d81d2191e4fb856b1675190627c85d708721bbc0748d870faa1c0c5f68799105620dc8cf89f314960a841db91770a3621744cf845916e611141ea85e11525087e31c80d50c7213e431c80e91b0e1c0c41b8641043e2df2320c63901d2361c38188370dde2aac8c58b368c732cac5a68b7f13f218ce2b58b3c8c5313dc5e6440b8d0e) (ReplayFast.packedGroup 6 0x14741c6800b016100de323839b2726097c0a38b4f098e2d8a005c4710cc24e542f390690faa1f4c3cc87b526724fd41ed8b6d098e0232003c06b041e52140598099041e01ac28d80750bf65214005803702261b7c26583d303fe044c36f84cb07a60e6c05a82c52726198427686c50bf61b342ff81f90a56177430b861d000e105c29c855d27be4f5c094823d030e319c3bb93b1020a0434543847b078a0f7c2eb84391b0e286c38186a916ea16ac5cf4037877600da058c19f01622c020cfc5c307262a42058c6610d0e02c42d287bd1ab243ca01bc06b041e521403a851b0132002c2fd86cd0d8619140cf85df174a0e7c267825f07de05ac01b826f05f9067e2768645033d02c623885a5022e443c058849a833f08e42e385dd05220e340cf8b008523198428e86d504cf1714410419f833e097e8bf926105f1067e07a825f04ce187c148819f098e2ab2148c16b18d21f8c17e42679d2a076c63483ee84bf19842d2811712a6194c5738f4b28c2278c2c642398c3a133c9eb93b1024a0fbc0b8816b01260b22005c6610bf6191c1cd82c52726044c36f80b509960f4c00581ff8bbe108a005c1130dbe132c1e9846d0d8a17ec0fc85dd0016185c30e80070aba08e49eb8363154a2a1c08b830314320a7461041f9858a0e6c24b847b0052076c30f83070fc643f40b5855483b74f5ca6293b105ed002e36f84cb07a60e6c2fd86cd0bfe14ac2ee86170c3a001c29c921f27be2bf463381870eee043423d83c507be11040058b3082270e6c8a691a9099205ac18390170a85038e2ee85810c2d0266107806b0a3613b403a800f0bf6521436686890c921f1c425835b06de3094948809901671b2c5a04099801e1a2435c921f0aba212c1ac907b01320e8c007907b07760e6c16284cb092e4e4c23d802903da15540b5818121fa1ddc57e80e3047a0a5408980b303b62e249e689fe83b7207c5a8411382262acc9e689d28227207c55340b3822e1c2435c921f103e110400581f88133239436283bb07360b142658497272611ec01481ed0aaa05ac0c090fd0eee08f44bd89c1013228645ce945b159102661fa83d90f523ebc7128ab7130e097c711407580d6083ca428075016602648a285091696494c891914509da1a442fd811307462e045ac81db1572196456941db822e45bc3de87c521da1dac6c3863914b5044e5678ba7188e309c61d868728ad0266a428b650132041e5fe8bcb182233a460d4099946e0262059c07500d6083c9b38509016615d493386bf0c3e177c37240b3a90a2d2c5b2936709da026604c8acd15822b5c1ab89da813311c436481db1b0e1f4c527829116ed01d6035820f290a041c03a80990166193c34891452246142492984188167026403a94850d95026603a94850166451428d8dd90dd218d4089826707760264204851d0e11026620487090bae0e3422c847120de111c3ea87d301321e6499c803107aa51042ae8ea324ba168a059d48509da142405981132246494c2c74113955a2a7c5518ce9155102ce28484ed0bf6521405981130d22448c92980cf074623940ff851d0e32269c5298b030dd62e320ffc8e50e1611c421c906f0faa1f4c150839503fe19ec4d042a18d8a0856187897283ff1b141ca894082271c2413384ed08e217ec83787d50fa644643df80310bba185c2ae8b9f0ee20da45a940b3877617eca4291230d8619cc05985970a3a0aec46d40b388e21f3c270906f0bbe1b643e9861b0c2d01d65a08d9306be099ca4286470166451428d8dd90dd2119c31a86450ce60e8c842936902261304092812721fe01d401380250df22f841f081eb0daa118441386f50eca2a945af81fb062502cea4286471b260d7c13384ed0a1202cc55282a1163d02ce2fd86cd0bbe4a441258423073a185c05988151a760f4c0938a8702de08540ff827e8543364c5f091c7104e29143df875f0d8a0ad417382a124a63282150c2a108022d3a30dc55d0c81170e4c58989130233a44c245a38d8a10e42eb8d870a3a1f543e985a30b86297c53789c7280625da2e1d46114c618dc54445a388e21b141ca91c9137251844dd410780d6083ca42868926ce19243e384ed0a12197c0838419963629045a0865f0bf60eec20c8621167d10661ca8995019e1b2a083d36709da192408384190b1f2a7421c8d870a3a1f541dd80830f3228bc29ac38d1a86177c1258781154d106608386490d1217ec29a83bb08321c2229ac1070c924d9c27686890bf6361c3e983bb083200c63df84710a6a290c5248031147d14d636291c916a614d45b44107954a2c7c32483a326ce13b434485fb0776041c20cc575019e1afc372861e820f2d7c08394990831041e53688a114c2041c53a44198d0a148436282b508321ff450286f5143e10dc2ef824b073a4ed2107c20f170a083c5a5820f155e083c2e1858e896743242d185ed189e257c25945c3876a11c42e1458f96ca083e107842b041e163c37683b51559163e10785850b1e083c376861988e22ab4340942d167117d6593944b13e9163e1078d268b0b1bb45a4452fa8e62bba209c9ed00262912207d04f2092120c78c4397932612dc59943678a3a0732187ca3f1386420c5234297965626944fc8b3d16e208fc2fb8730841f01ac1078297077e0c3c2ef8b6715c60d9c284864313d90d9e552926713da)) (q (ReplayFast.packedGroup 6 0x1ef42d090f280d302342ba8103020e499c2da8069059601fc35f91e9232501fe081806910220b2c0468575020e499c2ef85b50c3e1a2c2fc82e90e3a22fc85e82050aa64c2c2ff850709a6136c26e891d043a4bec01383d109021ad40d18121013e0e240a9807f17c21b146e2939526d2318c27282dd042a1f5203fcec71c764114821807f0011027e0b8840280d302342ba8103020e499c2ef85c70d1617e417488bf0cbe027c28d84e10daa13b403480b504b5027e04685750206041c30f92670bbe1a2c2fc82e9117e08142a984d309b6137410e809f25f6009c0888d05030d041e289846908ce1dd435f4103811a1c742a985750d16001c28984d30c3e0e6464590c2813f01640c183a105860d4c45f852905f6182c30883d3013a105a046c09f0d1e0234283936709ba136c269851300b2048c509820d059608941d18103020d0896165868f044a05c440e822b28790896165868f00b20b441c583330b6a16f429286b30c2d041e0d182250472041c5f086c51b8a4e5427187d50e06085441b8395134a21744ce41078346041a11cc68f001e149461c422583460e341cd810791ca197c36a882121f205b41888595020d0836509936700b20f040fc84e10742068c192904083f31a3c0078525216d07260c188d682471a3c02c861f0d661adc29281230596120419a88a514c9048e34780590c3e1acc29286b70b124d9c1e0828c820707dc8a3886a80db0b2c347800f06a601b42928334813f023428384dd09b6134c289809f0206284c09141bb81662d32091d3670786459c0dd817124e2048c01c884f26ba16f4264412383461a74362822507661c44091828512f106ee9b38e9507860fba081c08d0a26187c359805909ba134c3578523013e141c0dd40f798da03dc08141bba966187c924855d060e4d9c0d181cf078607241c38b9f21a60ec4639403387ea00ca04fc08d0a0e4d9c26e84db0a26027c50984d3080a0ef474a832503461fbc10841a383762f6204fc08d0a0e4d9c26e84d30a26016430f94b30b121acc35b86af0f96148c0d18307077a187c92481c91ace49242ae81cf060a1384468816b0302027a0e7c20d153d07260b88185013d06ee04c8dc0813f027c5ec8c6c83470f940e78029004a11ec22f409989f22f62046c00b233e1a3c67a865f011a521440893670c9214241d1809903432d0c5208adf107e27a20cfc51d0522166c2e8862515e902d627088e50521026632483a310221a3c67a919f01322b8c5ae85d1082502669b384ed102217ec8cf8471272a138c3ea87d90e06446488e882b0132157430b85c70bbe138436a40998c920e8c9b384ed1022467c5fd8b9f0f0a17241c78a3c811b002c3478cf5233e023428d845908d2119c3ba80ed0d7e185404c80b1016a2d3447286c5052d02d628d86150162041c28d86150162096c27c80b48163092c1ce80b0816b1b14238939509c61c0c4158367071a02d412580b1a1fe05bca1f4099811a1afc3478cf5233e02642978b4d0aba2dc44df8b2a8133146c35f860f0d1e33d48cf80991682467c27c80b08133157404c8b5d163e2b8c01b89be8133067c28d845909f211c49ca84e30faa1c0c3cc882b06ce0e343e785d7013211141c892a8833f1384472825b0a962c641cb8a3e816702cc5b34129963e2b8c2eb83ad08250236347919f19ea02345a08b4d09da02c41658107073a43fc8aa81530746044e5a28b1b03922172083cb4314822d1458d899513d217b413140b194822d1456f89e90cfa0a6a034cb431482237c56f8069132902368cf868f19ea13b4677808d01620b2c08386ff0bbe0e7487f8cbd02a6074c086cb2b0a662dc2083c2cb09da041c2ef839d21fe32f48aa815303a60e8c8d58703106e2174591853316d1041e16584ed0b2a02d61c680b513220e5451e40b591ca10e46c38703106e02d429085ed10ba1c4c1d18382816b29245b484b7133902c627680b10a5e02ce28e8b2a8163165427687cf1b0e1c0c41b832510ba34e4524409995ba0de4572408da33e1a3c67a84ed00260b2c12d85df073a32f48aa81d307462d9c03acb5f16ba2c7c356885c802701d45d48a7d161e288c2eb8325002501d65718037075a0c4201bc3911489002e035820f290a01d4007800b000e01d4035820f290a00dc22c850926ce376437486450ce602340838c04811b023404c839b272602d40588147098e2f5c5d08969143902663378a370132131c0598d290f722b0204cc471177e2b645f88d8721be0d72046cc2717c613f404c4037800e01d4035820f290a146c2768037180a2b145fe8bcb1822045c34391ef05d6529201bc4ed011a00dc04c83bb073602d407a80b123da2d6427684c701662b045f58a09022e07ec7a640b3898e0dec01987d307ea1efc8b78ad681632fc413294bb145902665678c2728fa2f8c61f91ef0bde0fd4946803e806f044c337809909da00da04ccacf188e1ee4586408d801e1a2435c855d176100de0d081a303760dea003c075001e01ac1079485000e002e34891452246128c28483bb09961a44007843f0bf6033c0fc400780ea01ac1079485000e116428493671bb219140058b41167e2d245a28ce91659002e01b800b07364e4c12f8409011a1c24597896913d502369ca9069028e1f542639119155a27d459c862b16e9002e58083610bce) (ReplayFast.packedGroup 6 0x1b520a1c587050216245f3814309da0a042ba855d109a5214046828482870a042c3858909a6050c2548be70a36002c08d879e8287161c14085890d1a134c02c86bd028611dc5f382810b1215d4269851b00161e7c5f28a2882871a342698415097a050c18c84e8850b312c61d8c3f180a3cf433e87df20ca473c5104281909a1574269822509da23cc47588e1071e235206cc0d918d509be11f874684cb149c161890684c7045c31c425f8d0e32ea12bc4b51bdd09360ab84f708760fc2109c661042509260fd87f90c023aba11cc4d3007508be65c8524844b011c6754223904e1ed44148799010611c42eb866107b6471479e8671267246fc24282210836234a109c43b1435084687f910b1bc1025604a82ec841b084c1c341fd8d1e07dc4358cf5079a4dc20fcc12701f6097a048d151012202e20f7c4f7087617dc05791b1048a0eac0ab872104861df43bf8ccd01961d543d1873308ea0a4c3a49169036e085c206812d091107261d784f913f506ee2908683193220620c1c1fb27f2438c403412f8aca18da095c9f713f21bbc4f941018b9a27a2049c24d0491001e036800701264654080806b00762dec6c28b4722da1252080c0070126465434a806d1bb21b0c28483a309da17ec34a86cd0306177c948812f0376040426c848d0caa2bac52683910255060e0c18aeb0f4e2d8a0c1c5fb0d2a195c0958123042247d4246846d03c6412c3ea87d9223a060c455896d132217dc2cf41838306494c0e441e395c60e4c4cc41bb874602dc0978aeb164e27d45b18b3902ae175c0578c9b0ad104be32b812b0da604bc92981bb1b8a4e5427181c903c607bc4f5907516a107be0ab86790b4e18bc2b489e513d219644f741e3965e2cb458c9131166507265708adf15b644c457241bb96822c7c5a7913116b904be32b812b0da60e343628677025e37149ca84e30faa1c0c0c181570b4e18bc1b587f7037617dc86689f08377279c2d58b3483072b845738ce915b904be5718b41169e2cc45af845508de131c382854501c62d72095c12b1b8a4e5427187d90e06447441586d50b36175c8338ada82571b145718b41163e27b459888cd0bae43bc8e3409380da0c242828092824717646b54113a9622bba066c6ed1a3a0e4c4d040938126146c84281a308ce001c0368113059604ac06690ff26fa02c40a983a3085e04bc8939039024504be0a3826b0d4a048e4fa8b6316ae1d6c5c140cd80da001c049851b08ce068c842811302560b2c22c812f02d603340918be106161bb41008395134104be3678389080616d42de92f901b6061a095c1a3071a048e0dd86ed03f9044e1e0832501e6095c0b58d0507c2103a066c2c305f215141a7879e8127001c03685070a2603346ba80b7025e0b2c03c84c50246054c0b5816f25d61da404985df236e092c65e80b1074604ac9519369022617e4305869904d60cd4353867316922e0c2fa8b6282271b440a981a30d9e105c30b843507a61d342ae8029095e07bc24e92530ce62e7c0c18d270dda044ca258b26830729445a68b6705be286a095c2cb236e0e8c2ef837f03d24c448f4861704d6178c4ac8d270dda1c045ab4093816e1da40d182cb06020a9c30f886d0aba4c442a1812b26d22f844438223272a139c631870324e607cc29d8837066a494c3398405173e024c8e783951349048e87f8122825f01e46ba839d02e20a9c58484df028a02dc20140cd80da35d428381a3016e0f04066832525d631ca091c40325f24e945638186819b0f0407b80f305024e92049c12f18ce33549728fbb1fb1001e0368007019a00ec0498aab020712946c240938a0e45143668079262e35d428991670bf63764374807f0c8a0eec15380b70bbe43fc2119369012605ac0b783cb079e0dfc6c98b0304ea2c0c6d4849f0e1202bc4b4840917650336036842b1a4e1bb45568b49076a186203fcb09129101b603f806900d613742698507019a040c03688b3098a048c67c86ef16562d340b680b316b629445b38fd120161f4c1ca843916e20f544d28a1b0bc20b6ca078b78824722cc3778bd8820722cc08188b313e62d545928b6116fe039e33f944a80db0b2c367868f001e0d4c45f839b00da149419a90d902d608bc34c885f2709033603f806900d6141c26984dd024603348c8803b0746039c5748a4b072227cc5748b2516c237144b540e7841a2d52066c0e70b961bbc29780cc81cf2dfc0738cf301aa2ba452585d70b51048e0e4818325f2436485b81230d9a0f020e4c8bf06a60b0c34788a3062a22641cf81230d9a0f0485b81c910be2002091c3530586003c34781f90a4a0f0419a8429214103365a686610daa208487c816c80db1b3c1a982cb0d1e003c45f806d1146149442f81e280ff01a403584d300fe00ec28384c522ce03343778b5b022e2d9c27985611e861ef45958b4d21da4ff2066c6ef156101fe034806b09b6134c2898507098a459c555807f228a0ac461680cd18022fe45e38033181903366168b5508de19843628117041a12643de90ed0f66121c08280cd1b0e2d8203fc10300fe308c0918c30820703a460c407f820601fc67940cd88de045c1068f431a0e3dac24c8f671dd203343de840d02661fa4a548465057e1c943d5420d89e613f45ef41239a6e01fe27f807e820731145de90c70ac101fe23785611012)))) (q (q (q (ReplayFast.packedGroup 6 0x244c3768902827b02bc43a412d85961de2078c0f1204504a66898b2a822b1bb45b6410d8b0a2d32083c501280d03e69e08cdb032a06247c840f19d6e113481340e594862a8c19f8b5681bb14bc5c240cb849e1ba2015ca35147e055c65187d50fb21d543d18735223a00ac52580e50196270a015ca3f146a055c5278ca30fa61efc3ea875509ee224444a91f504aa17fc52080f114a252140158a43149a3684a3391850d2a0fb408a86c313860e8c12280dd048503c651f8a3502ae328c381883704020ebc977801314850396279843b02ae49a43ea89c3048a0eac14740dd815e17dc8b883450525032e27b8157048a0eac12185f722d202bc8b88749235a1f84065840d052606dc1608217025a224424440d382ae11cc15d83a704be1b441f340cf9fba3b4c0c88f62812b19a42388681056a025205ec257095a459a05ac4b509424e92055c3a3228502662eb8baa812703e48ad408382964be48bf80f11b4a3724250852680eb0ea4736405d818a02f474d403f827a253a018c2d302b243fa015c013005600fc018868f00ba01d452e8a73150a10e427989670c6214743ea85df071a14bc12593b480eb1a3c02e8471002617ec361936710220e8c276819f0f9e41bc3ea879900ea1164954933880eb02d42ef861724ce290c524880b147d00c601f802b0026294434486c326ce019c27680310a3a294c0d88a5680630eec0188a53138a52ec4468708806311c49b384ed20de1f5421c85fb0d8a08541c685df084600c4014874d246100c6238906f0faa1f4c21c838d0cc2177c12580d3276a1c740188a3280bb177401c857f03ee19ac02c8cf513b24dc40fe888f003a1dcc423912e807f00ac009803f00ba1a24361936709da019c03a851d011a020c572408d9b0e1f4c3da930105c619c2041d36709da361c3e987650faa1e64041851d08720e8c33088a90a6a0ad401885530e3a0fac0fa911113d652ec597407580ce4d9c276801300d201d458c81b1164101d62fd86890f9e0e544548991019e1c22034c50926cd019e9b385fb0d1233d4286884e80bb2cac015801300ce017415a82b30026016416c81a315624c040fe8b7080cf00ac21c84710cc21b140098067071a14bc1ca8b5b02da26943ea87d30bbe092c041879927a21e045bc8b710d164d92033c01300bb026428e403f80260e4415b803f034602ca01fc6890d864d9c1d184ed068d00ae5b3802b163e2b8c2eb8454805722a434485fb002600ac2ba871d02aa02ac12d85df019e119c6a6402b969e4d9c27686610d8a11bc0158aa516be102c4f6402b939205e45308a77146217dc1fa8117007d004e02c84d30d1a5214426806908fe1afc31d863d001e019c03a808d002612a442c81611b4a187c11b82ff02f605940be8385170a14bc1468e39169a24045b3882121f2069c9d9401381ca521427685110c3e1db41fd802b170a14bc5a6851d002500ae0a690fb01ca1db411b80dd28be099c02e923d063612fc0a9815902b60fe401581d103a62d340868b66811b01d4285806908fe18f426984a90d1a01d400786bf02c2187c11b82ff02fa05941c2817b1b4a213442c8067011a175ca4291d10126041c19289e912420f6c20781a51d95041e4e58a0f143e16a44ef409389a601a435f81610c3e1a3423f863b01ca01d406e93c90bbe05340bd817d09721db41fc84a9001e43ec08e809304fe074c8e8863d046e0bfc0b28385109a0234033810708862cca083c129076e068427c9300811b134c034847f0c761a3434e884d0d7e019c03a80e5020e003c31e85ff0286058430f876d07f62d9427c87890119058626980690d7e01d40a6868d08fe18ec072846708d21dd43b1871d0ccd050e4268b6e820f14443c48b6f16ca003c30f863b01ca1db41fd84ed0c7a17fc046ca4f16962ddc98081c90cfa07545768893096501d603384d30d1a01a423f863b01ca2134245869d011a13b403a806d167624245a58b6516de0cec48285f3071e3f4498087d50fa608843d187b5015a0b3c338408d89a61a34034847f0c76039428d8107001501d6269868d00d211fc31d80e5290a01b45c24067a90a2cac269868d00d211fc31d80e50d7e01d4033861f08ce11a43ba800a80cf01d4269868d00d211fc31d80e50d7e016411b814300ce0c8438e808d174e2edc5cc8b9308e219f43b3942c828701d4034847f0c761a3426984bf07d603940368ba717322e4ca5d8a0280eb134c346806908fe18ec07286bf109a050c06e800f029a43ec11b86550c7a01ec1fd81cd28be083c2768267074648f40a9816302c24f242ef827f03a62c6c03a91ab0e0620dc42e8b2284cf0e2c0b19254841f003c31e84a905fe05941c541cd839a32245d38bb7173213e452d8af708e219f42f69112839b1f3c58d8b1f04ce07320a1c4d300d21afc0a6861f2756119c23485110ec6089438e87750e1d01a60a18b1f0b120a042c38be70286083c0348b98841f083c0a1857508e20a4414b8bb70cfa50b41db8a02852f1624140858717ce01a2148c5890502161c5f3814300d22e4a107c143290a2caa0a1c5890502161c5f385750aba5214269808d0286146c234820e82871624140858717ce15d40468143109a13b42ae8b4b071e2dba107c4d317ce083c346807b0eea046c99680ed23060e8c5bb8cfb17090a362eb82858cbe) (ReplayFast.packedGroup 6 0x716033851a81cf2e145ac80e716c906ee00f80250d360d2a0dbc6a90ac104c61b2910d046609e208cc5130a2e01aa071c689108902068b2926880cf13b428381590a12142c035808101c652140338b65165217ec8da8aed16de174c4fb81b31675019e2fd91b500ce177492986170c3a15746e38119170233fc32d8131184e2f8c5868c3f14f60adc0dd413196ee2cec238865b06f61f543e99119235e206453882b7161504662ee86950d9a123447e93df07a6489429f947f04a64e82071c08104122e12040c20902b20c04285850700d6142427686c501c6085410b82ef167a4e54488890d169a02cc5958b8306f611c41c685d7220a1f543e987d916e21cd42ee925316f233a48d7849316b60acc11e836b038a1a6c577808124aa0e244fc8a510746054ca5d80af048e0ae416d81b707e61bf450d81310231085e285850700d608541048b66842b52140034209841208540718d26842b2d94104c6d70a16141c03584ed0a0a4e5400982150bbe0824086859520d20e343ea86ed0f462c9c59c89f50e920de4a2583eb022a19f496c8b74842b142c283806b09da083c00981238246366c4d1420f800e2d64073cb291696039c4fb4123824608265948b811696067c4fb412382461bb459c820913e9081e09e861e83fb1aa452641eba492508c30f41e583d6418401483e103ed04be007812e83231a6c0c841db8d360992074c0e91699052e6938b64824b052c1b6411f98162c145358207136903ee08f812508f203ec27841d5a4fe424c34c802503124ea2084c28902110736266811709fa0fd410c41c98abe0aaa0d9c3ab087613dc0ab85690c5a188c313862f057906c627981b28353205c8bb41a7a4620b149c381da83430a644ca419f8cea512a04ac4f90129064625e865111e105662858190825f056403b812e8323141c00541898636219a0bcd1ab09ce10e458d41758596127419a81c700bd05b61a781e510cd058e34d852682c32a8456f94a11691005e2fc8467002d05760ab82b707220dc493440df860e037c9d540c797163efc0638e2881c7142c03640198032038a005c0190015001e00c800680db00640364011803200420acc01912b5037e00c80de82ab00642bd414b8032135a0a1c0190a8d04f600c8580825f0064612412d8032284a077c01917cd034600c8174819f00643e540cb8032150204bc0190f85020600c809680f70064077407580321e7a034c0190e5d019600c879280c700643c740618032094202fc0190ef5012e00c8774809300643b9404780321db2022c01900f500760ca8e92803710f426140198036142400c8045008e100c28b801a803301840b2816b008e011400c804b009212ec0a388e309fe05a400c84ff003a0114023806511c20f8424180ce8093144c00d40199226006402f801a803352142fd801b003200740318811087a07fc034804880c701840658dd880c3142400d4049a5ee018c0308961125e24fc024855080c34bdc03a891f163a214c48a806110ee176413740758bae0204068807510f2248c6cb87d512cd01d629085d70d9217bc663807528b622d2068c6c9008a011c49389391172220408b85f7015e3254663408181a20204431823f1101034643c823f10a9020603a823f10ae33a4434407590f633a44444063929a251c42d892512361be445b887d0d8a08fca2d405f80be01942354061963a045c458401b80c2006c60a88fe80930124445401b80c2006a024c96103f622ea00dc0d111b204b447f80750a06012497b801b11d6055c46181570101006e06888d911fe0064024801b02ba018c97b80650b26012c0228a7f1b210206573812f119501d60258045008e089428d816511c623ac04084fd08b6521c03a819d1db104b602488ff0076140c28a801b00320114023815d0805034646c812d00924bdc09e893d1272230c49a852101a215a42e5893e827b0064024801b02ba04b402f804b008a011c031813d01a20fd405787a91daa0abc4758eb30486181c464412d8096011c281934881a321ec34481551109012609692f701a2257444281fb25ee25740258049008a24ac0578ead1d5e0fd4225893d0a063ac2068c875025a034497b8049008a23dc46c81fb015e09243038eae825b22bc34a83b9025903460a583a3028605840ac80d1091a243a0b0c3a30d1204b40acc3b1115d052e1d1814b111246440ac850310f505660a588890d12221443c92f71102122c0aac03b02aa18dc43e41558aba157c35c866b10fd052e1d1888510f24bdc440804b008a011c03180650d3a15942c9854d10f60fd476b81a91ed1050e43a83ab118104f697b88f680c32364485813d00c2052c0a1801311c5052e09e80610096011424584fd029614143f7414b92260edc43a4061a5ee018c032864912921b0c32286e900c246dc02f8063054d0186030805f008a011c031806505e6142c1f7413d91b2242c0a5813d25ee018c032894911d6521443a8019003a10f42fd86cd00be018c15385df03fe105c11e85f725ee0e8c1dd81550d2a376427681590ad21b4c31241598a4223da09ec14b11b24bdc00988f711c623ac2f783f5027a1ca20aacae710e2230c46283f50e51052e48588d90746052c48980130be6012c2a988f711aa238c29086a3086e13ec97783f5106a1e8c2288457050e21d20a5c90b0287)) (q (ReplayFast.packedGroup 6 0x6cc5a0409d96c62bac0d98b38811710ec1fa84ef114e49a203bcb5913ee2cec44e805b16c9015e1cd815f00ad017602e8e791f2206647ba405d80ba3a3c0c78ec080bb062c0d28fca80af0b143cb40559f223b040ce8f5880a701dc08c805d00a6032c7df40538bfe014c7dc805d01863fb402b80551a9608ac309860d01a2022c12a826d04d209c41398fb31fa602ec2b787f30e7e07740ec82d5013a0704096820b084203242a98130817714ac29685371fb9022e309860d01b5014e02e8d4b018e3a6c0608fbf00a6184c306808b267e02ec0618fed018e3a6c0608fbf00a603442ff8d4b00ba03647d981c300ae015412a826904e204b47e9809d03ae1d143fa856d0a920b347f140bb81863fb40638e9b01823efc02980d100ba352c309860d011617fc06c8fb300ae015421084271fc64f4c7ee856d04aa039c3f94053818e3a6c0608fbf01863fb405d83dd1f961a9c02e80c71d3603047df80d91f66070c65f8fd301760f747e582dd00aa048412a81d70e7e1dbc029834c8243031c74d80c105523efa073c73f269d031e902805d9c52031c74a805c81a31a9c3528fcb00223faa065c0c1240a3a6a064cfb31f960b74416817f1fa5030e03b80c31d3603042178fbe80ef3f9c06480771c51030e05d80b6813b0b8c16e8ef902923f2a04bcd83155501de902814f1fce030c74d40738942058a034cec11caa0b847534065838e08a434c944503d9017e031805f0389018602280d11af1017e02f8b09058a018c18383890c3e05ac17c815111320114869912c80bf017c0398061058a018c03283890b7a0a0c427809d05ee4c440e2406582d6017a030c2c5001e1b3c346841500c2019423b806924a21d34212853f0d7101a63468069001e0b1436780e7089e154c1e181d506a6076a039c05f058a099c007807702d60e24a2f8d75290a025c9d6405f858a0be41338063001e01cc2fd8811019604841b18c8d27ae07a42ef805f0c2e427c2c84121825e01ca065c2c505fa0be41338063270e0e249eb809d109e0d8a039c2c505fa01cc06c818680e70b1417e82f904ce018c00780cb229a36749eb82a70b7a0274039884f24a60d8c34c809727460712065c06301960712073d19f0785032e1e182c505f2039c1a986cf001e099c09f847708f2054426284d1025a056c06582210296048c09040e7800e039a09fc415062e1ac498b4077838a018e28b807700c609dc289846908ce002c003825f17022cec5ac89f7210a167203bc07700c61412070c56316b101de037869500ee037e289800a80ef01bc34a85fb04ee0b143cb815f071201dc2da80df27564fdc6bc80ee80df019c6ec4063a90a018a02fc2c5001e07fc02f81e10f5a4e22031c13f058a03841c4806f0d9e058c0a6807503be018a0a6c6cf02c60b141c48d9d03120744031c15b00c504fe07083c31b3903860078097078601bc03a9173058a03840af813f0aad038628980e0827f08cc17c40e1801e025c0054077858a0384133945e80df003c03780970a2609e40a6800a80df01bc03b82c5001e1b3c6ce8389027e09bc1e1825f0d3606242a181750d32059c261943f288a3662137c13f04de367209fc2c5071236749e1813f0a8509be0378077058a09bc1e1427784ee09fe1ad8279821e150a13bc51317e601d211dc23b1af109be12f88f0845b08b411482f684cf08dc430426581c2496212fc34f06a2011212dc0cf0c3d095e01386be84a7094c35486a51c6d094e71a86a71c81094627c8b62849f02bc4fa4249849202bc4fc86ed13ed092659e86ed1675089659e8d11167508860a584f709f22cf20a5c14b16cd08661128b36832b05ec0ca41cb960613dc6c941958432072c92e81950441091e28a806c8443088426981a2844313142698515000e2d2c6d58b288397092c92e8277048e072c1c481650441091e125943f00d6086412580ed2999089659d86ef1679086e5b2821b16c10886125943f00d508661258195287e0c220cac24b043219141c481650432507c125864507121a4c26086910d1250fc92e90d3032908662b386e2832b162c541826a82d34efc5468e43032a05a210bc2f505fa0b0c98b420f8472145403684d303ef083c5c2412982522ca2013c027025f019c9b34027825e08640a681bf019e08941aa8075004e17e40fb4027843205340df80cf025e08941aa807517b6012c009824700524e9c097822506aa2f6c0098219029a06fc067804b00ea091c0139265043205340df80cf0d1e1ae431e816502fa085c1104247880e10ca110c3c10441089610c814d037e033c87d85170c3d04be10c814d037e033c1ac8075050604bc00988bf23a614140d1816521fa1b848e8858284431a3c35c863d067108660e2846908ce012c00542178712092c9c793aa842b177c13f420981de16249bc41f78c3e185c2ef938e83cb04b4a29412196e22d9c5a68fd1165500e628a806d0a0e4d9c28984c50026082401c8c4b183e2f0461b847120de3f443e98c5b0f7e494c5fa83c918c100e628a806d00262d6428a806d0a26141c26d84dd098a004c8f7803902422d045d38be3187617cc33283db090a1ec4832864d21b9048628a8013041d00e68f781f7109e15fc01c94b307c2178c74a8231025a009c40481e5024222fc2088acf1ae61c02104c51500da141c9b3801303e1) (ReplayFast.packedGroup 6 0x2d5459b8b610aa22dca073c23f0e4e1d42068c071010303445aa407180ce4512019c071232a039c01984d300fd00ce5ac80e701d6054c0388b3b13ee0e8c5b280af09fa10ec04081b9006503ae07590ff055235dc06140eba32a01c400c82c501d608e45be40eb8c7a03b435c927d037a002a073d19500320564373407f8176002a038c02516f9006634486910d2a006407880e70d2a1a4c36f80eb0016459c34886890122001c1af830d01f24da4858934b214e01c403f40eb81d619140b2851721fe06fc07a817d071103d618382ad050503c601280d081d71a2401280190d2a1a4406840e78d2a1a2401280190d2203440ac86e881a32aac4f98b7301d62cda048c39b00bd006600c86950d221a2434986cd01a21b7436f899701ce177c0ff809101e227ac5518b53165e07ec0578eb109ee2d3a078d451212651ba068c0190d26265c32291b680331a5434886890d262a8c5a98b5713d608fc1d8818316aa17ec068839b00be018c0df81bd00ae006487e81a7060d03465ab8aa301ca290c15a83e301a212442ae829525fe2d42075c1fb0be20732074c1bf054d039e0128b54803b06ac00e40db87fa1a5a068c5f10d0a4e5a041c0d101ee061c1a480f30106421428d40d1a40a03ca063d2051d2a159a05dc50301a2036c34e87890a2a0eec8cf81bb23a24454a42869309161b340de81bf02220a7c910832b064e0c743a7886b0d7e04942ae82350a2e05f40bd80c70ace3734a458d7723ea21cc4d789ad0176375414282230c0e16a458840bb817635dc08f40bb91ca02ec4f440d18a0622cc06840dba90a06e401280da81c3134c01240db95d22d8459b824313e5034e124824e8197044c5c240b98bf201142bc81e480fb055c27c8373224a05e2004c0670011008e0868b4a8013031c061800900fa008c01c8257004e161c2ba855d0412001c5d84023825202e400381a3004502e609481f1004607da03ec009018e030c0a5803904ae16242c380ef000e2d92004c0c70026030c11080c70026030c0948009029610e408686610bae17fc0118fbf0a3a0e3403e83db07ae02e48148a1b0a2604cc813827b08824634718873b240a1e2c06584628173008c7df93fd0faa1e642388439098a04ec89b800b0a363c2c22c816b0302111c7c68cdd02ae03ac08d8da504b201d402f81e715c901f680e900b098a01f2011c517037a06fc0bd861f204e38c409e844103d64072004c0c70186034c011901d03d6002403e8517037a06fc103407d8016146c34d84672495002606380c300260022011c0c3018e004c5a580d3004640a4004c5150a260022011c02309063efc0bb8f0a804711f42418f0b02d63e340c6814b17022cec5c2869f2859002606990270bfe002406580da8013481405c8e31004601f49b880092039032e43692770195036e5c98be317962fc45fa819f1411034e0838be309f22fd2065c0f102720b92063c0c3018e01ac10d80cb041e0092065c06b019631941238308819701ac5be824717d9031e061821b018605dc28a811901d2086427b91d10195030e061811900ee031c8c890a1074616b42de80330a2a05ec0be817702ca474413e80d301b6451407084f72052409c7c68f0b1c62032c09b845b021103862e78b3b0d92279c9ca8b3516322cb44c98661047e17ac3fd8add232a2a7a06dcb3113da2f4c9db40d396c22cdc5a384f7019740a40788f0b09064c2c80e403380ee451408c806d00d631bc262803b185e3174621803317dd01de2858076818f030c01280c7066e22cc1d18b7d1b0a2d1c92789f3297e2cda063c0c3004a2dec0658aab018e009408140cb8186525406580d19ba616f43498515037a05f40b28389028618f407d40cb804a002c26a80cb01f63fc4007835f17723e22065ccdd21a621b2063cbbb185e310ca308c168187019c9b394850bf645146ec80c30c8a1a540058517037a06fc0be817702ca187c1838ba500321e5c1c4835f03e647d4545901503fa4062061c51300f201fa019c683006503063f0912524d102761d7815706ed01de283806a80b70eac063402580ee1bcc59c80770de6030401284711691009603b86f30bfe0c2401289f501962ab488a85fd16ea07ec04e80c109ee10ec057854d074616f428186c500b643f452682b50cc6472414e87530c060a2a02dc6c502a6434c1be84eb1d623b1c07a87d30da24724526402580ee17fc6c280770de62d5c27e80cb155a045c343809d0bfe0c24239843b01a22dd489186910bfa0e8c4fa80af00b61bec1f581530ab64dac463802524620e74093857d0185034621d84730b961b141fa81930f82126a065c09d00ee1bcc2ff8309280a1a541dc91b305962ce45ab9123103a03045ba81f50aa1027603b85cb0de602744fa40c989e6034a03bc0c10bfe0c2403b8b81167627dc05791150bfa2ddc2b2854d0746140c063924f11662abc3ff87f90fe2181c3d29168818f03243be87d5049901de2ff8b590612031c89183a301822cec21d8077249e06c43ea89f70193091414740778bfe0c240609123077201da063cb8116ee2cec5ac8ce9018101de59d8b8113ee2abc1d885ff16b213cc23991ed01c20c24057843b00ee016c37d86910bfa0fac0a9855b26d6231c0129231073a049c6bb80c385523972060c5ff1b0a2d92049c09325c6002a05dcadf165a))) (q (q (ReplayFast.packedGroup 6 0x10ac55686ed155d014602880b9a32a056405c40b582460484022405180ce0142015c3910055014605a80ba803b007402840bd837a033c0bf40b79caa067477440b58d2a04ba057c32507820e848fa806f1d85017e68489f6803b02bc00e8e6303323cea02bc2df206901460b38c72803300649c3839d04960144019933d00ad014600c839d004a02d402f4019803202d4033805080df034c112405184960e7401280810d9e02dc02890ff080618f416580bd00150146012824b073a01bc028816f02f101be0ad802504960e7404080b700321b3c0e2816b02de089406982210046053c76e8e550266120c1e58ed280a301bc028809280df0e74012824b010202dc0379369012a01461ce802500de00640a5824b010200c416580b7022e008c9d4847100a2046c26a84d10259046e00392eb009a2a3a08bc025016101be11992a28033009400c806e80a30b2c87f815309f221bc81e8050816b05941084051804a02d402891cf1a0227da05ac24b073a062c04082cb236e0e8c42e90ff0dda2dd400b811709aa046c0b480b50e99062e4fb85af1701059e1d28bd4827748140b383ee81e33b0416f8e5481730064019812e802f044c00b80b8815f00740cd81af1cb5015e02b809080ff134c03f408f965a2cfc56f843b011d02b640789f4812b009404a813b015a364a04ac30d08561bb455682011b5202546c940ad815a02ba019c5ff006501ce078807281c303840394027804e01ca07ac0f500e5006e00d8072812302440394081810201ca037c06f00e501ae2ff806a812f025c03940b9817201ca0c4c5ff0435018e031807280cb0194039405f80be01ca0c1c25b00e505fe12b807282f308540394039807201ca0bac28300e5005e00b807282d307fc0394013802601ca095c5ff025502c6058807282c717fc2df415f8ab201ca0aec86500e505561838072829f50fc03940d58bfe035209ec13d00e505362988072829316cc039412d825a01ca0a1cb0900e505061028072819f033c039413fa88201ca09dd48500e504e6a228072826f4dfc039407580ea01ca099c4c300e504c6929807280b30164039412f9bb201ca093c57100e504962bf8072824715e403941218aee01ca08fc57500e5046630a8072822f17e403941138bbe01ca086c58900e5042e2c3807282130a94039410788d201ca081c2a300e503ee233807281ef185c03940e58c3e01ca057c0e509e603dc5268201145e224444a80fb08560d041a181170f821f1403887a30e6a127c1d18b030e9245a405783ed263a06d207bc0e509e60c3433186211ba102b6072847309e602b407d87bd21da412c58140ad89e60c3436884730de2259c056842b0dda16dc55640ad861a1b5c2eb8071074602ec01994851606072c24f80e50bee41cc05787d50fa61ca43cc87a30f6e45a4056845901ee0c343df80e508e617fc36280fb05ae040c37b8aad107a0cf40a0856082071d9433c86a704c6107c5539253039d03ee52681b7145d03de18686210d420982073cb5708561bb45ac401d835a0072045c5ef0115036e0a480e6816b11dc06d407f80fe01c2059c39b04fd00060008ca6813702cc5c2408f89e60572039cb47011e2dfc5be8cf3011e2dfc039867f13e6512c06a4073811e2dfc0398d3716f9023e5b0807316aa2df403883a30136055c36d87d50fb244744f98b371d5209142fb862f08a22c92046c1570b520e4415b859b0b320dd48928c3480e72d840398a4b011e2dfc5be859509f21bb45bd89f3164a512c046867d16d6087c5b94073811e2dfc039808f15562d845bf8471076a1a04a168218811f01ac5bd808f15561ee404dc03315d1023e2458b7d0602465457488f913e62cdc5b081ef0da606ca039cb7d0dda2dec269919e809f01cc0278ec7032e4102039cfcd1d2206bc7e940518cea19fc5ab404f8336511a026c76926d20b7c0b44043a3e22e02002c1b313ed000e007868f216e467c039822e800342148e8946901ee023c07d810306020ca4190832d020e369400084ab1009000604780431bd23c6c81b8001016a1052000c043240a38f4047814501ee00140018001009a014402791fb05c23ffc1149273217a1f9c12a852b0a7a416c04d905308821c6a083c0f7011e040c19590d323a21c547d34103918e03da07dc0f7118e003c07b808f00860cac1948321065a040c07d88048207003c6f4905d085a01cc9d240fb895637e425840f7a3a201040219013011e421444b880481e3033c28a825681d72bb468e8aee81cf08cc17840e18072002a013c6b7004d03462b980e2818f172c42483fe8187259464b898e81770eec03840978122015c5c84081854a359a015c02b148901de34181c880d701c426980bb00d501c603880670dd101c60388081155601dc19b408180e2448c2a68301010101c62ff802500ee4642019d19500e2025c01d80c70066002c15481bf037a009406185cb0d8a042c6e68d3f034213cc2f493ff08761f5430387a3032645a422989f107d60554a0d40c780e2009403880970076002c03880970076031c1ce80770329031e91081bf00d5025e03894050a9a038403f4071806601c4a0291150a9a140c03f85fd0746134c4f98b371b0a02bc2f185bd0b5a10ec27b8b73012e1484073899f073a3f6c0638eb080e3006403880d107720b2c8d9881d03ea) (ReplayFast.packedGroup 6 0xb5404580670a2601fe00e826b028e01fc02a86a50ed2048c4d04093804a00ac072404d804a00ac0264017804a00ac00b8e95009b42140724017809a145c00b40558032030a00bc025037e024c036802b02ea005c033807f0a2a05ec0b2817702fe05e402a90630322034c44f892d05be02da00bc025037e06f403686050032005c061832e812700ac026808b804a145c072404d80ce01fc201816b009901b6012802b00da021601c817e80db009403682d5012a0d7c015806702ea02140be816501920e1c06d81292069021601282d506be0254033802b00da039404280f900ba007c6f24085804a01b401580e500ce024c08b406d8a2e037a02ac12900a900ae01282d5010a00ac04586ed00da049408589a1024617645b1854b169101b6012808b00da022c01580850dda15744d081a90229022e012802b010a1b1c2ae8b3b134617cc04e8b590026046421d808b16de147c85d85d50fbe1c1c11f89f6811700940938b77013a2d640098119004611c404f83a3004a02745ac80130046148459d8085023213d45c08675011617cc2ae82d500b6361c46787d5056a446405d854f0d3607d4099409f804a2cec042809d16b2004c08c8b810cea50b204ecb65004a021459d808b0056268c2ae809f170219740558b6f024e0272055c473087613ec33f85f30d8e147c85d85d50fbe43e483287070f7649a4977823d056602aa04fc0250aba027a045c02b13462cec04282d515da47d40458b5913c2417a04fc11f013b18dc5bb408b804a2bb459d85f300262e0408c867521a900ae0128085003200ac5768b3b056e2d9427a808b16b2004c5c0867502ae46e44fb408b805602145b28019013900ae0128019010a0b5433186ed01162ce456e801300562cbc02d848f1661022e04286ed013e208481f80ad011602c4075837316c502c6012806d821a01b2056c025013e208481f90f910524464042855d103202b408f94a516bd02b637680eb0a1e27d204fc085013e02b401286630aba047c02d85d70daa0e44571863715cd02b6376809f09f619fc16a80eb005602b204fc66300b6175c36a808b804a0b541c88a79002603aa042c2d5011e198c04580dd01720adc042809f011e462402d409f804a049c0688125017a023c3628827235e046c2388022810b021404785d10172027c08d81b3019d022e08d808f0cc6027c00c808b072a04dc058949f00b504de04f869d011e006404583950bb21c6401140b1804a02c400980bc813b0274576406d804a00cc077806c82670b2c32592f5066104c62698070812f04845bb403b830a060417e4037804a025a01ac035007600da090c025028204e492b813080a3014409040bb80a202ea08bc051022d01be028806e825f014410640af80a202ba095c05103e1039e02880e681d70144075412980a2088208dc05116cd025e028809681970144065411980a2052a011c0510045042e028822481ff01440b040dd80a2037204dc0510135038e028820281c301443f640db80a20c9206ac0510855034e02881a281a301445bc40cf80a227e2064c0510785031e02883be818701441e040bd80a22e0a05cc05115dd02c60288b5a813f014459e408f80a22e12046c05114a1022e02889a4810b01445b8408180a22d3202fc05100bd01fe0be809e80ef007497580f280e300940a885152622144c0ba80e5046e00d46ba84df17460d8c9b98507001e0244161813f00e201dc9e4839f030e036c0bc40778102039403f8d0500ed02062d885b901ed01fe18f832301a501de20a80ff08f501c60c0818526aa085a028c02500a101ae1d091f50186061a01dc1bf017900de01a802502fe157408f806d176100d601280388063046c0e24019804a006401880cf01c100c601282cb073a00641258081019e00cc02580310d7e071408c80b080630064125839d010200cc025801305961a3c0188049274a04dc19a40338216136c0bf4025811a00cc035803b00e20e8c03f808b004a00d45a08b3f011e29048cf80c9154100d6046807f00d600ec04580250d1201dc02d8661006a2cc45e98b5f086e03445ae83db010a031c2ae9223006d00d603f808d006601ac01d808b004a1a2402d85cb0872055c01a802b233e019ca49408b811a00cc02d89dd15be2b8c2b58adc80ef01ac02d8077169e2cbc59f856b13d501de06a80250bca1484046806b007601c41d1805b00fe172c341807702ae02e40458b2c80ef023402d8b31086e13f41c080770aba038c5ae40b98cc210e40ab80b927c503562f28521011a00cc03580710746016c03f85cb08b6058c5e98b2d165e055c21c866127c61a0c05cc03506d64faa035c06b011b01fc3778b4d031201fc02d812b0dde18ca03fc5c116c901ae0358024800b2bb459d800516c9016e06a807f178201445d3803315b6016c501407f80fe28f405c8adb1636023458f407f82520094094807f153a03545958239233d01fe58d80b90602179c58f8a9d0cc2035459580b915b6169403f8b1c825303540288b2a8173035405c8b2a81ab1b5c094812f037e0352097c06d1651035606a81bd00e5016e02d8b9281f3002c0ac8def01f1048e52683951701030e97c80c282430894037812904ea2ecc76c40c18872030208dc15f02fd033e0de81bf003202f402480cf0a32040c07241178786034e858801c8177)) (q (ReplayFast.packedGroup 6 0xc06584c514d200e4021865b00b610e4003810509f2286a003c0250012000c00080170a2a024453480390086196c065801308e21314003805b071a003c10b81871966074c0a98071001a4ecc26887d30f6a0044242855d07aa033409f8b6e802f0004001838d000a002c004801581d20712005c0250a2e144c00582c30a8a099c03a4009804a00140818109000200240878045006601d40828113000e016c001838d00ce529c262843109a245f407b80d3002a074c08c802302164c041098b6e80130094002810900060e34000800901f6145c28980170015002601280050206000c1c680070212000400c8009038a061c0248153003604b400b84d501aa191c07380e10eb6040200dc02500060e340038009030e054c00281030212071402480010032016c268805f01a601c4659811901d6039c06080ba80130094033800502060064077805501b600cc74a801a800b0094001838d0002001403180fb020e001c28b80670012144c00582c30a8a005c8cf825f008a01840b680cb0026010c129903904ba13d44c94005804a001c001838d000203940aa814f000a0b14161801d004e00e4076401d803a038a00fc0cd01c500160128003071a05540728149000208ec002803300b203bc01c8030800b0094072800100060e3411d800702aa053c2ae8005028600460128003000203bc04880cb098a016c534801308e20f1c00e80e315da00444d18b6f0bb6090409086c127c5007600180cd0195004e00181e316c9001601280e500060e340038155029e016c0e281bd037e04f43048165004a000c1c6800702aa053c09780cb00861bb40024007804a000c1c68001000e0b0c2a28013022605b4052804500ea00cc00e807b02ba05ec0e2401d8002001c00980a3058625f401d40138002000c1c680070a8a0b0c009826726a20872009c0250002004c044808721fa028400f8003071a001c2a282c30186007407d8075002e097c116817302763724198401d804a004c05080210002000c1c680070a8a0b0c0c180e5027a02d411d81ed253211740e24013804a000405381bf0122030c012933f014e06fc0e28001012247cc00380db0302009400082c300060e3418a8cb305fa0194038869b0672129c00d4007804a00040148007004a00a40098003071a000406381f9240a05ec00e40298002035401b80e31a3a000401b864701aa03fc23887d70175005e12f8cb280070094000805b0006005c01480190736024403181bf023203d487e81530132008a014c05b002e175c0018029017a2d8c5a4854b167100a600180eb0006046400b865700b6175c36a882121f200a4a10808080531bb400bcb4b011e000c5c0867516ca016ca2589f68023147c290809716dd000e01280030102004c069809a8007000c000801115da01f45b24011804a001e0598091037e01ca001c05b0006304c5964003804a000c009800716821fac59f40078b2a471c68f8b4e8007009402c8001074619b41da80030b2a2a92000c001004a0234100801300690006012802b00020394012802b0a2605fc22c805b02160464011896900bd00060088001002e009401580670a2e14540be816502ea05fc8e8812f000e015406d801b825201bc7664007804a05f40b28517005605d409780670a2a05fc0bb82d50c0a47d4094889e8003004400b806d00560b54023804b1b4a006c014832b000244f401e400180560154033802d00ba000474e8e991d361aac12880bc80030094016804d030a019c02e813500560b540038edf1dba39540348c7500021aac20e8227005e16ec8304007800e063c2458e451d123a1405f8e75005e010401f404d80ce01740c3805101b232940c78e7305ba39ea016c06702e205bc0288007091601340168e8f05be391a016c16f02e204d4016804e809b393475d804d1d2101460788ec6809f05c475d8e4b05c63a8413281c4805b01b4180802b009a395c7298e491bfe1aac20e8227008200b406290c0809b00ac01782df01fa3b147648dd5007d00a616a8da500ce005c014804d01e605c402780f10336393c16f8ebc809b019c01e86cf29560d2201ec025007900a6012806700da00a431f869b000e3a6c01ec14d038900a616a8da500ce00a40b88e9501e500a600b806d05aa020c1fb8231058e0064a5580db1d25006e008801700960b546d2813500ce02a401e801b01e605c40b7804f0052035c02681af1de60b7c7e2404d80da0c0401580531fda3f2c7f586ab083a3302014c199032e015c78c401b80ce0b5402a801b0d9e47dc1d08d35033236ea00dc02b0022015405482d51b4a019c0258047002e00a40cc81c500360132014c1c500aa0b5400d81291059006e012823126ba252c01480210035001e003812a809700440258025028a134409682d500da047408884ab005612842538047002e144c74a80af089201ac0b7805080d700940158175025e0614028c06b07d204a4028406b825201360378068809700440a2802b008e01b416a91bd274a007c03380791aea379403b8055247a4f4c0354047804a021200bc02500560b54a09801300e205fa008c2d5002e01340088047038a04c45d14047804a06f4023803322190076033801c80234214012804d002e03ec023810700da012c008802b05aa019c03f404d804a005c04980fb00da041c025804d0056) (q (ReplayFast.packedGroup 1 0x19c1338c9d05860034a5340078002000c1c68005001600240038015001b00940048003000200e406a8037003d001e01280090002005c28a80910026) (ReplayFast.packedGroup 0 0x70002000c1c680050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30108 : (runProg 6 (evenMask 217) (s30108,get4 s30108 0) p30108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h110 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30108 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3808,Z7578,(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z5250 u87 87) u102 102) u109 109),Z941,Z941⟩,⟨(R Z1814 u103 103),(R (R Z5764 u106 106) u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u64 Z2876 64),Z6714,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4236 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,Z5404,Z1128,Z1128⟩,⟨Z2145,Z5986,Z2145,Z2145⟩,⟨(R u57 Z3012 57),Z6925,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4458 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5547 u106 106),Z1341,Z1341⟩,⟨(R u15 Z2421 15),Z6210,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3331,Z7096,Z3331,Z3331⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5091 u103 103),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1487,(R (R (R Z5650 u32 32) u96 96) u126 126),Z1487,Z1487⟩,⟨Z2704,Z6454,Z2704,Z2704⟩,⟨Z3596,Z7304,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7667,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5290 u87 87) u109 109) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R Z5791 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2911 u128 128),Z6781,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4283 u109 109),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1208 u32 32),(R (R (R Z5433 u32 32) u96 96) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2219,Z6042,Z2219,Z2219⟩,⟨(R u64 Z3065 64),Z6948,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4499 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1375,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1375,Z1375⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6270,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,Z7177,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5124 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5678 u102 102) u126 126),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,Z7381,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3891,Z7738,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z5832 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2936 121),Z6876,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4372 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R (R Z5462 u103 103) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,Z6084,Z2240,Z2240⟩,⟨(R Z3104 u128 128),Z6989,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4620,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1403,Z1403⟩,⟨Z2608,Z6326,Z2608,Z2608⟩,⟨Z3493,Z7197,Z3493,Z3493⟩⟩,⟨⟨Z811,(R Z5193 u87 87),Z811,Z811⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5707 u102 102) u126 126),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2748 117),Z6570,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3721,Z7432,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4170,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,(R (R Z5365 u103 103) u109 109),Z1098,Z1098⟩,⟨(R Z2052 u48 48),(R Z5868 u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2952 57),Z6907,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,(R (R Z5512 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2306,Z6146,Z2306,Z2306⟩,⟨Z3257,Z7038,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z680 78),(R Z4704 u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1443 u96 96),(R (R (R Z5628 u32 32) u96 96) u109 109),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2668,Z6390,Z2668,Z2668⟩,⟨Z3568,Z7262,Z3568,Z3568⟩⟩,⟨⟨Z895,(R Z5231 u87 87),Z895,Z895⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5729 u103 103) u109 109),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2786 117),Z6632,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3776,Z7468,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,Z7588,(R u1 Z15 1)⟩,⟨(R Z964 u87 87),(R (R (R Z5266 u87 87) u103 103) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1818,(R Z5776 u106 106),Z1818,Z1818⟩,⟨Z2891,Z6724,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z207 65),(R Z4244 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,Z5409,Z1146,Z1146⟩,⟨(R Z2161 u46 46),Z6004,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3026 121),Z6930,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,Z5556,Z1349,Z1349⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6222,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3351,Z7108,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z706 15),Z5097,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1498,(R (R Z5654 u102 102) u103 103),Z1498,Z1498⟩,⟨Z2710,Z6468,Z2710,Z2710⟩,⟨Z3620,Z7332,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7679,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z5305 u87 87) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5795 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2921 57),Z6790,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,Z4302,Z281,Z281⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5438 u32 32) u96 96),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨(R u64 Z3071 64),Z6957,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z546,(R Z4538 u103 103),Z546,Z546⟩,⟨Z1381,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),Z1381,Z1381⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6286,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,Z7181,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5128 u102 102) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1566,(R (R Z5686 u102 102) u109 109),Z1566,Z1566⟩,⟨(R u53 Z2735 53),Z6536,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,Z7395,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4128,Z7773,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R Z5836 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2940 121),Z6888,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4408,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z5473 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z6102,Z2246,Z2246⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6999,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4634 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1418,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1418,Z1418⟩,⟨Z2613,Z6338,Z2613,Z2613⟩,⟨Z3500,Z7217,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5200 u87 87) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5714 u103 103) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2754 53),Z6584,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,Z7439,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4180,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z5379 u106 106),Z1105,Z1105⟩,⟨(R u112 Z2076 112),Z5927,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2956 57),Z6911,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R Z5517 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2320 u46 46),Z6170,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3261 u128 128),Z7050,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z684 78),Z4711,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1450,(R (R Z5638 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2680,Z6406,Z2680,Z2680⟩,⟨Z3578,Z7276,Z3578,Z3578⟩⟩,⟨⟨Z908,(R (R (R (R Z5237 u32 32) u87 87) u96 96) u106 106),Z908,Z908⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5744 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2809 53),Z6644,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3784,Z7477,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,Z7602,(R u65 Z20 65)⟩,⟨(R Z969 u87 87),(R (R Z5272 u87 87) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1828 4),(R (R Z5781 u106 106) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2898,Z6740,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4261 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R Z5418 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2196,Z6022,Z2196,Z2196⟩,⟨(R u121 Z3036 121),Z6936,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4467 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1364,Z5573,Z1364,Z1364⟩,⟨(R u112 Z2489 112),Z6236,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1507,(R (R Z5659 u102 102) u103 103),Z1507,Z1507⟩,⟨Z2716,Z6484,Z2716,Z2716⟩,⟨Z3644,Z7350,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,Z7694,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5319 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5813,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2928 57),Z6826,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z304,(R Z4324 u102 102),Z304,Z304⟩,⟨(R Z1234 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨Z3088,Z6968,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z555 4),(R Z4552 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,(R (R (R (R Z5600 u32 32) u96 96) u103 103) u109 109),Z1389,Z1389⟩,⟨Z2582,Z6306,Z2582,Z2582⟩,⟨Z3464,Z7186,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z728 15),(R Z5137 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u15 Z1570 15),(R (R Z5696 u102 102) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u117 Z2739 117),Z6546,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3707,Z7405,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4143 u102 102),Z7797,(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5856,Z1995,Z1995⟩,⟨(R u121 Z2944 121),Z6895,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5494,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2273 112),Z6118,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u64 Z3171 64),Z7010,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4676,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1423,(R (R Z5619 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2639,Z6354,Z2639,Z2639⟩,⟨Z3538,Z7232,Z3538,Z3538⟩⟩,⟨⟨Z859,(R (R (R Z5209 u32 32) u87 87) u96 96),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5720 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2758 53),Z6602,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3735,Z7447,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4200 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R Z5388 u126 126),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6917,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4447 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R (R Z5521 u102 102) u103 103),Z1328,Z1328⟩,⟨Z2413,Z6182,Z2413,Z2413⟩,⟨(R u64 Z3269 64),Z7072,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5072 u87 87),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1470,(R (R Z5642 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2693,Z6416,Z2693,Z2693⟩,⟨Z3583,Z7290,Z3583,Z3583⟩⟩,⟨⟨Z915,(R (R (R Z5242 u32 32) u87 87) u96 96),Z915,Z915⟩,⟨Z1776,(R (R Z5750 u103 103) u126 126),Z1776,Z1776⟩,⟨(R u53 Z2819 53),Z6662,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3791,Z7492,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7647,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R (R Z5277 u87 87) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z5785 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2907 u128 128),Z6758,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z228,(R Z4266 u102 102),Z228,Z228⟩,⟨Z1186,Z5428,Z1186,Z1186⟩,⟨Z2212,Z6036,Z2212,Z2212⟩,⟨(R u121 Z3040 121),Z6941,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z517,(R (R Z4482 u102 102) u109 109),Z517,Z517⟩,⟨Z1370,(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),Z1370,Z1370⟩,⟨(R u112 Z2498 112),Z6254,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3376,Z7142,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1531,(R (R (R Z5670 u102 102) u106 106) u126 126),Z1531,Z1531⟩,⟨(R u53 Z2724 53),Z6500,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z7365,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,Z7724,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5329 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z5823 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),Z6839,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4352,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1245 57),(R (R Z5452 u102 102) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2236,Z6076,Z2236,Z2236⟩,⟨(R Z3099 u128 128),Z6980,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4604,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1393,Z1393⟩,⟨Z2601,Z6318,Z2601,Z2601⟩,⟨Z3471,Z7192,Z3471,Z3471⟩⟩,⟨⟨Z758,Z5160,Z758,Z758⟩,⟨Z1592,(R Z5702 u102 102),Z1592,Z1592⟩,⟨(R u117 Z2743 117),Z6558,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3713,Z7420,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4158 u109 109),Z7806,(R u4 Z157 4)⟩,⟨Z1087,(R Z5360 u102 102),Z1087,Z1087⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z6901,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1293,(R Z5506 u126 126),Z1293,Z1293⟩,⟨Z2278,Z6134,Z2278,Z2278⟩,⟨(R u64 Z3221 64),Z7024,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4692,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1435,(R (R (R Z5623 u32 32) u96 96) u126 126),Z1435,Z1435⟩,⟨Z2661,Z6368,Z2661,Z2661⟩,⟨Z3546,Z7245,Z3546,Z3546⟩⟩,⟨⟨Z887,(R Z5219 u87 87),Z887,Z887⟩,⟨Z1726,(R Z5724 u103 103),Z1726,Z1726⟩,⟨(R u53 Z2762 53),Z6612,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3741,Z7461,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4212 u87 87) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z5394 u109 109),Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z5972,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z6921,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4453 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R Z5533 u103 103),Z1337,Z1337⟩,⟨(R u15 Z2417 15),Z6202,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R (R Z3290 u32 32) u48 48) 64),Z7079,(R u64 (R (R Z3290 u32 32) u48 48) 64),(R u64 (R (R Z3290 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u78 Z692 78),Z5082,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1474,(R (R Z5646 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2699,Z6426,Z2699,Z2699⟩,⟨Z3591,Z7298,Z3591,Z3591⟩⟩,⟨⟨Z926,(R (R (R Z5246 u32 32) u87 87) u96 96),Z926,Z926⟩,⟨Z1793,(R Z5757 u106 106),Z1793,Z1793⟩,⟨(R u117 Z2833 117),Z6680,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3801,Z7516,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3809,Z7579,(R u1 Z9 1)⟩,⟨Z942,(R (R (R Z5256 u87 87) u102 102) u126 126),Z942,Z942⟩,⟨Z1815,(R (R Z5765 u106 106) u109 109),Z1815,Z1815⟩,⟨(R u64 Z2877 64),Z6715,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4238 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,Z5405,Z1134,Z1134⟩,⟨Z2151,Z5990,Z2151,Z2151⟩,⟨(R u57 Z3013 57),Z6926,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,(R (R Z4460 u32 32) u96 96),Z436,Z436⟩,⟨Z1344,(R Z5548 u106 106),Z1344,Z1344⟩,⟨(R u112 Z2433 112),Z6212,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5092 u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1495,(R (R Z5651 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2705,Z6460,Z2705,Z2705⟩,⟨Z3599,Z7305,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7670,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z5291 u87 87) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R Z5792 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),Z6783,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z262 78),Z4290,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1221,(R (R Z5434 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2220,Z6044,Z2220,Z2220⟩,⟨Z3068,Z6952,Z3068,Z3068⟩⟩,⟨⟨Z543,(R Z4520 u103 103),Z543,Z543⟩,⟨Z1377,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1377,Z1377⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6272,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7178,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1553,(R (R Z5682 u102 102) u109 109),Z1553,Z1553⟩,⟨(R u53 Z2729 53),Z6522,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,Z7385,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3970,Z7745,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1943,(R (R Z5833 u109 109) u126 126),Z1943,Z1943⟩,⟨(R u121 Z2937 121),Z6884,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4388,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1265 121),(R (R Z5465 u106 106) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z6090,Z2241,Z2241⟩,⟨Z3105,Z6992,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z580 68),(R Z4626 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1404,Z1404⟩,⟨Z2609,Z6328,Z2609,Z2609⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5195 u32 32) u87 87) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5708 u103 103) u106 106),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2750 117),Z6572,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3722,Z7434,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4172,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R Z5370 u103 103),Z1101,Z1101⟩,⟨(R Z2055 u48 48),(R Z5869 u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2953 57),Z6908,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z384,(R (R Z4436 u32 32) u96 96),Z384,Z384⟩,⟨Z1305,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1305,Z1305⟩,⟨(R Z2316 u46 46),Z6150,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3258 u128 128),Z7042,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),Z4706,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1445 u96 96),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2669,Z6394,Z2669,Z2669⟩,⟨Z3574,Z7269,Z3574,Z3574⟩⟩,⟨⟨Z899,(R Z5232 u87 87),Z899,Z899⟩,⟨(R Z1761 u102 102),(R (R (R Z5730 u103 103) u109 109) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2806,Z6634,Z2806,Z2806⟩,⟨Z3778,Z7471,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,Z7597,(R u1 Z16 1)⟩,⟨(R Z966 u87 87),(R (R Z5268 u87 87) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1822 4),(R (R Z5777 u106 106) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2892,Z6725,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4248 u87 87) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1150,Z5411,Z1150,Z1150⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u121 Z3027 121),Z6933,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4464 u32 32) u96 96) u126 126),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1355,(R Z5557 u126 126),Z1355,Z1355⟩,⟨(R u112 (R u110 Z2484 110) 112),Z6224,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3352,Z7115,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z707 15),Z5099,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1499,(R (R (R Z5655 u102 102) u103 103) u109 109),Z1499,Z1499⟩,⟨Z2713,Z6470,Z2713,Z2713⟩,⟨Z3635,Z7337,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7685,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z5308 u87 87) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),Z5802,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2922 57),Z6791,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4310,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1231 u87 87),(R (R Z5439 u32 32) u96 96),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨Z3072,Z6961,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z548 4),(R Z4540 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1384,Z1384⟩,⟨Z2560,Z6294,Z2560,Z2560⟩,⟨Z3422,Z7182,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5130 u102 102) u109 109),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u15 Z1567 15),(R Z5693 u102 102),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2736 53),Z6538,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,Z7400,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4138 u32 32) u96 96),Z7779,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,(R (R Z5837 u109 109) u126 126),Z1982,Z1982⟩,⟨(R u121 Z2941 121),Z6890,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4412,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),Z5476,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u48 48),Z6110,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7001,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4638 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2623,Z6340,Z2623,Z2623⟩,⟨Z3505,Z7218,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R Z5202 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2755 53),Z6590,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,Z7441,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4182 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R (R Z5380 u106 106) u126 126),Z1113,Z1113⟩,⟨(R (R Z2079 u102 102) u103 103),Z5947,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2974 121),Z6912,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,(R (R Z5518 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2321,Z6172,Z2321,Z2321⟩,⟨Z3263,Z7065,Z3263,Z3263⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4714 u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1452,(R (R Z5639 u32 32) u96 96),Z1452,Z1452⟩,⟨Z2690,Z6410,Z2690,Z2690⟩,⟨Z3579,Z7280,Z3579,Z3579⟩⟩,⟨⟨Z911,(R (R (R Z5238 u32 32) u87 87) u96 96),Z911,Z911⟩,⟨Z1765,(R (R Z5745 u103 103) u126 126),Z1765,Z1765⟩,⟨(R u53 Z2810 53),Z6646,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3786,Z7480,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,Z7615,(R u65 Z21 65)⟩,⟨Z970,(R (R Z5274 u87 87) u106 106),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z5782 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2901,Z6742,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4262 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,(R Z5419 u102 102),Z1155,Z1155⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z6937,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,(R (R Z4468 u32 32) u96 96),Z493,Z493⟩,⟨Z1366,Z5576,Z1366,Z1366⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6238,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3359,Z7131,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1509,(R (R (R Z5661 u102 102) u103 103) u126 126),Z1509,Z1509⟩,⟨Z2717,Z6486,Z2717,Z2717⟩,⟨Z3649,Z7351,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,Z7695,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5321,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,(R Z5814 u126 126),Z1865,Z1865⟩,⟨(R u57 Z2929 57),Z6827,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4328 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1235,(R (R Z5443 u102 102) u103 103),Z1235,Z1235⟩,⟨Z2233,Z6070,Z2233,Z2233⟩,⟨Z3092,Z6975,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z557 4),(R Z4556 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1390,Z1390⟩,⟨Z2585,Z6310,Z2585,Z2585⟩,⟨Z3465,Z7189,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5149 u106 106) u109 109),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1571,(R Z5698 u102 102),Z1571,Z1571⟩,⟨(R u117 Z2740 117),Z6548,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3708,Z7408,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4144 u102 102),Z7800,(R u4 Z152 4)⟩,⟨(R Z1070 u87 87),(R (R Z5352 u102 102) u103 103),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1998,(R Z5858 u126 126),Z1998,Z1998⟩,⟨(R u121 Z2945 121),Z6896,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5497 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2274 112),Z6122,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 Z3173 64),Z7013,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z599,Z4679,Z599,Z599⟩,⟨Z1424,(R (R Z5620 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2649,Z6358,Z2649,Z2649⟩,⟨Z3539,Z7235,Z3539,Z3539⟩⟩,⟨⟨Z864,(R (R Z5210 u87 87) u102 102),Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5721 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2759 53),Z6604,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3737,Z7450,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4202 u32 32) u87 87) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,Z5389,Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,Z6918,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4448 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1329,(R Z5523 u102 102),Z1329,Z1329⟩,⟨(R u15 Z2414 15),Z6184,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3275 64),Z7073,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5075 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1471,(R (R Z5643 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2694,Z6418,Z2694,Z2694⟩,⟨Z3585,Z7295,Z3585,Z3585⟩⟩,⟨⟨Z916,(R (R (R Z5243 u32 32) u87 87) u96 96),Z916,Z916⟩,⟨Z1777,(R Z5751 u103 103),Z1777,Z1777⟩,⟨(R u53 Z2820 53),Z6664,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3794,Z7501,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7649,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z5282 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R (R Z5786 u106 106) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2908,Z6761,Z2908,Z2908⟩⟩,⟨⟨(R Z249 u14 14),(R Z4270 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),(R Z5429 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2215,Z6037,Z2215,Z2215⟩,⟨(R u121 Z3041 121),Z6943,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z529,(R (R Z4484 u102 102) u109 109),Z529,Z529⟩,⟨Z1372,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1372,Z1372⟩,⟨(R (R u112 Z2505 112) u128 128),Z6258,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3380,Z7155,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z5121 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u78 Z1532 78),(R (R Z5671 u102 102) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2725 53),Z6502,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,Z7367,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3888,Z7730,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z5331,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R Z5826 u109 109) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),Z6845,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,(R Z4364 u126 126),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5455 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨(R Z3100 u128 128),Z6982,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4606,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R (R (R Z5606 u32 32) u96 96) u103 103) u126 126),Z1394,Z1394⟩,⟨Z2602,Z6320,Z2602,Z2602⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5184,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5703 u102 102) u126 126),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u117 Z2744 117),Z6560,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3716,Z7423,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4160 u109 109),Z7820,(R u4 Z158 4)⟩,⟨Z1088,(R (R Z5361 u102 102) u126 126),Z1088,Z1088⟩,⟨Z2033,(R Z5862 u126 126),Z2033,Z2033⟩,⟨(R u57 Z2949 57),Z6902,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1294,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1294,Z1294⟩,⟨(R u112 Z2285 112),Z6138,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3237,Z7025,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z633 78),Z4694,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1436,(R (R Z5624 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2665,Z6370,Z2665,Z2665⟩,⟨Z3548,Z7248,Z3548,Z3548⟩⟩,⟨⟨Z888,(R (R Z5220 u87 87) u126 126),Z888,Z888⟩,⟨Z1729,(R (R Z5726 u103 103) u109 109),Z1729,Z1729⟩,⟨(R u53 Z2763 53),Z6618,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3756,Z7462,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4220 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R (R Z5395 u109 109) u126 126),Z1125,Z1125⟩,⟨(R (R Z2131 u106 106) u109 109),Z5974,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3003 57),Z6922,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4454 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5538 u103 103),Z1338,Z1338⟩,⟨Z2418,Z6204,Z2418,Z2418⟩,⟨Z3317,Z7083,Z3317,Z3317⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z5083,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1475,(R (R Z5647 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2700,Z6430,Z2700,Z2700⟩,⟨Z3593,Z7299,Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R (R Z5247 u87 87) u102 102) u103 103),Z935,Z935⟩,⟨Z1799,(R Z5758 u106 106),Z1799,Z1799⟩,⟨(R u117 Z2834 117),Z6682,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3803,Z7525,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z7580,(R u1 Z11 1)⟩,⟨Z952,(R (R (R Z5260 u87 87) u103 103) u109 109),Z952,Z952⟩,⟨(R Z1816 u103 103),(R (R (R Z5766 u106 106) u109 109) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2878,Z6716,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),(R Z4240 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,Z5407,Z1135,Z1135⟩,⟨(R Z2157 u46 46),Z5996,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3014 57),Z6927,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,(R (R (R Z4461 u32 32) u96 96) u126 126),Z440,Z440⟩,⟨Z1346,(R (R Z5549 u106 106) u126 126),Z1346,Z1346⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z6214,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5093,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1496,(R (R (R Z5652 u32 32) u96 96) u126 126),Z1496,Z1496⟩,⟨Z2706,Z6462,Z2706,Z2706⟩,⟨Z3603,Z7307,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7671,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z5302 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5793 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),Z6786,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z268 78),Z4294,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1224,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1224,Z1224⟩,⟨Z2221,Z6046,Z2221,Z2221⟩,⟨(R u64 Z3069 64),Z6953,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4524 u103 103) u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1378,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1378,Z1378⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6282,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5126 u32 32) u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1564,(R (R Z5684 u102 102) u109 109),Z1564,Z1564⟩,⟨(R u53 Z2731 53),Z6524,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,Z7386,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4122 u87 87),Z7756,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R Z5834 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2938 121),Z6885,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4392 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R (R Z5471 u106 106) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6996,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4628 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2610,Z6330,Z2610,Z2610⟩,⟨Z3496,Z7200,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5196 u87 87) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1659,(R (R (R Z5709 u103 103) u106 106) u109 109),Z1659,Z1659⟩,⟨(R u117 Z2752 117),Z6580,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3724,Z7435,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4174,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R Z5372 u103 103),Z1103,Z1103⟩,⟨(R Z2056 u48 48),(R Z5871 u126 126),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2954 57),Z6909,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z387,(R (R (R Z4437 u32 32) u96 96) u109 109),Z387,Z387⟩,⟨Z1308,(R (R Z5515 u32 32) u96 96),Z1308,Z1308⟩,⟨(R Z2318 u46 46),Z6158,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3259 u128 128),Z7047,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4708,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1446 u96 96),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2671,Z6402,Z2671,Z2671⟩,⟨Z3575,Z7272,Z3575,Z3575⟩⟩,⟨⟨Z901,(R (R (R (R Z5235 u32 32) u87 87) u96 96) u102 102),Z901,Z901⟩,⟨(R Z1762 u106 106),(R (R Z5731 u103 103) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2807 53),Z6636,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3780,Z7472,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7599,(R u1 Z17 1)⟩,⟨Z967,(R (R (R Z5269 u87 87) u106 106) u109 109),Z967,Z967⟩,⟨(R u4 Z1825 4),(R Z5779 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2895,Z6728,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z212 65),(R Z4252 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,Z5412,Z1151,Z1151⟩,⟨Z2193,Z6010,Z2193,Z2193⟩,⟨(R u121 Z3028 121),Z6934,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4465 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,(R (R Z5564 u109 109) u126 126),Z1358,Z1358⟩,⟨(R u112 Z2485 112),Z6226,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z708 15),Z5101,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1500,(R (R Z5657 u102 102) u103 103),Z1500,Z1500⟩,⟨Z2714,Z6474,Z2714,Z2714⟩,⟨Z3641,Z7340,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,Z7688,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5310 u87 87) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z5807,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2926 57),Z6803,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4318 u32 32) u96 96),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5440 u32 32) u96 96),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2225,Z6058,Z2225,Z2225⟩,⟨Z3076,Z6964,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z551 4),(R Z4542 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1387,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1387,Z1387⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨Z3424,Z7183,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z724 15),(R Z5134 u102 102),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1568,(R Z5694 u102 102),Z1568,Z1568⟩,⟨(R u117 Z2737 117),Z6542,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,Z7401,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4140 u32 32) u96 96),Z7784,(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R Z5349 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z5854,Z1984,Z1984⟩,⟨(R u121 Z2942 121),Z6891,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4416 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),(R Z5479 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u48 48),Z6112,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7006,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4644 u109 109) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2634,Z6342,Z2634,Z2634⟩,⟨Z3530,Z7222,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),(R Z5203 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5716 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2756 53),Z6592,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,Z7444,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4190 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5382 u109 109),Z1114,Z1114⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u121 Z2976 121),Z6914,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4445 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1325,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1325,Z1325⟩,⟨Z2401,Z6174,Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z7068,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5060 u32 32) u87 87) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1455,(R (R Z5640 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2691,Z6412,Z2691,Z2691⟩,⟨Z3581,Z7281,Z3581,Z3581⟩⟩,⟨⟨Z913,(R (R (R (R Z5239 u32 32) u87 87) u96 96) u109 109),Z913,Z913⟩,⟨Z1770,(R Z5747 u103 103),Z1770,Z1770⟩,⟨(R u53 Z2817 53),Z6654,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3787,Z7486,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7633,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5275 u87 87) u106 106) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5783 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2904,Z6749,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4263 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5420 u103 103),Z1182,Z1182⟩,⟨Z2207,Z6033,Z2207,Z2207⟩,⟨(R u121 Z3038 121),Z6938,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4472 u102 102) u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1367,(R Z5579 u126 126),Z1367,Z1367⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6246,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3373,Z7134,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1518,(R (R Z5667 u102 102) u106 106),Z1518,Z1518⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,Z7362,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,Z7702,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z5815,Z1871,Z1871⟩,⟨(R u121 Z2930 121),Z6834,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4336,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R (R Z5444 u102 102) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,Z6072,Z2234,Z2234⟩,⟨Z3094,Z6976,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z560 4),(R Z4592 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1391,Z1391⟩,⟨Z2598,Z6312,Z2598,Z2598⟩,⟨Z3467,Z7190,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5155 u106 106) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u15 Z1572 15),(R Z5699 u102 102),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u117 Z2741 117),Z6550,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3710,Z7414,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4148 u103 103),Z7801,(R u4 Z153 4)⟩,⟨Z1076,(R (R Z5353 u102 102) u106 106),Z1076,Z1076⟩,⟨Z2001,Z5859,Z2001,Z2001⟩,⟨Z2946,Z6898,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,Z5498,Z1288,Z1288⟩,⟨(R u112 Z2275 112),Z6126,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3183 u46 46),Z7016,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z614 15),Z4680,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1429,(R (R Z5621 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2658,Z6362,Z2658,Z2658⟩,⟨Z3540,Z7236,Z3540,Z3540⟩⟩,⟨⟨Z882,(R (R Z5212 u87 87) u106 106),Z882,Z882⟩,⟨Z1712,(R Z5722 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2760 53),Z6606,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3738,Z7456,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4204 u32 32) u87 87) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R Z5391 u109 109),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z5966,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),Z6919,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4450 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z5526 u102 102),Z1335,Z1335⟩,⟨Z2415,Z6188,Z2415,Z2415⟩,⟨(R u64 (R Z3285 u48 48) 64),Z7076,(R u64 (R Z3285 u48 48) 64),(R u64 (R Z3285 u48 48) 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5076 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1472,(R (R Z5644 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2697,Z6422,Z2697,Z2697⟩,⟨Z3586,Z7296,Z3586,Z3586⟩⟩,⟨⟨Z917,(R (R (R Z5244 u32 32) u87 87) u96 96),Z917,Z917⟩,⟨Z1782,(R (R Z5752 u103 103) u126 126),Z1782,Z1782⟩,⟨(R u53 Z2821 53),Z6666,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3799,Z7502,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,Z7664,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R Z5283 u87 87) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5787 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2909 u128 128),Z6770,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z4278,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1205,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1205,Z1205⟩,⟨Z2216,Z6038,Z2216,Z2216⟩,⟨Z3052,Z6944,Z3052,Z3052⟩⟩,⟨⟨Z535,(R Z4491 u102 102),Z535,Z535⟩,⟨Z1373,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1373,Z1373⟩,⟨Z2507,Z6260,Z2507,Z2507⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5122 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1534 78),(R (R Z5672 u102 102) u109 109),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2726 53),Z6508,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3680,Z7375,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3889,Z7733,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1023,Z1023⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z5829 u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u121 Z2934 121),Z6866,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4368,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),(R (R Z5456 u103 103) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z6080,Z2238,Z2238⟩,⟨(R Z3101 u128 128),Z6983,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4608,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1396,Z1396⟩,⟨Z2606,Z6322,Z2606,Z2606⟩,⟨Z3473,Z7194,Z3473,Z3473⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5186,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5704 u102 102),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u117 Z2745 117),Z6562,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3718,Z7428,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4166,Z7824,(R u68 Z159 68)⟩,⟨Z1090,(R Z5362 u102 102),Z1090,Z1090⟩,⟨Z2034,(R Z5864 u126 126),Z2034,Z2034⟩,⟨(R u57 Z2950 57),Z6905,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1299,Z1299⟩,⟨(R u112 Z2287 112),Z6140,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3255,Z7028,Z3255,Z3255⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4696,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1441 u96 96),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2666,Z6378,Z2666,Z2666⟩,⟨Z3550,Z7254,Z3550,Z3550⟩⟩,⟨⟨Z890,(R (R (R Z5222 u32 32) u87 87) u96 96),Z890,Z890⟩,⟨Z1734,(R (R Z5727 u103 103) u109 109),Z1734,Z1734⟩,⟨(R u117 Z2780 117),Z6622,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3763,Z7465,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4224 u87 87) u109 109),Z175,Z175⟩,⟨Z1126,(R Z5396 u109 109),Z1126,Z1126⟩,⟨Z2138,Z5978,Z2138,Z2138⟩,⟨(R u57 Z3010 57),Z6923,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4455 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z5539 u103 103),Z1339,Z1339⟩,⟨(R u15 Z2419 15),Z6206,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5087,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1476,(R (R (R Z5648 u32 32) u96 96) u126 126),Z1476,Z1476⟩,⟨Z2701,Z6440,Z2701,Z2701⟩,⟨Z3594,Z7301,Z3594,Z3594⟩⟩,⟨⟨Z938,(R (R (R Z5248 u87 87) u102 102) u106 106),Z938,Z938⟩,⟨Z1805,(R (R Z5759 u106 106) u126 126),Z1805,Z1805⟩,⟨(R u117 Z2843 117),Z6702,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3805,Z7528,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7586,(R u1 Z12 1)⟩,⟨Z958,(R (R Z5265 u87 87) u103 103),Z958,Z958⟩,⟨(R Z1817 u103 103),(R (R Z5767 u106 106) u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u64 Z2879 64),Z6721,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4242 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,Z5408,Z1141,Z1141⟩,⟨(R Z2159 u46 46),Z5998,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3015 57),Z6929,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4462 u32 32) u96 96) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,(R Z5550 u106 106),Z1347,Z1347⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6221,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3341,Z7107,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z699 78),(R Z5094 u109 109),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,(R (R (R Z5653 u102 102) u103 103) u106 106),Z1497,Z1497⟩,⟨Z2709,Z6464,Z2709,Z2709⟩,⟨Z3613,Z7317,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7675,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5303 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),(R (R Z5794 u109 109) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2920 57),Z6787,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z277 u102 102),Z4298,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5437 u32 32) u96 96),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2222,Z6050,Z2222,Z2222⟩,⟨(R u64 Z3070 64),Z6956,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4536 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1379,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1379,Z1379⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6284,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,Z7180,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5127 u102 102) u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1565 15),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u53 Z2732 53),Z6526,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3689,Z7389,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4126,Z7760,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5346 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1948 u46 46),(R (R Z5835 u109 109) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2939 121),Z6886,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4406,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z5472 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6094,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6998,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4632 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1417 u32 32),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2611,Z6332,Z2611,Z2611⟩,⟨Z3498,Z7212,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z840 65),(R Z5199 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5713 u103 103) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2753,Z6582,Z2753,Z2753⟩,⟨Z3725,Z7438,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4175,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1104,(R Z5376 u106 106),Z1104,Z1104⟩,⟨(R u112 Z2073 112),Z5923,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2955 57),Z6910,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,(R (R Z5516 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2319 u46 46),Z6162,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3260 u128 128),Z7048,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4709,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1447,Z1447⟩,⟨Z2677,Z6404,Z2677,Z2677⟩,⟨Z3577,Z7275,Z3577,Z3577⟩⟩,⟨⟨Z905,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),Z905,Z905⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5738 u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2808 53),Z6642,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3782,Z7476,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,Z7600,(R u1 Z18 1)⟩,⟨(R Z968 u87 87),(R (R Z5271 u87 87) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1827 4),(R Z5780 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2897,Z6733,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R Z5417 u126 126),Z1153,Z1153⟩,⟨Z2194,Z6018,Z2194,Z2194⟩,⟨(R u121 Z3029 121),Z6935,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4466 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1363,(R Z5565 u109 109),Z1363,Z1363⟩,⟨(R u112 Z2487 112),Z6234,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3355,Z7123,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5102 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1505,(R (R Z5658 u102 102) u103 103),Z1505,Z1505⟩,⟨Z2715,Z6482,Z2715,Z2715⟩,⟨Z3642,Z7341,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,Z7691,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5314 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z5812 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4320 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5441 u32 32) u96 96) u126 126),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2228,Z6060,Z2228,Z2228⟩,⟨Z3086,Z6965,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4548 u103 103) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1388,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1388,Z1388⟩,⟨Z2581,Z6302,Z2581,Z2581⟩,⟨Z3462,Z7185,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5136 u102 102) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1569 15),(R Z5695 u102 102),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u117 Z2738 117),Z6544,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,Z7404,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4142 u102 102),Z7788,(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,(R Z5855 u126 126),Z1986,Z1986⟩,⟨(R u121 Z2943 121),Z6892,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4421 u32 32) u96 96) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),(R (R Z5486 u109 109) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u48 48),Z6114,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7009,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4674,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1422,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1422,Z1422⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3531,Z7224,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z5207 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z5717 u103 103) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2757 53),Z6594,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3733,Z7445,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4196 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z5385,Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z5956,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),Z6915,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4446 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1326,(R (R Z5520 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2412,Z6176,Z2412,Z2412⟩,⟨(R u64 Z3266 64),Z7071,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5065 u87 87) u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1469,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1469,Z1469⟩,⟨Z2692,Z6414,Z2692,Z2692⟩,⟨Z3582,Z7284,Z3582,Z3582⟩⟩,⟨⟨Z914,(R (R (R Z5241 u32 32) u87 87) u96 96),Z914,Z914⟩,⟨Z1773,(R (R Z5748 u103 103) u126 126),Z1773,Z1773⟩,⟨(R u53 Z2818 53),Z6656,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3789,Z7490,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7640,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R (R Z5276 u87 87) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R (R Z5784 u106 106) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2906 u128 128),Z6757,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z225,(R (R Z4264 u32 32) u96 96),Z225,Z225⟩,⟨Z1183,Z5422,Z1183,Z1183⟩,⟨Z2210,Z6034,Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z6940,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4480 u102 102),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1368,(R Z5584 u126 126),Z1368,Z1368⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6250,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3375,Z7135,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5118 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5669 u102 102) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u53 Z2722 53),Z6497,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,Z7364,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,Z7715,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5328 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z5816 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2931 121),Z6837,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4340 u109 109),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5446 u102 102) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨Z3098,Z6979,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z561 4),Z4600,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1392,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1392,Z1392⟩,⟨Z2599,Z6316,Z2599,Z2599⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z731 15),(R Z5156 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1573 15),(R (R Z5700 u102 102) u126 126),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u117 Z2742 117),Z6552,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3712,Z7417,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4156,Z7805,(R u4 Z154 4)⟩,⟨Z1082,(R Z5357 u102 102),Z1082,Z1082⟩,⟨Z2003,(R Z5860 u126 126),Z2003,Z2003⟩,⟨(R u57 Z2947 57),Z6899,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1289,(R Z5501 u126 126),Z1289,Z1289⟩,⟨Z2276,Z6130,Z2276,Z2276⟩,⟨Z3211,Z7020,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z615 15),Z4684,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1430,(R (R Z5622 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2660,Z6364,Z2660,Z2660⟩,⟨Z3543,Z7238,Z3543,Z3543⟩⟩,⟨⟨Z885,(R Z5217 u87 87),Z885,Z885⟩,⟨Z1723,(R (R Z5723 u103 103) u126 126),Z1723,Z1723⟩,⟨(R u53 Z2761 53),Z6610,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3739,Z7458,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4208 u87 87) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R Z5392 u109 109),Z1123,Z1123⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z6920,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4452 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R (R Z5530 u102 102) u126 126),Z1336,Z1336⟩,⟨(R u15 Z2416 15),Z6194,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7077,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5079,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1473,(R (R (R Z5645 u32 32) u96 96) u126 126),Z1473,Z1473⟩,⟨Z2698,Z6424,Z2698,Z2698⟩,⟨Z3589,Z7297,Z3589,Z3589⟩⟩,⟨⟨Z924,(R (R (R (R Z5245 u32 32) u87 87) u96 96) u126 126),Z924,Z924⟩,⟨Z1789,(R (R Z5753 u106 106) u109 109),Z1789,Z1789⟩,⟨(R u53 Z2822 53),Z6678,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3800,Z7509,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,Z7665,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z5286 u87 87) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R (R Z5788 u106 106) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2910 u128 128),Z6777,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4282 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1207 u32 32),(R (R (R Z5432 u32 32) u96 96) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,Z6040,Z2217,Z2217⟩,⟨(R u64 Z3058 64),Z6946,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4496 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1374,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z1374,Z1374⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z7176,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5123 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1543 78),(R Z5675 u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2727 53),Z6510,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3682,Z7380,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3890,Z7735,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z5830 u109 109) u126 126),Z1931,Z1931⟩,⟨(R u121 Z2935 121),Z6872,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4370 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1251 57),(R Z5461 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2239,Z6082,Z2239,Z2239⟩,⟨(R Z3103 u128 128),Z6986,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4616 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1398,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1398,Z1398⟩,⟨Z2607,Z6324,Z2607,Z2607⟩,⟨Z3489,Z7196,Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5189,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5705 u102 102) u126 126),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u117 Z2747 117),Z6564,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,Z7431,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4167,Z7846,(R u68 Z160 68)⟩,⟨Z1093,(R Z5364 u103 103),Z1093,Z1093⟩,⟨Z2046,(R Z5866 u126 126),Z2046,Z2046⟩,⟨(R u57 Z2951 57),Z6906,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨(R Z2292 u106 106),Z6142,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3256,Z7034,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z679 78),(R Z4703 u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1442 u96 96),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2667,Z6382,Z2667,Z2667⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩,⟨⟨Z892,(R Z5229 u87 87),Z892,Z892⟩,⟨Z1735,(R (R Z5728 u103 103) u109 109),Z1735,Z1735⟩,⟨(R u117 Z2783 117),Z6630,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3775,Z7466,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4232 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,Z5403,Z1127,Z1127⟩,⟨Z2140,Z5982,Z2140,Z2140⟩,⟨(R u57 Z3011 57),Z6924,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4456 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R (R Z5540 u103 103) u126 126),Z1340,Z1340⟩,⟨(R u15 Z2420 15),Z6208,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5089 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1485,(R (R Z5649 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2703,Z6442,Z2703,Z2703⟩,⟨Z3595,Z7302,Z3595,Z3595⟩⟩,⟨⟨Z940,(R (R Z5249 u87 87) u102 102),Z940,Z940⟩,⟨(R Z1813 u103 103),(R (R Z5763 u106 106) u109 109),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2859,Z6713,Z2859,Z2859⟩,⟨Z3806,Z7549,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30108 ok30108)
