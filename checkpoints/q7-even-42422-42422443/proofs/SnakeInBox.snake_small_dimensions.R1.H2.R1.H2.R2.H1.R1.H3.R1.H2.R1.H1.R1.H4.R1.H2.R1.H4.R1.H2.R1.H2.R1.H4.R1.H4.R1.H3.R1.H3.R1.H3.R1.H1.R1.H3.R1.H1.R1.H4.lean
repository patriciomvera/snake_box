import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s25559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 1080976068271767582) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 6789068428839538032652) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 8560081973902582349860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793767374980) (lf 3506557) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 9298239972726016966702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8043708269824413548682) (lf 5903633721598635327502) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7449927727)) (node (node (lf 1220629) (lf 13825531982) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 8265123232001670463546) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974726248130400632852) (lf 7010483405318030360596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007707)) (node (node (lf 18143888236557) (lf 14630469660) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424628740248) (lf 138554572243056) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332555767885) (lf 8560145016600784257046) (lf 53332555767885) (lf 53332555767885)) (lf 3490079))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 1144034160575987742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289283) (lf 6936669403027247153164) (lf 117111747289283) (lf 117111747289283)) (node (lf 9150666052579048063176) (lf 891809489417191472) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 24740957921293) (lf 112159112134684) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 9371864822732938641460) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 7969687072256372719630) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194345)) (node (node (lf 1237015) (lf 15436128358) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 139651667968076) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384919) (lf 7010609506107596963860) (lf 14564384919) (lf 14564384919)) (lf 8523849849)) (node (node (lf 51129237020685) (lf 1117009263874179100) (lf 51129237020685) (lf 51129237020685)) (node (lf 104466222637210) (lf 9150621000632472748108) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114554583) (lf 738675007458410522) (lf 17114554583) (lf 17114554583)) (lf 3375405))) (node (node (node (lf 122887) (lf 3391845) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 131952938975276) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 6493992581253686394892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 891816086486958140) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044522893318) (lf 136348502523934) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 91277957943849737030778894) (lf 131953610063926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893165199) (lf 6936804512115580141582) (lf 13893165199) (lf 13893165199)) (lf 8121131109)) (node (node (lf 3825410069) (lf 954875280114745420) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 139652204838996) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297584074776) (lf 7010456384819777716246) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3416479)) (node (node (lf 10551816850933027127318) (lf 1080959575597105182) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916399665325) (lf 8412724221582542372950) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 6936714450018637217824) (lf 827491) (lf 827491)) (lf 3522869))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90067113590792198824411146) (lf 8264979110216524578862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270277) (lf 8560136003903971360780) (lf 14564270277) (lf 14564270277)) (lf 8389500973)) (node (node (lf 11879456911) (lf 12080021509) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 9298276005921082507318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080987069697327304) (lf 6936651393026784149524) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 1892567)) (node (node (lf 1269787) (lf 138546786844700) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 125359358771296) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765696388745191374874) (lf 7010510428015306260502) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3162383)) (node (node (lf 123156108083344) (lf 1135009369000722462) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705567) (lf 101161714286648) (lf 69823216705567) (lf 69823216705567)) (node (lf 129757741613220) (lf 8560136014899087638560) (lf 129757741613220) (lf 129757741613220)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 1080977167783411742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 111063963566275) (lf 7969660049559096819724) (lf 111063963566275) (lf 111063963566275)) (node (lf 108807751488355205487591464) (lf 7231916401692590342182) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 102266661453876) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 7010438366023221690382) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175194343)) (node (node (lf 83417800140907063963435012) (lf 14362001413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961228892078224) (lf 9371954898024021098554) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14497259668) (lf 720657310414012436) (lf 14497259668) (lf 14497259668)) (lf 8389566525)) (node (node (lf 33537051025429) (lf 16107044892) (lf 33537051025429) (lf 33537051025429)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 972859989058846742) (lf 68725987057693) (lf 68725987057693)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1144046255204073502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 8559982881516640485388) (lf 125908377247941) (lf 125908377247941)) (node (lf 9150666052579047833768) (lf 846777891189915704) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 81000833945388945089052676) (lf 94567060045854) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 7600896327959819272246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 6936696425724523053070) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507057856689)) (node (node (lf 84023517546404981246148614) (lf 16107233392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 126457662455886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761479) (lf 8560136008302017871892) (lf 1761479) (lf 1761479)) (lf 8523817057)) (node (node (lf 85837127663781805736280076) (lf 1008926169741606940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 8486466157483194499150) (lf 33539064504365) (lf 33539064504365)) (node (lf 139653010899158) (lf 7010591495007622332442) (lf 139653010899158) (lf 139653010899158)) (lf 3408175))) (node (node (node (lf 1171591) (lf 3539301) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 8855355984270085161004) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 7231871351402665394188) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 882809986743828542) (lf 1958059) (lf 1958059))) (node (node (lf 927820697673220230) (lf 11543085061) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524477583) (lf 8043699250522946633782) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101190345) (lf 7010609502809062080526) (lf 15101190345) (lf 15101190345)) (lf 8389566549)) (node (node (lf 5973155865) (lf 1117004866700378188) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 126458199326806) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 6493974572352735019030) (lf 136904298930389) (lf 136904298930389)) (lf 3383707)) (node (node (lf 1318945) (lf 927841584031383582) (lf 1318945) (lf 1318945)) (node (lf 103916332548268) (lf 9298167939321234718810) (lf 103916332548268) (lf 103916332548268)) (node (lf 59930430971941) (lf 747685505248051232) (lf 59930430971941) (lf 59930430971941)) (lf 3473719))) (node (node (node (lf 1384583) (lf 3473779) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 972854491500707852) (lf 15638143177) (lf 15638143177)) (lf 16175177933)) (node (node (lf 1187981) (lf 1026919680013271092) (lf 1187981) (lf 1187981)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069697294480) (lf 5903651739295679725588) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 8121032793)) (node (node (lf 50029725442059) (lf 12080021532) (lf 50029725442059) (lf 50029725442059)) (node (lf 94300641405253634983526424) (lf 138553498501216) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698504347) (lf 6936804516513626652694) (lf 14698504347) (lf 14698504347)) (lf 3227925)) (node (node (lf 2885984291) (lf 14227767326) (lf 2885984291) (lf 2885984291)) (node (lf 69823216607263) (lf 5460875833932270125068) (lf 69823216607263) (lf 69823216607263)) (node (lf 13208364209916567371814) (lf 855771896305139744) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3277117)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 1035944469373550622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 46734412128323) (lf 5903633720499123699724) (lf 46734412128323) (lf 46734412128323)) (node (lf 136905372803303) (lf 828753597075750950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 119858847760436) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285601103884) (lf 8559964868217642598414) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911055)) (node (node (lf 99516071190675) (lf 14630469639) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 117661435084876) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 7010510426915794632724) (lf 1761367) (lf 1761367)) (lf 2072812)) (node (node (lf 51131384569883) (lf 954875276826345500) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 9298113888429124780108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 6125039693076896153626) (lf 68725718491165) (lf 68725718491165)) (lf 3260709))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 102266124582956) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 6789122472035066576908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 893003) (lf 8560145035292481929272) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 245765) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 9150422830154240180278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695943) (lf 720654011879129102) (lf 1695943) (lf 1695943)) (lf 958563)) (node (node (lf 963870386017198214) (lf 16912449541) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103915996881045) (lf 139651802185806) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 891794096254402580) (lf 1777753) (lf 1777753)) (lf 8389533793)) (node (node (lf 34636831121435) (lf 1080989262411497500) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860077) (lf 9298194954321929224270) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 7969849208440028119066) (lf 1843297) (lf 1843297)) (lf 3178801))) (node (node (node (lf 598023) (lf 3457383) (lf 598023) (lf 598023)) (node (lf 15637881001) (lf 7600878309163263246382) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 7231916387398939181068) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 891820484533469252) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 963864887317676076) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 8043708257722201391158) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174932113) (lf 855762000700489742) (lf 16174932113) (lf 16174932113)) (lf 7852433461)) (node (node (lf 14563877015) (lf 1144030862041055239) (lf 14563877015) (lf 14563877015)) (node (lf 11437260579116744491030) (lf 139652339056726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9150593986187843240136) (lf 7305631311597431685142) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3260681)) (node (node (lf 10625473221738958618640) (lf 1135007169977434142) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1135011022429913260) (lf 9298276032309361573990) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598382910851810972958756) (lf 792721501521838112) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227961))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 5682263785514463297550) (lf 13893214411) (lf 13893214411)) (lf 15906676909)) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 126456320278586) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 6936669407425293664276) (lf 6107619411) (lf 6107619411)) (lf 13872496542763149099064)) (node (node (lf 120409073868947) (lf 1144014369366392860) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974297) (lf 136354743648356) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057755) (lf 8560117995003019984918) (lf 68725987057755) (lf 68725987057755)) (lf 3227927)) (node (node (lf 93469629776035) (lf 15301640222) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200551833775) (lf 6493893502061884063756) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638257863) (lf 891800693324169248) (lf 15638257863) (lf 15638257863)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1008926169741606942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042054213) (lf 5903651734897633214476) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 7969822198936891752496) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624369291) (lf 98964972404764) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511117) (lf 131953475846196) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 6789095451536813932558) (lf 15906480325) (lf 15906480325)) (lf 9372026984762097385646)) (node (node (lf 954846693886673028) (lf 15033491552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 29140480991253) (lf 126457528238156) (lf 29140480991253) (lf 29140480991253)) (node (lf 1540279456911474710) (lf 7010591491709087449108) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 2089087)) (node (node (lf 33537319477261) (lf 1135019264605519900) (lf 33537319477261) (lf 33537319477261)) (node (lf 105016045559963) (lf 9298167931624653324364) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101255887) (lf 7010483408616565243930) (lf 15101255887) (lf 15101255887)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 119858310889516) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 7305631306099873546252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 972878680756518968) (lf 811083) (lf 811083))) (node (node (lf 918828891648401540) (lf 113258757996574) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 117659958689846) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695887) (lf 7010510423617259749390) (lf 1695887) (lf 1695887)) (lf 811059)) (node (node (lf 2214797335) (lf 17046741118) (lf 2214797335) (lf 2214797335)) (node (lf 103366241058964) (lf 125358553464916) (lf 103366241058964) (lf 103366241058964)) (node (lf 66526963769429) (lf 5903651740395191353366) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 17044242358287) (lf 1144052852273938460) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 8412724220483030745172) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401323098144) (lf 972862188082102298) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3309873))) (node (node (node (lf 335889) (lf 3391851) (lf 335889) (lf 335889)) (node (lf 3020251147) (lf 8486322024702932336686) (lf 3020251147) (lf 3020251147)) (node (lf 1646791) (lf 828739303424589836) (lf 1646791) (lf 1646791)) (node (lf 8389501029) (lf 972886377337913414) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 1035922481355735084) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 8486484158687564480566) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101173905) (lf 1044913185855602702) (lf 15101173905) (lf 15101173905)) (lf 2039991)) (node (node (lf 12416458905) (lf 1144046255204073477) (lf 12416458905) (lf 12416458905)) (node (lf 12416639127) (lf 131956025983066) (lf 12416639127) (lf 12416639127)) (node (lf 9150593986187843141784) (lf 6125057705276382412822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195149)) (node (node (lf 10805772432) (lf 963872580610506782) (lf 10805772432) (lf 10805772432)) (node (lf 34638576148511) (lf 972862188551864346) (lf 34638576148511) (lf 34638576148511)) (node (lf 129757943210180) (lf 828750298540867616) (lf 129757943210180) (lf 129757943210180)) (lf 3359035))) (node (node (node (lf 1646737) (lf 3391869) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 6936642382528994508814) (lf 14698537163) (lf 14698537163)) (lf 8523751535)) (node (node (lf 10134659219) (lf 13691297868) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849705) (lf 139650460008506) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076821) (lf 6125039689778361270292) (lf 51133264076821) (lf 51133264076821)) (lf 136904835801273)) (node (node (lf 119859250946194) (lf 13690830876) (lf 119859250946194) (lf 119859250946194)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (node (lf 51133398294557) (lf 7231979443291280621590) (lf 51133398294557) (lf 51133398294557)) (lf 3473693)) (node (node (lf 88253503491431971867082756) (lf 16912449566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 5682263784414951669772) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243941) (lf 7010510435711887654948) (lf 62129454243941) (lf 62129454243941)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1117004865827602462) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 6936642381429482881036) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 846766896073637924) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 9372026949020989390894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 6493929531958414721038) (lf 1679437) (lf 1679437)) (lf 8523735119)) (node (node (lf 29139004465171) (lf 14227767301) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855234388183685070992) (lf 9298140900131284402234) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726246480931749908) (lf 7231844334202947633172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007675)) (node (node (lf 33537319477275) (lf 15033171996) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150418326558640242840) (lf 139654083887216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 53332555767837) (lf 882787996511272982) (lf 53332555767837) (lf 53332555767837)) (lf 3522847))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1080990361923141662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 7010456379322219577356) (lf 125907840311491) (lf 125907840311491)) (node (lf 9150666052579048063144) (lf 972874282710007856) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42333143965709) (lf 116557158711324) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 9371900851529957670964) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 693632414114856974) (lf 1695823) (lf 1695823)) (lf 132507192074417)) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 117661569302606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384967) (lf 7231970434992514236436) (lf 14564384967) (lf 14564384967)) (lf 8523849841)) (node (node (lf 51131384569877) (lf 1135023662652096540) (lf 51131384569877) (lf 51131384569877)) (node (lf 103366643761306) (lf 9298194953222417596492) (lf 103366643761306) (lf 103366643761306)) (node (lf 17114554575) (lf 7010510430214329516058) (lf 17114554575) (lf 17114554575)) (lf 3440941))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 136350985551916) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 6936714439023520940044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 972880879779774524) (lf 1941707) (lf 1941707))) (node (node (lf 96216999387275) (lf 139646903238686) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155307) (lf 136351656640566) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101190349) (lf 7010591488410552565774) (lf 15101190349) (lf 15101190349)) (lf 8121131093)) (node (node (lf 5972893717) (lf 954875280248963148) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 119861129461846) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048137830297449857048) (lf 7305604289999667413014) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3449251)) (node (node (lf 10551816850933027127310) (lf 12080021534) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139100906021045) (lf 9298194958719975735382) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 7010501426313609642016) (lf 843875) (lf 843875)) (lf 3359031))) (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 8855274920576303972398) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 855760901188861964) (lf 15638012101) (lf 15638012101)) (lf 7315497005)) (node (node (lf 1187983) (lf 12080685108) (lf 1187983) (lf 1187983)) (node (lf 8781505959783715618958) (lf 112162668904506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008919579920498832) (lf 7010438369321756573716) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 1892535)) (node (node (lf 32437673631771) (lf 139646432690204) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 126458870415456) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191309338) (lf 747680007689912342) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3244303)) (node (node (lf 123156108083344) (lf 1144016568389681182) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638307647519) (lf 101163324899384) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892455) (lf 7231979448788838760480) (lf 1892455) (lf 1892455)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3490127) (lf 286731) (lf 286731)) (node (lf 8412490009117514285188) (lf 1117005965339246622) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 666609716838957068) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 792724800056721446) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511147) (lf 112162266251316) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 7305586271203111387150) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17114734831)) (node (node (lf 83418980732527781374738436) (lf 14362386518) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 9372026955618059157562) (lf 3691421747) (lf 3691421747)) (node (lf 118761551593620) (lf 8560009907512451268628) (lf 118761551593620) (lf 118761551593620)) (lf 8389500989)) (node (node (lf 51129237069845) (lf 16643981340) (lf 51129237069845) (lf 51129237069845)) (node (lf 32439015923739) (lf 9298086866831360507980) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556749) (lf 8560262110191096102934) (lf 68725718556749) (lf 68725718556749)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1135043453861691422) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 6051252709085342334988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052578913616040) (lf 8560136028093227171896) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81000834017446539126980612) (lf 95666571690014) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 7896044233139708969014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 7010483402019495477262) (lf 13893198023) (lf 13893198023)) (lf 16175177905)) (node (node (lf 819738705199775878) (lf 16643981317) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916265447589) (lf 131955220676686) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 855765299235373076) (lf 14430036119) (lf 14430036119)) (lf 8523751521)) (node (node (lf 85837127663780156267462668) (lf 1135026961187029020) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 9298122896727891165262) (lf 33539064504349) (lf 33539064504349)) (node (lf 139653010899150) (lf 828747000005984282) (lf 139653010899150) (lf 139653010899150)) (lf 3440943))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 98967723868206) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 747674510131773452) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 891817185998585918) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 11543814188) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 9150503894947532996662) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174932169) (lf 846754801445732366) (lf 16174932169) (lf 16174932169)) (lf 8389566517)) (node (node (lf 10268893333) (lf 1117004866834595916) (lf 10268893333) (lf 10268893333)) (node (lf 11437260579666835947558) (lf 131955757547606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 123709622493337) (lf 6789122477532624715798) (lf 123709622493337) (lf 123709622493337)) (lf 3178761)) (node (node (lf 18144022470681) (lf 963870381587218462) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135011022429913260) (lf 9298194960918998990938) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139018789) (lf 6789194540624220913696) (lf 57731139018789) (lf 57731139018789)) (lf 3522871))) (node (node (node (lf 1646727) (lf 3506547) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 8560262104693537964044) (lf 5302231115) (lf 5302231115)) (lf 16175177901)) (node (node (lf 11879587985) (lf 1116991672560844852) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 119859250413626) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069563076752) (lf 6125012668180596998164) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 8121032761)) (node (node (lf 50031738724379) (lf 12214255644) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289750265880) (lf 139653010145376) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14698496154) (lf 7010591492808599076886) (lf 14698496154) (lf 14698496154)) (lf 3277077)) (node (node (lf 11208532131) (lf 14362001438) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 5682236762817187397644) (lf 105015911309487) (lf 105015911309487)) (node (lf 13208364209366475784230) (lf 8560145022098342395936) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3309885)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135023662652096542) (lf 1368103) (lf 1368103)) (node (lf 55530505150531) (lf 6936651388628737638412) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835915945) (lf 8560118003799113007142) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3277185) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 123157382692916) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980293) (lf 5903651735997144842254) (lf 13758980293) (lf 13758980293)) (lf 16040911023)) (node (node (lf 117110136283283) (lf 14630838362) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 119860458373196) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 747678908178284564) (lf 48934106587207) (lf 48934106587207)) (lf 16980476092)) (node (node (lf 18143888187405) (lf 981896874993221660) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 9371900864724097204300) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101288663) (lf 6493974574551758274586) (lf 15101288663) (lf 15101288663)) (lf 3309861))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 112161729380396) (lf 3288670245) (lf 3288670245)) (node (lf 8412670172896167501956) (lf 6936696424625011425292) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 892971) (lf 7969876246530466807864) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 1089566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 9297996782744185028662) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 8560009904213916385294) (lf 16040714439) (lf 16040714439)) (lf 958547)) (node (node (lf 963870385950048390) (lf 16912523388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103366442524836) (lf 117661971955796) (lf 103366442524836) (lf 103366442524836)) (node (lf 53332287348821) (lf 972858889547218964) (lf 53332287348821) (lf 53332287348821)) (lf 8121098337)) (node (node (lf 18144022421519) (lf 1080990361923141660) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 9298239990318203011150) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321753) (lf 855768597770256410) (lf 6510321753) (lf 6510321753)) (lf 3211569))) (node (node (node (lf 204805) (lf 3506535) (lf 204805) (lf 204805)) (node (lf 1400875) (lf 7896026214343152943150) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 792710506405560332) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 972885277826285636) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 981879285827190828) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 9298086854736732602422) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101173961) (lf 8560145012202737745934) (lf 15101173961) (lf 15101173961)) (lf 2089209)) (node (node (lf 10805780629) (lf 1035947770123173978) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265118743802991411352) (lf 7969714098252183502870) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3293449)) (node (node (lf 87046200935750735069642768) (lf 12482723870) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 138551150149804) (lf 78071970103310) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076771388835266596) (lf 6936804522011184791584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277113))) (node (node (node (lf 1646725) (lf 3187075) (lf 1646725) (lf 1646725)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 5903624714399380570126) (lf 13758980291) (lf 13758980291)) (lf 16980484301)) (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914660876304) (lf 131953878499386) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 7010456383720266088468) (lf 6107586627) (lf 6107586627)) (lf 16712016089)) (node (node (lf 120409073868939) (lf 12482723868) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614297269) (lf 138553766936676) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555816989) (lf 7010609507207108591638) (lf 53332555816989) (lf 53332555816989)) (lf 3277079)) (node (node (lf 1351717) (lf 15435874334) (lf 1351717) (lf 1351717)) (node (lf 105015844192430) (lf 6936615359831718608908) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108608413863) (lf 972865486616985632) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1080983764853276702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 6125012663782550487052) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899561) (lf 846773493143404592) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7453250302387237781643) (lf 229381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 136351522422836) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 6936669404126758780942) (lf 13758931085) (lf 13758931085)) (lf 1974385)) (node (node (lf 7822230218758660702340) (lf 15301640197) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 1540278906820018198) (lf 7231952420594004721684) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1720444884832075838)) (node (node (lf 51129505521677) (lf 1144026463994478620) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 8486529206778466173004) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603735) (lf 7305631313796454940698) (lf 17114603735) (lf 17114603735)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 123156845821996) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 7969714092754625363980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 855787289467928636) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 117656804573214) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 119858981978166) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 747675609643401230) (lf 16040714383) (lf 16040714383)) (lf 679987)) (node (node (lf 3825410071) (lf 17046683655) (lf 3825410071) (lf 3825410071)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 66526426865737) (lf 6493947550754970746902) (lf 66526426865737) (lf 66526426865737)) (lf 3227907)) (node (node (lf 34636696870935) (lf 11543085086) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570745373) (lf 8855464092651374805076) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843417) (lf 1044919782925369370) (lf 1843417) (lf 1843417)) (lf 3375413))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 9150404811357684154414) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 8560117989505461846028) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 1044943972181180486) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 1116987274514333740) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 9298140897932261146678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174915729) (lf 5682272796012252938260) (lf 16174915729) (lf 16174915729)) (lf 2089191)) (node (node (lf 14563942553) (lf 100059182252060) (lf 14563942553) (lf 14563942553)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 9150593986187708924056) (lf 6936714444521079078934) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3244301)) (node (node (lf 123156108083344) (lf 981886979388424222) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 972865487086747680) (lf 69823216705591) (lf 69823216705591)) (node (lf 129757943210148) (lf 7010609512704666730528) (lf 129757943210148) (lf 129757943210148)) (lf 3391803))) (node (node (node (lf 1384601) (lf 3416479) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 139649654702126) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 7010429358823966933006) (lf 13893197963) (lf 13893197963)) (lf 7584211023)) (node (node (lf 10403094675) (lf 13690830855) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849681) (lf 9150512904345811009594) (lf 132503030849681) (lf 132503030849681)) (node (lf 48933972254741) (lf 6493974571253223391252) (lf 48933972254741) (lf 48933972254741)) (lf 136904768684216)) (node (node (lf 119859250946186) (lf 13825064988) (lf 119859250946186) (lf 119859250946186)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725718605901) (lf 7305766419586253045782) (lf 68725718605901) (lf 68725718605901)) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 17046683678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796011694) (lf 5903624713299868942348) (lf 139650796011694) (lf 139650796011694)) (node (lf 66527500755045) (lf 7231871364596804927524) (lf 66527500755045) (lf 66527500755045)) (lf 3375437))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 1135019264605519902) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 882795693092667428) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 9298276001523035996206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 6789077437138304417806) (lf 51132458639373) (lf 51132458639373)) (lf 8523735087)) (node (node (lf 29139004497941) (lf 14228168788) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 9371927876426256826426) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 7305631310497920057364) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 51129505521691) (lf 15301640220) (lf 51129505521691) (lf 51129505521691)) (node (lf 1116994424628641944) (lf 138555109113976) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725987057741) (lf 891795195766030358) (lf 68725987057741) (lf 68725987057741)) (lf 3178785))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1117019159478976542) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 7969687071156861091852) (lf 117111747322053) (lf 117111747322053)) (node (lf 8855486620552901755048) (lf 1044931877553274928) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 42334217805837) (lf 125353251864604) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 102266795671606) (lf 130304812884109) (lf 130304812884109)) (node (lf 1504262753983479878) (lf 6493974567954688507918) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 16175194289)) (node (node (lf 84022336846697872777953286) (lf 16107044869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337364) (lf 119860592590926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 7969840197942238478356) (lf 119311441649815) (lf 119311441649815)) (lf 8523849825)) (node (node (lf 51131384569869) (lf 1144030862041055260) (lf 51131384569869) (lf 51131384569869)) (node (lf 104466155389082) (lf 9298276018015710412876) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114521807) (lf 747682206713167898) (lf 17114521807) (lf 17114521807)) (lf 3457325))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 138550008840236) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 738667310877016076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 8560262131081817030716) (lf 1941675) (lf 1941675))) (node (node (lf 113811198697611) (lf 139647037456414) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524510351) (lf 138550679928886) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174932173) (lf 828740402936217614) (lf 16174932173) (lf 16174932173)) (lf 8121131061)) (node (node (lf 3825475609) (lf 1026932874152804428) (lf 3825475609) (lf 3825475609)) (node (lf 34638307680295) (lf 123159664394326) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509781) (lf 7969687076654419230742) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 10551816850933027094542) (lf 12214255646) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100906021037) (lf 9298239994716249522262) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 738678305993293856) (lf 811043) (lf 811043)) (lf 3408183))) (node (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 112161863598126) (lf 11611234467) (lf 11611234467)) (node (lf 1777865) (lf 882782498953134092) (lf 1777865) (lf 1777865)) (lf 16175177957)) (node (node (lf 10805715085) (lf 918833288956182580) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 113262180548666) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080977173958426768) (lf 7969669061156398088212) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1761463)) (node (node (lf 50029859676187) (lf 11543085084) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584816600607743361050) (lf 7010555464011580047382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178773)) (node (node (lf 1335331) (lf 13690830878) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 972881979761164350) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 7305766425083811184672) (lf 57731273252903) (lf 57731273252903)) (lf 3195197)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 963886874261880862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336097181763) (lf 8559955859918876213260) (lf 42336097181763) (lf 42336097181763)) (node (lf 132506789404901) (lf 7010591501604692099110) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 113261777895476) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 7969669057857863204878) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16175194319)) (node (node (lf 83418980840614172431630340) (lf 14362402902) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959857203) (lf 113263388508236) (lf 3959857203) (lf 3959857203)) (node (lf 14295793812) (lf 6493992585651732906004) (lf 14295793812) (lf 14295793812)) (lf 8389369917)) (node (node (lf 33537051025421) (lf 16912449564) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 8043735291414593568844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995575837) (lf 1044917583902113814) (lf 51132995575837) (lf 51132995575837)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 98967589650476) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 6125039685380314759180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 7969849224932702535736) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136398098436) (lf 100064618266654) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 8043618185729653817398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695947) (lf 7305631307199385174030) (lf 1695947) (lf 1695947)) (lf 16175145137)) (node (node (lf 963853893275631750) (lf 16644087928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 136353267253326) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761431) (lf 882786896999645204) (lf 1761431) (lf 1761431)) (lf 8389599345)) (node (node (lf 18144022454295) (lf 1144034160575987740) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860085) (lf 8486484171881704013902) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010866382) (lf 7010609509406131847194) (lf 139653010866382) (lf 139653010866382)) (lf 3457327))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 100067235512366) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 6936768482219049484300) (lf 5973286983) (lf 5973286983)) (node (lf 130857723052202) (lf 972881979291402302) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 927837190414786694) (lf 918828890909671468) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015240155279) (lf 9298077847537477845046) (lf 105015240155279) (lf 105015240155279)) (node (lf 16175079631) (lf 7231979438893234110478) (lf 16175079631) (lf 16175079631)) (lf 7852564565)) (node (node (lf 10805780631) (lf 1144026464598868044) (lf 10805780631) (lf 10805780631)) (node (lf 11437260579666835947542) (lf 136353804124246) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 136903762026697) (lf 6936696430122569564182) (lf 136903762026697) (lf 136903762026697)) (lf 3211529)) (node (node (lf 18144022470673) (lf 981884780365135902) (lf 18144022470673) (lf 18144022470673)) (node (lf 138551150198964) (lf 8855473108646722584676) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 6936768493214165762080) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178809))) (node (node (node (lf 1187973) (lf 3252619) (lf 1187973) (lf 1187973)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 1044912086343974924) (lf 6107537483) (lf 6107537483)) (lf 16980484325)) (node (node (lf 1319057) (lf 12214902838) (lf 1319057) (lf 1319057)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 6493947549655459119124) (lf 5839167571) (lf 5839167571)) (lf 8120901689)) (node (node (lf 32437673615379) (lf 927841584031383580) (lf 32437673615379) (lf 32437673615379)) (node (lf 11511308765289616048152) (lf 126459138850916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817045) (lf 7969822184643240591382) (lf 53332555817045) (lf 53332555817045)) (lf 3293461)) (node (node (lf 11476967587) (lf 14630469662) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 5903597691702104670220) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777095) (lf 7969876233336327274528) (lf 131407277777095) (lf 131407277777095)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1144030862041055262) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 7010438364923710062604) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803301) (lf 7969849215037097885734) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624270987) (lf 1105925) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 125356405981236) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 6125012664882062114830) (lf 13758980237) (lf 13758980237)) (lf 17114718383)) (node (node (lf 117110136316053) (lf 15033171973) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405347) (lf 123158993305676) (lf 3691405347) (lf 3691405347)) (node (lf 48934106488855) (lf 6936768486617095995412) (lf 48934106488855) (lf 48934106488855)) (lf 2072764)) (node (node (lf 33537319477269) (lf 1008918473160097820) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124557991190806554) (lf 8265123241897275113548) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101288655) (lf 6789122479731647971354) (lf 15101288655) (lf 15101288655)) (lf 3162407))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 116559775957036) (lf 3825541157) (lf 3825541157)) (node (lf 47834057990211) (lf 7010483400919983849484) (lf 47834057990211) (lf 47834057990211)) (node (lf 909387) (lf 882806688208945208) (lf 909387) (lf 909387))) (node (node (lf 7527046280383705464964) (lf 245767) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 112162400469046) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893165199) (lf 6936714440123032567822) (lf 13893165199) (lf 13893165199)) (lf 958515)) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (node (lf 103366442524820) (lf 119860995244116) (lf 103366442524820) (lf 103366442524820)) (node (lf 66526426882133) (lf 8560262109091584475156) (lf 66526426882133) (lf 66526426882133)) (lf 1729451534196801632)) (node (node (lf 34636831121431) (lf 1135043453861691420) (lf 34636831121431) (lf 34636831121431)) (node (lf 33538661785629) (lf 9298276019115222040654) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321697) (lf 8560145018799807512602) (lf 6510321697) (lf 6510321697)) (lf 3244337))) (node (node (node (lf 598021) (lf 3309929) (lf 598021) (lf 598021)) (node (lf 3154485291) (lf 8043600166933097791534) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 7010591487311040937996) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 8560262135479863541828) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 1008900883457245228) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 8043744286519220420662) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174915785) (lf 891790797719519246) (lf 16174915785) (lf 16174915785)) (lf 2040039)) (node (node (lf 12416393365) (lf 1144037459715145824) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843240088) (lf 720658409925640214) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3326217)) (node (node (lf 10625756950164884619280) (lf 918836583665713182) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1564735) (lf 855766399216762902) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 7010591498306157215776) (lf 130307766132901) (lf 130307766132901)) (lf 3309881))) (node (node (node (lf 1253521) (lf 3219847) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 6124985643284297842702) (lf 14698520779) (lf 14698520779)) (lf 16980484269)) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526737) (lf 136351925076026) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 693635712649740308) (lf 1744981) (lf 1744981)) (lf 16712016057)) (node (node (lf 102264984453258) (lf 1008908577555300380) (lf 102264984453258) (lf 102264984453258)) (node (lf 136901614297257) (lf 139653278580836) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294605) (lf 7305757412386998288406) (lf 51133398294605) (lf 51133398294605)) (lf 3293463)) (node (node (lf 29140078338083) (lf 16107044894) (lf 29140078338083) (lf 29140078338083)) (node (lf 1144019321196298414) (lf 7010402336126691033100) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1071984270166769830) (lf 1044923081460252704) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 1117012562409111582) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115941660810297348) (lf 6493947545257412608012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803273) (lf 855780692398161968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 1089564) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 138550545711156) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 7010456380421731205134) (lf 15906480269) (lf 15906480269)) (lf 7584210993)) (node (node (lf 954862087049461892) (lf 15301910628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538930286613) (lf 136353133035596) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384967) (lf 7969822183543728963604) (lf 14564384967) (lf 14564384967)) (lf 2089151)) (node (node (lf 51131384602653) (lf 1080977167783411740) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015911211163) (lf 9150611993433217990732) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603727) (lf 7969714100451206758426) (lf 17114603727) (lf 17114603727)) (lf 3309863))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 125355869110316) (lf 7046897705) (lf 7046897705)) (node (lf 127008023109831) (lf 720652912367501324) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 7969876248729490063420) (lf 614443) (lf 614443))) (node (node (lf 43433863667727) (lf 119855827861534) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169894) (lf 123157516910646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893197967) (lf 7010555459613533536270) (lf 13893197967) (lf 13893197967)) (lf 13651140117477859147826)) (node (node (lf 5972893719) (lf 17046757502) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 136353669906516) (lf 1499191) (lf 1499191)) (node (lf 103971162662587912732344344) (lf 6789095455934860443670) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293443)) (node (node (lf 34636696870927) (lf 1080958476085461022) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658617006051033448476) (lf 9371972926716181774420) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101272225) (lf 6493992592248802672672) (lf 15101272225) (lf 15101272225)) (lf 3424565))) (node (node (node (lf 598041) (lf 3539307) (lf 598041) (lf 598041)) (node (lf 3959775267) (lf 9297978763947629002798) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 7010609501709550452748) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 1044953867785830488) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 1116987274648551468) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 8412724203990356328502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079625) (lf 5903633724897170210836) (lf 16175079625) (lf 16175079625)) (lf 2089175)) (node (node (lf 14564139161) (lf 245788) (lf 14564139161) (lf 14564139161)) (node (lf 12819292327) (lf 138553095848026) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 7305649325995941199894) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 15033704600) (lf 1008908577555300382) (lf 15033704600) (lf 15033704600)) (node (lf 34638576082975) (lf 972878681226281016) (lf 34638576082975) (lf 34638576082975)) (node (lf 1062977070777794724) (lf 7969840204539308245024) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440955))) (node (node (node (lf 1646745) (lf 3441021) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 9298077843139431333934) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 666610816350584846) (lf 14698504387) (lf 14698504387)) (lf 8523735143)) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 9298086856935755857978) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995510293) (lf 6789122476433113088020) (lf 51132995510293) (lf 51132995510293)) (lf 1024123)) (node (node (lf 981886983751221386) (lf 14227767324) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 833265998702641304) (lf 139653412798566) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398229021) (lf 7969849206241004863510) (lf 51133398229021) (lf 51133398229021)) (lf 3522845)) (node (node (lf 88255274414891845003001860) (lf 954875276826345502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196298414) (lf 6124985642184786214924) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273498697) (lf 7231916400593078714404) (lf 57731273498697) (lf 57731273498697)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3440975) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 954876376337989662) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 7305577262904345001996) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 891802892347424804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 100067638165556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285601153092) (lf 6936651389728249266190) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7449731119)) (node (node (lf 46732801187861) (lf 14228185172) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026295952) (lf 9298167921729048674362) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14497259716) (lf 7969714097152671875092) (lf 14497259716) (lf 14497259716)) (lf 8389566557)) (node (node (lf 15944730714125) (lf 15435874332) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424494424216) (lf 139654620758136) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555702301) (lf 8560181045397803286550) (lf 53332555702301) (lf 53332555702301)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447494) (lf 1135039055815114782) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125907840344261) (lf 693631314603229196) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 7969840217733447778360) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 80999653353768227677749252) (lf 136348368306204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 7527109351664846848054) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1504262753983479822) (lf 6789122473134578204686) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16175177961)) (node (node (lf 84023517438318590189256710) (lf 16107217008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 123159127523406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384919) (lf 846758099980615700) (lf 14564384919) (lf 14564384919)) (lf 8523817073)) (node (node (lf 85837127663781805736280084) (lf 1080981565829988380) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 9372081008709192351820) (lf 1548349) (lf 1548349)) (node (lf 123159933796558) (lf 792718202986954778) (lf 123159933796558) (lf 123159933796558)) (lf 3522861))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 139649520484396) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 7010510422517748121612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 1044938474623041596) (lf 1958091) (lf 1958091))) (node (node (lf 783705509597364358) (lf 810742499852582956) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015240155303) (lf 139650191573046) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893214353) (lf 8560117990604973473806) (lf 13893214353) (lf 13893214353)) (lf 8389566565)) (node (node (lf 5972959257) (lf 1035940073541779532) (lf 5972959257) (lf 5972959257)) (node (lf 30239992635415) (lf 125358687682646) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 693636812161368086) (lf 136903762043093) (lf 136903762043093)) (lf 3547567)) (node (node (lf 10551816850382935736334) (lf 918834384642424862) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100905971885) (lf 9372026971011221946454) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 7010510433512864399392) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 1253511) (lf 3424627) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 1908937) (lf 891789698207891468) (lf 1908937) (lf 1908937)) (lf 16980517101)) (node (node (lf 11879456909) (lf 954862085975212084) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 1080987069697327248) (lf 675621314140225556) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2039929)) (node (node (lf 50029725442067) (lf 11677319196) (lf 50029725442067) (lf 50029725442067)) (node (lf 11511025036863824265240) (lf 136354475212896) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388194831515674) (lf 792716003963699222) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195157)) (node (node (lf 2617548835) (lf 13825064990) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 118753900331096) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208364209916567371846) (lf 7969849211738563002400) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3244349)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 981901273039798302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530236715075) (lf 5682272791614206427148) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 7231952430489609371686) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 675618015605342222) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175194287)) (node (node (lf 83418980840616371656237060) (lf 14630469637) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3557187619) (lf 116561923440716) (lf 3557187619) (lf 3557187619)) (node (lf 118761551593620) (lf 6936714443421567451156) (lf 118761551593620) (lf 118761551593620)) (lf 114852565098911132447113276)) (node (node (lf 51129237069837) (lf 17046683676) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 9150539935839179931724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 6051252716781923729434) (lf 68725718556701) (lf 68725718556701)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 100067101294636) (lf 3825541159) (lf 3825541159)) (node (lf 8412670170696942895236) (lf 6493974566855176880140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893027) (lf 855785090444673080) (lf 893027) (lf 893027))) (node (node (lf 112711552868493) (lf 102263641554974) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 8264979114614571089974) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893197967) (lf 7969714093854136991758) (lf 13893197967) (lf 13893197967)) (lf 1085498367919587504)) (node (node (lf 7896026202252887867526) (lf 16644104312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 138552290541646) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 8560172037099036901396) (lf 14430036119) (lf 14430036119)) (lf 8389599329)) (node (node (lf 18144022454287) (lf 1135030259721961500) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064438813) (lf 9150566958536455831630) (lf 33539064438813) (lf 33539064438813)) (node (lf 139652608213198) (lf 846761398515499034) (lf 139652608213198) (lf 139652608213198)) (lf 3522863))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 7527091332868290822190) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 7010555458514021908492) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 8560262132181328658494) (lf 1941613) (lf 1941613))) (node (node (lf 927837190347636870) (lf 954857687928700972) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458762415) (lf 7896134305132256542774) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101190289) (lf 7969849201842958352398) (lf 15101190289) (lf 15101190289)) (lf 7852564533)) (node (node (lf 12416393367) (lf 1026937272199315540) (lf 12416393367) (lf 12416393367)) (node (lf 11437233557518980268054) (lf 138552827412566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 136903762026649) (lf 7010483406417541988374) (lf 136903762026649) (lf 136903762026649)) (lf 3227913)) (node (node (lf 53328528793629) (lf 1035927976698888222) (lf 53328528793629) (lf 53328528793629)) (node (lf 138551150198956) (lf 9298240003512342544486) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 7010555469509138186272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211577))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 5534689832924518449166) (lf 6107553867) (lf 6107553867)) (lf 15906676941)) (node (node (lf 1450129) (lf 918834388602028086) (lf 1450129) (lf 1450129)) (node (lf 91882494582086001678942224) (lf 125356808634426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 6789095454835348815892) (lf 6107603027) (lf 6107603027)) (lf 66527500640313)) (node (node (lf 50031738740763) (lf 1080963973643681820) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974313) (lf 131956697071716) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555817037) (lf 828744800982728726) (lf 53332555817037) (lf 53332555817037)) (lf 3162391)) (node (node (lf 11476983971) (lf 15033171998) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866543) (lf 6124958620587021942796) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 882793494069411872) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1117010363385823262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 675616916093714444) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388489) (lf 855775194840023078) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476885643) (lf 94566925828124) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 126455917625396) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 6493947546356924235790) (lf 112713566560397) (lf 112713566560397)) (lf 16040714415)) (node (node (lf 810731505810817156) (lf 15033475168) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 125358016593996) (lf 1482805) (lf 1482805)) (node (lf 1540279456911474758) (lf 792714904452071444) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 16980476092)) (node (node (lf 51129505521685) (lf 1117004865827602460) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559979) (lf 9298140910026889052236) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603739) (lf 6936696432321592819738) (lf 17114603739) (lf 17114603739)) (lf 3211559))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 117659287601196) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 7231844329804901122060) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 891813887463702584) (lf 909355) (lf 909355))) (node (node (lf 918828891447050372) (lf 1105950) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 113261912113206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1958095) (lf 6936723447322287325198) (lf 1958095) (lf 1958095)) (lf 811091)) (node (node (lf 1677910037) (lf 17046683653) (lf 1677910037) (lf 1677910037)) (node (lf 101167217803412) (lf 123159530176596) (lf 101167217803412) (lf 101167217803412)) (node (lf 66526963769431) (lf 1044916484390486036) (lf 66526963769431) (lf 66526963769431)) (lf 3162371)) (node (node (lf 34636831121423) (lf 1144050653250650140) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 9298140914424935563348) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288929) (lf 891797394789285914) (lf 6510288929) (lf 6510288929)) (lf 3260721))) (node (node (node (lf 204817) (lf 3359083) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 8264961095818015064110) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 7969822179145682452492) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 1044942872669552708) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 1026915281966759980) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 9298122883533751631926) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079629) (lf 972855591012335630) (lf 16175079629) (lf 16175079629)) (lf 2040023)) (node (node (lf 14563877013) (lf 1117018060839911524) (lf 14563877013) (lf 14563877013)) (node (lf 12819308727) (lf 126458467762266) (lf 12819308727) (lf 12819308727)) (node (lf 9150562459341049888920) (lf 8560009908611962896406) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3178765)) (node (node (lf 10625756950164750401552) (lf 927843783054671902) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576148527) (lf 972859989528608790) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108474179749) (lf 7969822190140798730272) (lf 128108474179749) (lf 128108474179749)) (lf 3326265))) (node (node (node (lf 1384593) (lf 3375485) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 136351119769646) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980235) (lf 6789068429939049660430) (lf 13758980235) (lf 13758980235)) (lf 15906480301)) (node (node (lf 1812127763) (lf 13690830853) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076869) (lf 6051252713483388846100) (lf 51133264076869) (lf 51133264076869)) (lf 16711884985)) (node (node (lf 119857170497674) (lf 1144016568389681180) (lf 119857170497674) (lf 119857170497674)) (node (lf 136901614297241) (lf 131956831289446) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605909) (lf 846759199492243478) (lf 68725718605909) (lf 68725718605909)) (lf 3375389)) (node (node (lf 55528894341157) (lf 16643981342) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044470) (lf 639588119074684940) (lf 139650796044470) (lf 139650796044470)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1135026961187029022) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926681115943859833552900) (lf 6789095450437302304780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803241) (lf 882802290162434096) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42333143932939) (lf 1105948) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 7305604285601620901902) (lf 130305886822541) (lf 130305886822541)) (lf 7584161841)) (node (node (lf 954862087250813060) (lf 15435874309) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638464533) (lf 138552156323916) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777879) (lf 828743701471100948) (lf 1777879) (lf 1777879)) (lf 17114718399)) (node (node (lf 33537050976269) (lf 981901273039798300) (lf 33537050976269) (lf 33537050976269)) (node (lf 104466222637226) (lf 9371972922318135263308) (lf 104466222637226) (lf 104466222637226)) (node (lf 14698602703) (lf 720660608948895770) (lf 14698602703) (lf 14698602703)) (lf 3309867))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 126455380754476) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 8560009903114404757516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 882808887232200764) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 126452897726494) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 126456051843126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714439) (lf 792711605917188110) (lf 16040714439) (lf 16040714439)) (lf 8389599349)) (node (node (lf 2214797333) (lf 927853682484691020) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 138552693194836) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048106303450790821912) (lf 6936669408524805292054) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326211)) (node (node (lf 34636696838159) (lf 11677319198) (lf 34636696838159) (lf 34636696838159)) (node (lf 11658900734477227950124) (lf 9298140915524447191126) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1843361) (lf 6789140497428692369440) (lf 1843361) (lf 1843361)) (lf 3473717))) (node (node (node (lf 598057) (lf 3285391) (lf 598057) (lf 598057)) (node (lf 3959775243) (lf 102266258800686) (lf 3959775243) (lf 3959775243)) (node (lf 1646789) (lf 846753701934104588) (lf 1646789) (lf 1646789)) (lf 8389501005)) (node (node (lf 10805715087) (lf 11678031918) (lf 10805715087) (lf 10805715087)) (node (lf 8781442908838841073806) (lf 9371954895824997842998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16175079569) (lf 6789077440436839301140) (lf 16175079569) (lf 16175079569)) (lf 2089143)) (node (node (lf 7969822190145161576596) (lf 123151745007644) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292311) (lf 139652607492186) (lf 12819292311) (lf 12819292311)) (node (lf 12765696388745191374922) (lf 738672808435154966) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293453)) (node (node (lf 15033704592) (lf 1080966172666970142) (lf 15033704592) (lf 15033704592)) (node (lf 69823216705583) (lf 972878682836893752) (lf 69823216705583) (lf 69823216705583)) (node (lf 127558718357668) (lf 846764697050382368) (lf 127558718357668) (lf 127558718357668)) (lf 3473723))) (node (node (node (lf 1646761) (lf 3473789) (lf 1646761) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 9371954891426951331886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504331) (lf 5682272792713718054926) (lf 14698504331) (lf 14698504331)) (lf 7449927759)) (node (node (lf 84672462880915) (lf 13825064965) (lf 84672462880915) (lf 84672462880915)) (node (lf 797232803100295312) (lf 9298122885732774887482) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632900) (lf 6936696429023057936404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1040507)) (node (node (lf 18143888236565) (lf 14362001436) (lf 18143888236565) (lf 18143888236565)) (node (lf 1116994424628740264) (lf 136355548954736) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718605853) (lf 855766398747000854) (lf 68725718605853) (lf 68725718605853)) (lf 3408159)) (node (node (lf 88255274414894044227608580) (lf 981896874993221662) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 6493920523659648335884) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 792723700545093668) (lf 66528037642343) (lf 66528037642343)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p25559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc7b5803b007200f418b86cb123a232c32c83b703ee006c1e588f51a1e310c186825700c6221c3ec8393030e2272031c5c1107e1e842e782810bee0b9c357401b99f20c5c49987af007e3dac48e8e6f119607dc7b686590d9622cc00b806f00c604ac47685c100da006c01e807100e61b5436b89211d22110c485867d024635646ae8e830bca22347b385ce9edb09b47378f6c8f4b21843d24df988de39923d7c9331bf233e437e803f1ed6247446f88e30cb21b1c34283731efa23b41d383e50f5d3df601d803d06713dee6c98cfb030e30ba6fcc6d90daa33e4037831700e20df40318019044200ec01e88df11da24841f282151eee3834688831f1bf13dde38c83fa8f5f22743d78e6d9eee162448b4d9184b639b267cc6d3127130b66c88c2d030e33e27bcc6110d121aba7bbc59109ae23e27bac4f10ac1202643088089ee73dc461981871b2d3dc60bf81931841208e27d88229edf1c0c12d83d707192116191884510c21efa7b6c3eb07a60e7a737c039007a0bdc13182aa8f47210c43887a29c271eb43ef4e0f9cde1af21b9c03b007a0dcc19b4df780da01c417f484f807a00fc6fb8e130b96383a403c84f10e2201a7b5c6150bb13da639289169ecf21844224f658a92142a7b1c3e715491d3e436874f00c13d860db8f5f937e0f7c4e94f5d908621c443e4f5b829e0202410c8210edf21cc3b74f5990a220ca7abc78703a9219643d88650d793d3676285088ee31dc451883ad14591dc61d883b71511074e0e98f4d0ee1208e7aa810b0ecf208c43a87669eab11442a14f538f0e075a7a8c2f106d61f443da4f4f89be02023e3c8710f8d219e43888670d79209643688248ec321cc3b04f4d90da1e1a772c5171dca179a3acc8750eb13d2e40685008f5f1c3c3d7871a9e9339c43e248358a861d460308751104d1e3e436878e82f713c42b08835107a1f8444783910c6e1c6a0bcc17b004605e27a3c25707620e427a2c2f71e871a3c1704f4187223cec2b34f3f846607e279ec4030a0d3cee3f187ef106d206643888189e7319ec402c63f100a1292405c83d10153cde07780809d131c0c0b5857d1d113cd63f787e29e671f24428c86110a13b8638183db1dc13cc6381831307b20e32797ce8110ed3cb607784eb00fe0c22795c3ef0d2a19342b483a49dcf170c7734f2981c20322793c12306a13c9621b85e69e47199c3894f21830a065c6794f1f814a106c2474f1d9a5606546f44f1b88c6020278cc85907453c5e278855e9e2b1e24789c75100c12166325856a8fa321b43e8480590b221ec4024f1190521f5641c87d49e1f13c428c47498e921e8242dc85b0c7d21e623c8f0a8e831d0443c4f0d84da1932416c88710593b361398173074520ee3468ebc8e8b1d1441d455580c23b341b6455181fa04ca182c55100fa1552180c30500ee0c02785c68d0c9917ae2e185ea9e1311c477948578e92215c31f4f078c7e0af442c887b0f513c163878f038c7e21dc44388569e031d1441a4eff90f620ba77ec09902e211f40174efb88ee11cc01744e789ce20ba77cc02b02ed3bae775888a9def21fc3ffc8610ffd3bd623580a509193bce33b8ebc9de313bc2ba855e9ddf19bc3264eed84da0b8276bc6711d791ebe76b88848e8f1d1c3d74eeb90e2213a774c25b05793b9e21b85ea9dcb2144430881a9dc718fc419886110b53b86189838c9dbf096c18983949dbb13b428b4edb891a20b444387fa9db320b476bc88710ed1eb643087ac9dab033c066802300ea04b2349c2210d260892769c0f902353b4602682210d263a4a767c36b00c23b363e9875190be1d42765c40308813b2601e823f03d60832763c04d04820b1c11040b180720a640584ec5807605540404ec3895a16ec2714ec19bca113c6f54ebf88b212c42224ebd84ce1932751c2631d453aee026824301013ae607d81169d6f08e41b34eb582ea05dc759c39d1d6315a43264eaf81f6055408b4ead9d2e02cc755c2630cee3aa623a864c9d4f05640ec4ea588b212c42744ea38d260b7a750c04f08ba020274fc29f1d2d3a7607d832f022d3a6e74b80b30cee0aa274cc0e503b13a5e01c80b09d2b1ecc3c6c8750f193a460268e909d2708fc02681eb04493a46112801901013a3e0268241044d1fd643987f48fb7134c040477f8fb621ec3bf4e8d8dfa1acc2b1838f105a1ad43a488770e1d1ace37e87d90fc21d243a28877106a15842b186b30c621c3a745c3dd017a070a743c70308da05ac74387490fb220b4744c3930d761592743c7fb09191d0e0fb83b50e853a1633687129d071bfc1f3871a8c5f18bc38788770e921f64431838d0c761af2317c62f0c661af41c68e6f90ce21c43ee47fd8dfe0f8473e8e730e351d0e2c6841b0d9a02942e085d310861d0c3d187fd1cde18f42474e81910e1f62273c74111111386270807909cd39be3318e6e9cd71704367865d1cd539fe23a856a8e2f19cc38b4e7d8dfe0f840b183af04ae0e4273dc16f072939e609181c09cef081c73ac4290bc139ce4448e7190f61f6a737c0a5050939b6186838c9cd707dc2e94e6988c618a21c0c63f111221ec42c437f870201ec1bf4e6786260e4a732c70109de15dc2af4e638e0205bc1c84e61910e22120efc0a5035107760ee807503bd397e23584370949188e03a807b06111886310807f0c45) (q (ReplayFast.packedGroup 6 0xe743264ff382b20e127f8c4210a0d3fbe03a84ea9fdb058c1c74feb873205e27f4c14d02553f9e10386710bc13f9618683929fc71a5c3264fe189da13fa7efc50d02b611842ac4fdd87463f6e13683fa9fb3024c0674fd784ce0e7a7eac08d1d2d3f4e10082a89fa315f42b14fcf9ece17327e6c56f02ca077a7e5c5bb1f353f26387881311013f1e201843e9f8b3e6c7c1842908d215640ab850c903b207435e40c384de030c1704fc3885a141a7e0c3a70e253efe0aa837c9f7b0ee438744278cde109c2ec4fbb874e1c3a7dccf010d793ce620d8f389f6f02440634f0588d63c12429c2510c51202e23784f1109a214c77f880b103a159c25481b90a353ed617082e304d608927d9c5171f6320644184faf8f721d327d6c155022d3eae136839e9f533b642b14fa787c21f8c7c44fa58122033a7d1c74d0f720bc27d0c5fb1de3196c7784f398aea3ce442d4f9f840e0cca76cced90e1d3e76330870e9f3710a42834f998ede1cfa7cbc4290a8a141a7cac0911e513e4e04880c89f23152437d48638ade11b443141df839e077a7c7c5cd1f1b13fc40988469f0719bc21485d89eeb19b43884f7181c60332253c46f094e39927b2c80910653d1e33987109e8313c42bd846d0abd129e4198809094d3c1637e825b07663c1279fc46f0abd3ce627f881110613cae23685629e2f1d343dc82f29de3106c2e64ee58cb21c3a76fc24f0c513b5607080cc9d87100c2214ebf828a3b3a756c7370e7d216e236885a9d0f15f47434e9d84da3caa74dc7031e813a262358f388c5f1bf43174e7b80923e0a733c2f51ec935662568d589cbf170c7724d9188da3a220bdc70302f52ede01c8eac910f00e474d487b809e3afa43ac7031cf521ce33f8e5e8bd3170c2f44871832e2eda437c1951ee121b63818d9090d71bfc7ba48698e063d1a431c7011e2d218601a8f3e90bf012c76a485d87ae3b7a42dc7011de121562328ec29097055474e43918e060e422e6c5c10b99042601981088bcf170c2f341fb806a07ea0fec03503f907e601a81f8883f00dc20f441d806e1072055c0310155029e01880a6815300c405440ad806202b2094c0430251049e0218126824b010c092410d8066043205fc041017d030602080c08433011410c421b808a086a10bc045042d043e019810e83ff00d40ff421d808a0872085c033021521063818e668877011c21d4439808e10e2407c87b101d20f643d88408ea7221c3a947f7910e212a3e1c8870f851fce42f87f28f37217c3cd479190be1e423aec85f0eb91ede42f87b68fe3217c3fb473b90da1cea3f7c86d0fe11e6643687988ed321b43b447cb8fde1f2a3e0c7ef0f811e9e3f787a68f071fbc3c1477d8fde1df240ec83d1039204e41e8812900320f44004781907a1e023bdc83d0ef5210e430885a907321c443747bd90e21ef2408c871102120ae43888428fdb1fb441547f98fda1fe2130c83904c11fae41c88548fcb20e43f547b990721ee23cec8390f391e4e41c87928e7321d439c479f90ea1f9239bc8730e6d1e5643987948d7b21ac35e475590d21af23a9c8630d7918fe42e863e84c31e7c13040618eaa01823a6c75300c11d2e3a680608e7f1d2c03040138e7e004a39ec73d00251cee39d80128e731ce40094f8b8836196c366848f013a0abc0f985d28fc71f8c3f788910e353e261f0816f071e1aec37f83910c7a18dc38d8889105f21ec4178566871b1c0c1c643958e060e521c7c703071d0e4e38183928e1f1bf4387471b8dfe1c6a2b1c7010ac5159e38085668abf1c042af45618e0215822b2c7010ac9173e2e085ce8ba317042e845d38b82174a3a1c6630e8535760248d5c9e5301247944f4584c63d12768c23f1da11a4e02686928163039c0584ed380763b4a765c04f1d95154602585509d5f00ec7574eb980763ae2110c04d0441088e0268222844b01341124229809a08a2221c04f0885111e02784468883013c220443f809e10fa222c04f0889089e0268226841700f410540b7807202da059c0390165047601d811c823300ec08c41178076045a065c0490195033e02480ce825b012c096412f809604ba099c04b026504c60258130819b012406640c78092031a064c049019102d601c80b4817300e405c411b8076046a095c04b0255047e01d811e841300f41044211807a0842106c03d0419083e01e820e885b00fc216442b807e10aa218c03f086110be01f842e886700fc2194f6d80923db21bbc6fd06ed3dae3328f6a9cdf19ac7374f8782de1acc73147378e6e004a7c2ce1305813e0e06380931f0302543264823828600dc4114f7f8056008c24045e98cfa17a27b6c0e3095e35727b2c26301c603a416f8e93055539b625685ae9abb02540644b038092013416f43778e021c0c58142818cba07dc140437586ee0dd26acc4d70b261202687cdef0b9637125c8cc631a56064c6f447d98fb226645c88579172d2ede0bf8193184d0dd61ba8080934730d468081a11bd122ce6cf8d55037232c2442c01d003e05da3ecc7d90b1a15f45db47d9934615d44d547af93f22da40e7898c8e93170c34082150bd10f2e01d803f1ec9018e3a487d8803724cc00d88e306e623b401f8f6b123a1b1c32c86fd1efa0e9c44e8e6d0e1e21dc44388850da624e44598e830cfa1b54490401b8f5e39bc34789330dfa) (ReplayFast.packedGroup 6 0x268a7a6c2f100aa0144224842b00560ffc08c873701e634025dec07704f210646f381e5001a00440f38dc70c1a16ec5dcc4191bce0bc402e805f0892154c2ad85110dce1be430790911baa08943e6833d06d5183604e84191bce017402d84f50a0a34044d1852b814e416c0854419889a379429580e31956183425884188c1b14ac2288de3089a37942018449098e2ef2295c52b1a9e11446f1844d1bca100c02784551bd60bc42248061048a092c128824f1b8e370c6ea8dcf03ce0d0c7a684830936124c24c8c3504f2183465584b5088217b45dc864c8c1b016c02f82b7010a183410b4f4d8806426c216441988aa37ac2288de3089a37942018449085a175c6e185c700be110484985e30be603a40778dc7186a373c0f382b7083114ae224844d1bca11446f184030a55106613c8219083207ea3cbc05b00be0adc04282190c1b02ac3ac87968a5712c4295843e85e311241788de708a2378c2268de508061834217807508aa37ac84290a11bd2019c03d84b109d218442d98f4d213d18361788de708a2378c224807508aa37ac2268de50806421430650a185e2379c2288de3089a379422484b11d95427e6ea86ed16cd183625884410c1a13a284ec9a30936423e04580b2a10b0bc46f384511bc611346f284030892423c842842ca11f423c1788de708a2378c2268de5080611546f58075089210a484dc4b12125425604b8176a127110430684e4a11f0bc46f384511bc611346f28403089210ac842c4c3177b10fc5ddc6e108812ee604980c883fb017402f81fd082a043a20cc7950f1510563c9876c85e30bc428f80750892424c84d908f08322ee42dd8bbb210a427420a4bb99772106684782f1212611242e38bbb0866378c20c8417161d2eee24d9094977316ec847815705e2424c84d851f1a0201d403d8449213e2ee421984159bc62c5c20a8b3897731124262849b0c4a378c6f486db09fa2ef45dc872b1775427e84e849b093a1782847c15702a2353c17890932136147c0ae8dd500ea01ec22484b11bca112c6f1908f086616ec84ec3050c2a13aa848c05d00aa01443b787370252079c19e82251b8d423e2588de50896378c2418c3521363404079805d00b611244d1908f085e00b425c8cab010a4244054508f80ba016c02f908ea1270bc4849909b89623b0284cc6710c9a0a3c2ed50979a02017402d8483093630d44d180850216416c05450938a96153c178815702ba01d403d8449212613ac3158429212b378c22584b11bc9424e6808dd50892131435384b11bca112c6f18de90e22423474a90930db6168c31385d7066e370c18f8a8b152215ec54e509396d62c842c28b88a11b2d9c58e858517093a56390872916d10bc628f844905e2378c229844b1bd637942f8844485e3147c0ab8d0102ba375403a84491f8e3b0417884e309ca152c34d86ad210a373c6e1831f1d290bc6178802d02a2353c0ab8d0101e605746ea807b00ba126c21189a3211a42463ad876902120c5c18f820d1b8542360ab849b134630d41788483004e01d402d80a9010a032465542f18892147c7e38ec102a2353c0ab8d0101e605746ea805d00b6017c8468483093630d44d182f1085e423e2e385d71b860c7c084876b0eba1e44054800b03f90bc60ab851f0936268c61a848308923f1c76081511a9e3404079807500f6017402d805f09ea10a42a7810b0c561dac34d86ad0f6e1d746e780a9010602141788cab0566032a846c07509c6152c215508b8e5e2e2274ac449086610ac2e380271d2a09d413c80b518693a5602d805f03fe3a541795089810a02fa843c05b00be09ec1764f1b8112037406449958af615fc4ca4061807e3c6a007cf1300c21dcc3fc8129001e10e2842c5d70865420e54e8a4507522bda840c3130c5d41fe0aa83388c171d343f5860a9d87115c761507d875e25a283dd07b07520eac4b2507b94620ed44b950798772259283bc72517010c3e0ab811e83eb0c3c0fa8326a0eb039405c414d829a04c2839c0df019941c6348864ca0df022c0bb506d812205da835c3e920d31a1438d5067837232aa832c3c30e2619141d15063820e0c92830c59716b1406e364901aa0ab0fbc82a505f87763e7282ec4ed0a313e763648f9ca05f196c817505b8eba1daa82cc075060d415e1f5905584da0e92829c46d091d41460838502a09f20b43bb504d87de3eaa825c675078a1c4a824c0fd0259411e1e18712a08b19d4389504383ee1b3c2e750418c7a0e52436c3ad10d93fde7fb8712a07f0f7412d8874a07b18cc387503b84c60ab281cc26305c140de131864ca06b07dc191503382ca40c62778560a05f106c2e9502d840e0ce2815c72f16fd40a60e78988a04f02f423582c10e8e18fa812c7b50fa20db2811c6390abd403e3658661201d40864078816a03f19f4806888b1d0505ee0b5817a9f7b1b2c7de501d8d063a0a80dc65f0e1d146609185350a31406632f8ed8a02f10dc28d5015829604aa809c2070bb5404610a87491e673ccc1a5500f876e1c3a806c5c310cd2c2e1ec8b0aa017095c1d88f30857f02f434382bea01306b40d88d7c9e2b1d4c43b41d19e2a0742803c3131e4d3ee631d8fb8a00b192c156500382463c3a800c313071d3ffe359838e9ffb05440984a6387c60f645314ffb88e2169a7fcc243044d3fde322839e9feb))) (q (q (ReplayFast.packedGroup 6 0x42a08dcec11bd6114c6f1804f007a10646f382f1089202040438ec31f8e133c36a8558810f106428e8de680a300246e1824b0832379c178844900a237942258de30bae1bcc31586270dc2156426b84df085a008403040518012370c125803d0832379c17884491d421bcc2f885230c521344222400b8012370c01e84191bce0bc402d84490016366404380510a0a378c6f484530896063c2428deb1bca02a4125804f0eb602043f785f103f5014620c8de705e211240288de308a6112c6f58de50de6148c2ab40518012370c20c8de705e211240288ddb0662046c015842f0856175c76085230aa6130c7e340518012370c17880511baa0cbc08f405180163664043805b031a09ec053875f0f721d6c3e880091b860bc402e805f210e0bcc159805106da0dac18b833d1da6046c6a780290686371c11f822080a31a6c22486e700a1002e17880fb00160462028c6071bd6092c2eb862a801700246e1800b0832379c2828de31bd2114c22584851bd601446f241fb89ea1d842e3841f07fe110422184d121490146178803d04963a8420c8de7089217c42918979098e1112005c0510662376c0d28de8801310646f3805b089209e410d800b1bc6112c6f280091bd212140558085195612d42f88523088901461788eb9213500260058de3043609e40ff80091a020bbc1228dc703ce017c3ad87570f1e21840fd8317081e0bc402a8051022e3ae40788737010e3662005c21b04f207fc0048d0105de09146e381e70832379c28282f100b6017c2248119023e00ac07d8317085636640fc8483010e1e3c00542ef807610646f382f108923a840408de5003e112c6f180ad8a0a0462004c09d0202268c004400b8eb602aa004c21b03fe09e4178800903ce002c6e3804d048a018420a8de28013103410d81ff04f20bc40568009063e375412884151bc60bbc030441589fa37a2004c05d00b6017c0fc87930eda1d7c0848009014d0bbe02d805f089201240108cab085e02142e38f4c815b1034080821b03fe09e4178844905de02b46f2844b1bc6018402580490042353c655842b01e6425a206c21b03fe09e417884f505de002c0568de50896378c030804b0092353c65580f3010a1832005c05d00b6002c006852a815b07fc10d82f1009e09e417780611bc6112404080170832379c02e80ad0ed6042c0798d4f0a4a04b2056c05b00be1d743c880ad082e07ea177c05d00be09141288dc71baa079c18f810f082a07e210dc1ff04f2027420c8de700ba016c02f84491bd63b042298de308060bbc27a85051a02268c10d875b014e02b4004800b0906042c216876b0b8e1e440fd421b813a10646f384531bc614144d18d0109ea00fc178805d00be11243b487990216043c0788009001a03cc18f905b1a9e37542fe85251d7604bc6e3833d04350bbe7608deb08a6378c20181f3089210320ffc27903e611240ff8deb1d82114c6f1840305de1036217842b0cde176a177c0e31956021420184191bce1124282860d20b6340407985c71a9e10b429284c71f8d07fe13c852701c632ac1778d01081a1e2c8448de30896379403b81f30832379c02f844903f607fc0f3831f1b8e37542f986f90ec218a435385e08f1710342938de301c632ac2258de504f210646f384490b8e105c3b085e30be6371c0f38796881b0bbc68085271bc6038c65580850896379403b82790832379c178805b0892103420b80ab0eb61d7c3ab878f0f72428c00680f310c2353c18f85251baa1be42ab440d8a4e378c0718cab010a09e402d805500a2017c84881fb210a1e2c3c780f10e6e1d6c20680aaa1230bbc68085271bc6038c655844b1bca01dc13c84191bce0bc402f844903ce371c2f9908903fe0c7c6ea86f90ab6137c3145089810a027402d878f0eb6268c05342ef8a4e378c0718cab010a01dc13c805b05de1e3c3ad909f014d0bbe03b85271bc6038c65582ef001a03c42258de504f210646f382f100be112443081fb062e171c20b811b0ec2178c2f987971b8d1d8603b86250c4e13442a3844485df02142258de504f210646f3805b00be112485080a70eb61d7c3ab878f0f721d8485181fb03fe079400881e7062e371c2f9822305664224177909109461a6c22290a58a8e18a2848c2f10892046c769802b1a9e110c2889090a147112c6f2805b00aa014402f84490b8e103c39b81e503ce371c2f982230c4a0acc34d82eea143021484fc44b1bca10646f382f100b6017c2248de9090a063c0558d990eb63ae43c7831703fe171c37985f10c4d426e6cc8bbd831e37a2293c527010a424a5dcc0fb0231149e03b8279013a10646f382f100ba016c29384f50a0a183468089a301e6029c6a7875b0ed2043c18b831f1baa1be41ac83828a4f149c13c84191bce0bc402e805b00be112421784330056120c055875b0fa213642ad86e70df237541b68317063e046c680452780ee09e402d805f0b8e416c5de848301561d6c3c781fb03ca003400881e71b8e136420c8de705e211245dc85271a9d424e0718caa977b112413c85c720b610646f382f1177a353c2dd85278a4e154a842c279013a0bc402d805f03f61e3c3ad80a70232268a82dc09d0832379c02d805f0a0a18344d1800d1e9b029c0fd87930ebd2ef62e38279013a10646f3805b00be2ef40fd878b0f1e1d6c0538f4d0a0a) (ReplayFast.packedGroup 6 0x43b60a486ef0a8543ae0738e5ea1d31a6c27250e78db61882056c1570159439632086490551438e356824f21c303bc18447898f6e1e2286fc099012e1932462c0e911894376016820aa1b712e407184e2a1b31a3423890d78cd2193286ac171005d434e32f846d0af6121a7a4c31306a23d241c650cd8c7a18dc28e4e7b858a038473d4fe18b163f8278ac46b090d11667de830b1e29110622c84409d07054c0ec42e38cce1c42054c07901510b6e171864905b5117622e878311223a0a0e1d0cd0385434606f8f92a19f41242b550cd8f02223a865c027005605d42b550c981ca397e0458e9686ab10dc2fd8e5e8257053c1aa812a904f3c4c4138540a18f19942ed4e758cde39d2862c28f0c99430e03d807703b1079e0f38216a183002c05941d182720742851c4592145042e08587670a7d42fe25c80e3019142be2de81dc896b12d406442b182ba42ba153c2a70c8a0ac225dc15b097542f601482210dc6088a85dc5d70c4d10fe22c84b1087d42e607280b2a16f039474b47d58806115c21541d3827206b40e981268eeb1f543ba50b58c2a42ce33286aea163022406e80b2918b126c05948c3918a230c04050af84a20e1a856c08b110d074602181ad03a142ae202842ca15309443134f11865a3aba5c6c08d011e19321b6c5431e220db24cfc5d708591e4e11f8792815b03ec056415182a241224c8c0dd1d2d12ee01c80e5010112be25784bb0c991f661e3904485a31f6416889910b1e162c4c9499185a2267c2c88b8c85a315fc2bb857b13210b1616282d10c99016628a812680af015c02c86ed06d63c447aa428780ea01f4274866909c509fe13f8633050d1d363a687d506cd429e25e8d5ca14b08d41a08366a147130421f50a18b5216b423c856a8fe3094412485da800f1fc4789800708711d3e06d874e90df21bc5fc81831805213615482af01ce02ca41ec83d1099427e57683db15792e8618e814102112db62ff8b6c83f317e45d0400d801a07e284ecf130dde1f4c1b6509b829603e408c509982d62bd283fc37f20fe0e12065c0890195425e0bf80f51045424e0a9811ea1231dec3f05089824e208429e508781f60472842c5f916f1416e0a580f9022d416674087baa06f15cc59a5029a05227d280cc63d0ac93e3e32d841b1f1d404e27885608fd71fac3a64f5788be10b27a9c2fd1e9b09443574f2582aa047a769c8891ce20e3a760c22505b91d3e3a78f569d773ebc1764ea59d920b72750c2f70d5d39e60818311064939de03e807b0c49218633a87108fe720dc79a838e8fdf11bc2b147518ea214f23dcc6410c8a0b822ecc6710bb11e5e3f988268f2707ac104479184e20e7a3c7c5e1049617623c5c677055d1db60ab8eb88ed71aac352864c8ecb13c42b347618cce411a3adcf410af640623abc5c31e4918660df8ca88c27053c098460d8e9e3d4a303c671055917f612382fe8be7036417680a70eb21eca2f8c0ef05fd155e7b388328aa71734243852b9002211a293c4630865149618587528a47118c216451d90121292197c6650c2a176c19786fa896707ac11044ab8cee39da242c47508fa10b222ec3e71cf110be3c081c0883f0ce419981550231106610386710551078607681e0882b19bc25085d901d2186c30c8080881f10a4286440d8ce2404a1ffc08901ba3a5c0598f1b018e0bc6238869700a10436079810c85df189436a862a843709c41d141ff8bca08620fec6710bb507ee23384eb02371a9c350864c821f01ec2ac40bf81de13aa054c0750ab1020e07484e880bf01ec82c405d860e093412786fa80b7117422240518cee40da005c495093a1932004c0091b9e03bc0048dcf0016378c229844b1bd637943568ea5083216ec6f3400b807e00246e784191bce0bc4224800b049e1ab4040804b0092353c655805109ea141468080f3212e16ec2754051889210646f382f10b76154c36b855a801710646f382f108923b0420180bf00163b0405f84830012373c224803f05e2013c04082471b8609046e381e7049a37540288c351bd610646f3805d00b6017c27a85051a02046c18f81fd021e17f43b2876b0f2a1d7410c80a90566020c0428cab096a032a05fc0091b9e112401f82f1009e02041238dc30482371c0f3824d1baa100c20c8de7085610b427a85050b8e340408d81fa801302fc6f28009186a112c6f1849b01d2014420c8de705e211246f485bb10aa13ac27186a10d4e12e43268cab011a02d41488f451bb61c4c386893514f2018415b82451b8d07ee18f81fc823734046f4909d0316366205fc4b10832379c28e8009186a0144178803901d23a8420c8de70892111430980878b761562028c4191bce11246f58ec108a6378c074849b080610b402884b30956426405c4051880610ac7e3854509c5002620c8de705e2112400480511bd63b042298de3080610ac005c51d0aa6130c21f4009801600246e1803d05e2112405f801f0236092c0409093089203c401584f5010e37942258de30bae425c21640878892021c01585f10885046e2248deb1d82114c6f1808709623f1a05fc4f5001600246e1809d0832379c22480511bd63b042298de31346046c11f80bf195612d42918fc6817f371c6f584531bc63b040058d0105e2017402d8449010a021c15b8ec31f8e128c05f86e30ec604bc3b48d4f01e6)) (q (ReplayFast.packedGroup 6 0x260c3cb859f164d1e5e3418ed30ffa0eac51d8797152539967328aec9d3b09141134e65a32e2af436189ef0c722d4c2d087030dce13d418291ad168918e61ec83130e0613bc0b791ab0ace17ae31e86391c1e21d21aacb6906aa1c845b5435586aa2d4c8d78aed0dba2d142768b69232e2af436185eb102e14644f745eb8aee3bfc3a08e6522ce18c40b08fbb07410d568d78aed0dba2d145b489ef09da465c55e85190a6a13b48cb8abd1036214439686db16ca2d8c2d18b270cfe10dc1aa85eb16c208543328e9d14dd46be36e8b450dce13d41828b690dfa46b68cb8abd13de2f96189853509da1b0c1ec851917ca20728d5c3d9062605bc71a513f875e095c32b913e8f47194417490430f460a0285cc08b217146a606d860ca32f465c36f91a78e4e2daa769c68302c60f84769871aa34b029420d865d0ffe12428cbd19716c9468e7ba8b60a32f0b8c8cb51a1a1be05d27a5c6c309da14d43a98f4aa33f095c51d519d81760b928cbd19716d146660b785771cc61f8479a8f01110646628cdc3b313054576237915ca32f1c848cb51998e1e18c488951978dbe2daa8c6c4ef0d860c340b583ab231a159431e86391c1e0e4a8cac6490559464e33582aa8847108c20451918cd60ab28c7c67d0bd5463618686c3231720dc7808f35072618ec35e51899d920b7a794c2f71e5145ae05b9103011e15aa6b2c31320ba13b48b58816825b052c0964cbd9b9e35940d98cbc9e0f170c34082151e0d461e1268ff2a2d71c0c738916a8a03061428051858d1e3aaa8c1c1631b313c363478f0c8157021406880aaa1ef1a3c87b51818d2a3c328bfc6951d552f7e5ef8524a0b34164879516fa2de0e928bec39b0c9945ae8b58864a2f733446bf81b31bd145e622f8432a2ef067c60c503b84ce40ea8bac03f007a178279cc4ef1e7145ce2c5858f133545c63ff8486a2a31a3c1fd512b90ee20b468e84ef10fa204443f87ff225645428b4c3130d9245a28b7c26707a544fe89f8392a2db05ac2b2516b8c761ae41c6516989da18ba4d6c16f02c626b28b3c5772061444e2bb9112a2c7458c6f45165830e30f28b1c3991bbd45860918d76a2bf106c7244f058cbe1a1c782515d8d0e210a280c17f0a011e6e32582aa842f085c3b9c79b0ee5456e0f58222a2b319c42ee5157806600dc281479d8cde177239ec79d0e79455627d8df28a5714ac8a8515389fe204c35e51518aea414a8a7c82d1a3945362b2863d0721452e0b58d1ca2931df40d3514780fa01ec315453f8a7e34728a2c17f1b5544563ee85650c72219a510c16b14413ca613191151e523b44154512b830e140a71ac703106220dc4338f350c760e5268ec5752255202e21b880b0ead346e68e8d1b1c693a6e0b7846f1d35450e01e8039054d4506013802b02e944fe35c88429d5319a4754513d9ba232fc0d98d66850702943318282a27701ec03a82fea27311ac24751379a4e317c0c98ddea26b198c4215133849a0bfa095c0fd025538ce0cf81a11bbd347671a84f909fa38ca68dcd1b09ee3472898c155177144be13383c1074544b61e08fd6870b01dc03a8384892f125c24f864c9b0f10dc6c3512b89de449a894cdab1bb2060462c4f8b9ece1ffc7c5512788da1592892cb8d016521362c98176855f213404582ae8b9b15d42e6511b81ce02e288cc24d0709173636686510c0213bc20d846d0b9a155c2b24b91a232446c0cb8b90a247332c6ef81b31aed44861f58faa9df3009c77c4405880a10aa7eecfdd0741447e0d68dd0a23b01e403e81d89723446c0c58d9293472e444d181970336301288dcced030a33ea88ccdd11a2e05fc6d3511781d2397a71cc62317c703ac0ec4be197c62f843a94e359c72347c27d8e34a22b0ab485882daa22713bc2b24f29855a42c481c42dd85ba3ca41725111a1ea0e92887c657050544361c28336a21717843c78208a21321442f551079c46345c27d8e1e8c7f11b431f88431e6a20cc6c851058f4a210c34e8282a207022c05b4fd3842a0d2c15e87ad8f5a1f22132c2651fa504b607c812ca2030c4c0b784f11c1e4002135c4750cd23fd210fc26b043e07c287fc6590d8e173a779c4751de541fe83f8332a1fb099c33582ad09ae137c84747db89b21f6a87dc26705513cce10a8f3321f317ec3a450f784c619ac326483b8cd611e441d41c38d0a02f40e1871aa1eb009401481769f5311b42bd8fa8988702941da8c429e9f13747a750f3861a0eac7f650278d0e409a1b6c14906d9000e22680028217050c085501f8dfe407a0efc58703bd3a2632a8e88883b113420e4fe18d923f820e9c0f703a5429609c90a49e731b3479c50ed862643ca003c13d000d432e22a90ec80b304f402c507d88fa432a7a9c66b1ea507fe11881fea0ef1cac83b43a9875241f24cac571132941e61db9078801f092c007505f89723dc24cfc3c31fed2646231899e8eaf19fc3ab485d8b1e417a425c70310b912ce01d884a811302244c840dd847e12ca065c0dd01953f1e22b8fc69da307ac7684ecb88ae3b2a879c25707b60e3281dc3ed073d185e17b903a884f185c2134797878e1c4a29fcf3b0725139e273871a883b04f42008515083a1e5c29f50bb81d202e2007c4632175001e28a80f70251000e0238515001e001c0018773025143c613782d71f0143be07184b91f25) (ReplayFast.packedGroup 6 0xc4c38181dd0b720c147a389f90f5e2d3c5ed84ed103a14622dcc5a116ba27b43398713039e0e9c7d887e10e8a16e24b0c639038a1cbc7a3898c8adb207c31c81c50d8613bc2b6879712ba1b6c277856d0f2e0c4c38189f3201a20c4823481f8c7207143979090838313b428c8123103e1e0c0e046398c72258484486c30b36165c4c08b4313da163c1d984ed07b24202844c6c309de15dc2ae872d09ae42224b0c639083225844c78b5f13f6163c1d9859307b245a45a849618d86106427785770f2e27ea31ccf47212218e42cb8b5c8c731b0c27786390af21e5c4fc46398c72258231dc831106e219c79a863b108142467a38419171135961ec86c31ac942264fa879716b1402e330900aa0bb15b42c189809f8301f47e0505983de08a2823c16b20614106820858f0b1625e22c0c5830b0225e2820cb1f0b1a263280cc3d713813fb633691749f9f058c7d8909103bd3f0603a84e48c0f41643034fb186260f647f64f6f84ae14fa795cde70366333a525c36514951e5e1ec87969e530c4c7b74ed396ea18045c1438d84b60e32750c6430e25100e201842c8f8739c477f87c29ccb19ac3478ea097cb04f4844480f832a339a3e1d0410acd173e2e781a5033a30d22e7cde90332318a20cc80f0e423b4c5ae872916d20f6c73284191e6a3e844488b4f0b322f9220cc80f0e423b4c732898d0e4e2e043948b690f860f6c1899135072a212c8008a4504a629e41d5866b0d1e0bdc54e84cd05521abc20c8be503e617dc26b8b73111a2c7c7b385ce9da71c9c390880f17021ca45b4871907120cf41fb89f909ae203c390898d02c61c9c5c0872916d21f0c19e8ed30cd63ca453c884b1e6a22442ca901d165d3b4e4078721131a1ca45b48313148a0ebc2ca8ed3165d173e360865b0b9d20f63338fc0901f1c543e1c7c31d2a1c843e183a707b6203c2ca8f2b101e1c843e1859516ba0f6c4c6816b107a3e8679a88910fc23c04278871b0c6a159a795d0011ccb2d740b5898c901f1c843e18313074e2cbc407898c97cb1d4c5974be18d1e0b7a3e1c7c30e4e21841d382e314822d648768f470fc22c6c4c48f010afa05ac7954bd782d6267e2be91268f8721843938729074e1c443338b650b2a1f0a41ec599169d203e76989f88eab1d543748fce8f871c9c7a38f7516562dbc5208b1b0d0617048768fa10fbd1efe31b871a8ea71a0c38d46078d860c4c73245c584c60b7a2cfc6430c8e1aba292d0b105bd0a2614482970c9914062e0841b22a5129e680819d1a410c562e283150ea5052e1338606825f052c0974355a32e2af40e2c35507aa1b0c4cf81c5094e0fbc5378525074e0f0c4c18a9306ca0c2c08383250f7e1eec42887c320321402292c1c51d0a2d844cf8355094e0fbc5378717162a20f4280c6db16c5129e0e2899f232e1b0c3738b6b0a022d4c277872716ca199c8238a9306fe0d9418584a7074e260c2bc8107064a2f843dd450196d61bfc0e2899f232e1b0c37384f513061c9c5b28667208e2a4c1bf83650616041c25383a7064a1eec7308501060a2d14276853517ba1492280c59f164e40744f744a7838a267c5b5872716ca199c8238a9313063a145b0871720962f5c58a41c5933e0d545b48e9516d60fbc4f78a6f038a2d4c2538b4517b2260a0e2ce9516d6267c1aa83ef14de27bc1ea86c30b4616845938b45017a13b429a812320ba205c40f880f0f0607140e3850113050bfe13382fe894f16945938687017a129a5ecc57909de14d47d84bd78e8628ea4cfc35507aa1b0c57687030626267c1d3898317ae2d4c277857902d638d488a914c933f46bc57683130e060d541ea86c31d0a2d842e0898317ae2d4c2778579133d2f5e4c191af23462bb4189835507aa27bc2d0816317ae1f745f283950cea467a5ebc9ef06261c0c8cb86c30dce13d41828b4509da14d4091886717ae15445ec510f84b60ebc05282e9071a018c88751afa3462bb41aa83d50d862da44c1858f076642048b484ef168a16845a951a395da2dac8d6898323463d1c58a91af10c228ea8d7c58d226a46943ef51ad9d2a2daa8b3c25b22cd28660b58a189ccb0d9408383ab064920f687c883d1cc91e5e189870102de46ac88a8796a31b19ac35751679e5e0e32805c3b120163cbe797870e97bf0f8c2e18bde883f0ce407d841ea26b0ebc8764f53849243947a951098af24632813c02902e9408e884881aa03308543a486eb06953fde16d82451f693eee23384e29a3311e487b4bdf842a409a4cfc16b10ce38d43ee8797a0320e521aad197157a34641aa8b6b07ce27ba1aac6e706aa1e5c7dd8983133e2a4c0839197157a0c2c1b2837f0d8613d47fb86db0b420e9c5b18305168a0c942e184ed0a6a2f7c3dd4d198dce0d543cb8983133e2a4c0839197157a0d941bf84f5204634641e29093210e047408f8dd51b52008c03a81811d2e3152811c6e706aa1e5c4c19197157a13d44cf8a9306fe0d940838d19210e0e827ddc79706aa465c55e86c316a613bc4cf8a9306ca0c2c4c18579020e3eec3dd8325074e0ed48228a3a9f771c0441690230a493ec609181651e1e3ec42b04fa18e06095c23591349ccb1b0c7d04be59f8240023cbc9ef15da1c0c8cb8abd0dce13d43cb830517ca2d123cbc9ef0d86465c55e8aed1cca2dac31c8b5306260d543938b650cce)))) (q (q (ReplayFast.packedGroup 6 0x15d428147798ffe1de24cbd0230a351bfe37f83131c1e3b824b0c72316fd24ee07784e490d7162c2c78996908b162c2c08f5d0e1d20f63988b66907339c43a0903d0721207e3478ea88fef0e747fa82af04023bf2354c6a90c991fae3348f0c89cf139c43547c780fa01ec31286fa8c131fac304455790b6155c2dc444388b6110a3c7c09102e91d5625b864c8e9710a43c787da82fb0094014817c8e732024254429385261e4a378c6d7026118e62a385068beb0a64875452b816e02e4881911b20ea008c03a81171721149661881a119f914662c0841b0a550d3e303851f1f35027e04f8b89069e3dd45ba44f38046116603a8116869f263c04f8b8903be2be41a78755153e0c2c17186c10b8e3b4c203904b148d101e1da8518869f027c5c481df15f20f0c38a41c5814a291a04fc98f013e07120f4c26d1fc5027e35f81df15f20cf404f883d03d22c8432f8591069e2df42038a4707760294387887f0ffe207c24644078d122c8449e8939078244b4897866b04ce3af40b082af21be07cc103820116ea3bf45af86e116a213c44cf88331ece43fc87e85f71d8e17d4266840709010d3e0f4809f03be2be419e85e3069e291c1e0912f0cd6099c15781f3040e3a4c5ba85250bf643fc53d883f0fee43e21a7c83d069e1334598434f83d22c842c886bf0cbe0eec387887f0ffe3bd2192c4f11e7d07a626b883c813f20f44b081df15f21c1431c83d3153e0ee41858755067a1b9c1bf86bf09ae2c8432f870f10fe21f43ff87bd064a0c8c4228b5f08da07a404f80a3091907a635f875a813f1d540ef8af90d7e0cf4373837f153e18e438283d309ae2c841dc865f0e1e21fc3ff887d10720c2c3de83250646418c5a08105108a2d7c51f8e790f8e16c449d893716a2151404f875104560d3c5f281651f51027e3aa81df15f21afc19e86e706fe2a7c31c870507a6135c59083b90cbe1c3c43f87ff10fa20e418587bd064a0c8c082884516be28fc73c82750d361bf449d89370de22f7411b8459099a1d2c78b84f31662386417b829914f6315c8ae809f03d21ce251fc6bf147e1bc422990d2947f1144869484584ce19ac2ca8b31108a0bdc14c8a7b18b2061c6d5839913f60f8c717484588d607cc155809d091918e654f83b90eaa0cf4373837f03be2be431c883d8e5e2daa31cce29067a15fc5af8f190b262d444fd8551024635a20efc6e7067a0e2420c81df171218e45b5872d170620f41bf8755079a263c4b0898f076638a241ec41903be2e243968b830c722dac35f898f107a17dc422866b081a13345ba8b310b8217ec5be868912c2135c3578b2105ee3c1453d4845908a263a41ec41903be2e243968b830c722dac4c786bf107a211652384d71642164480589fa907b10640ef8b890e5a2e0c31c8b6b131e0ecc35f81c11682211453d8f291e6a220c4b0870f0cb2197c41e49618b22135c59048458cd6098c17b84cd1662135c590865f0b2211ac387887f1ece1ffc2468f15013a102c1558fe703e643fc5ba483d96ea12ac59046398832422c0efc41903be2dac171881c83bf10644c7870305c62e0c31c8f470e223dd4590864f0cea2dd452385c104ae077c05287df220a207e236846b16be1654598477f8afa414a0efc3af03bd1496347826305ee1494156477b88da210a17ec2fd1ea51b0e0c98e328c7709c488846079f963f122dcc6cd205d16063668ef08a7f197482144598d96116228cc65d208607dc42245018cd21aba0e0c5010a7e0704397859706a914060e085b90766106428c91730d862c8432f870f10ee3a040efcfb113f507163968b82838314fc28c86c309ea1b9c1898703071218ec3bf81c50a7216040e0898d163e16841828b4f17ce13b47a586bd0a02041c4098b73153a13fc2058fe7079e29141d78e428383071428c85810a7e0c4c38185a10382077c2768d65103e14047ba89f083bf20f428c8b1113d6181c0b18fb1151e1f843ec877b03be28da41ec97f1aca25720e0c83d0e6614fc4c485a113ea40a45a583d902c607023bfc63b0b2e14fa31dc4190c760b8c5c4463b8a7e146420c83130e062e24590898f103a16341aa8f7516ea1404276859316a118e61d387148a7f14fc31c872f06aa146427a870505a21b0c20c83130e062d7c4c08b130766166c32f870f168621f4276900d0db62d5a29fc6c30c721dfc28c831312ba27941d9853e8c7318e431d8b5c8c730b8c31d89610c720d524b0c73316b118e64b0863b0c7227b42cd8d65168525864b0863b07560ebc5ae8a910fb228e24b0c9810c771b0c189870309de28fc4b0857902d618ec8184bdb9eea26124b0c9610d8613bc2ba879712b928fe1d384ef0c721b0c189870317b615d42808e8b2212452c1d788310db6403454b8b7b0fb228fa745c9851d0a26325edc5190e06258488483af1466146458f87d91515258628c89788a7f13bc381816b22963ee429f463992c2146420c831316be2e245908639153e1f644c7816b1ede291a4b0c51908320c4c38183a716be2e2459084ef0aea3a142808b74903f14644f28d6516211d561b28a9e8a031b0c2e085010836196c3aa481d8e662e0a3bfc4ef0aee1e5a3a2ce711e51181e1ec86068c731c0c884898e8b7310644c7456d839e058c425877f1d15146631c81c512c2160c2b6881f0e5e14e436184f50dce) (q (ReplayFast.packedGroup 6 0x23d44768d65113a0c4c88743cb8d3600540368071060d00e6393803910c23fb4395872711b6231c46a83cb1e8e233c44b88cd0b1a235a01cc69b00da01cc174803900773d1c27540399fda00ec4ab88eb03ee00e47a38948807300f401c8c41014a229a01dcfed007200fc1e58f47114200ec0fb88e711323144472403b807600e447488a5129e251408380a517fd228601d8039007a00fc6208dfd1a1a228405288a31149228645089409147106c05288a2920b0e5c326479d807a00fc3ce42ab802a01b401c803d00e219dc13383070555006e00d806f00da01c403989051a2a0f2c7b4485d8d922d5a00dcfb9189223b468a837311c600fc7b5870500362474334866b11f22174465486d87be21b2624cfb900e2005400c833d04421c1401c803d007e1c8467c9135125a135c7b586d5003623e448e89210cd6106c10a8df7119637ec62482791c1133e600a88de921715dc364865f1db2216a450c8a1020e239242ec41b0b163c7a00ac85d002a2184465401590ba381467c8015121623b267cc85d1fda247467c83a7113a1d0c7be88e2921733e442e8fed123a44c41b98e6e802b3d7447a825719f221747f6891d0d9a170489880150dfe13b436b890a9ebb33e442e8fed123a4434737c8e30e86227242eccf92262005401f89331f7239bc7b5801b1196247433488f910ba227278fd00f1eba39aa76ec6631e3d33e667c8edca26b3da449945dd8cca1772702cf4711f1235e01d803d007e235c20d8e051a5a07dc083889691af00ec01c88d7114a02940838c0aa2630054496872112660b8c49689270e4e00522f0c6650bc1310e0fb8c42802b33e400a4fa98cbe3ea2833cdbf0642374a67cc03b007e14323f9cd9920ce353a00accf9002915863f98560a24f34248b28d9ea22b37bc8aa8d08a22319dc1554c51883602946284d0f9a1e37d2886c3c31ef9005600a89389d23300c67f818119e1005600a8e911dbb01bc036807100e62412748c92d11ea1b7c0e088ec802f10dc76e40159272415449c86df07de09b434a806f00da01c403986db1d220b940368017002a41b42d180c89f1f1b347c751098cde45d23c4c04d0092192c32382e488af1e240ea440388ae100a882c2b705d943fe3499039044143f653d90f987c2297a876ca9d0e422a6a21cc3130729100620084388877038421d41d783ae1e263c482ec8ea314543a850d384a23b12848c6eb16fd17ce116827b056e17ca845c5bf173141de27685029f8b1a6c31241e18b7e078274cc1531d31287e2bd8a0e935f15d42c58a1e9333055c2328558932b26544d789989733054c0f049af8ae615f45cc4999932a26bc2b78998935741dc7e24993935616144c94b978b0e16245cb41e382a603940f150898b7e0772840c65b0aa5418e04280a681db03b4753443b859a3eda0ffc0e51d4d00460ff85e5002210ea7ffc15317c53a0e2fd85f916fd2886024804d05c9037e06f8e82935b26b451089628ae305bc2b88ffea0bb21841e4502fa05e2e0a1bec15506f940ce5c1903316d5414e12690e0a08f027c5c34e0f95f2383c5c448458d9a2112821caf9207f0f5c56348458cb2211281bc2450445015e37680569d9f073c4c740578292114402b8ecea0671cc45c4502f94f60ba45234f6f8e663dba816c2470415408e23284e88f4709543d150159cfe11d433484a109b6397a805c5450a11401e32286490d5d3fd65c48b830e5a2e1a4b0c72112c13a5674a91ad16cd3a5674a8b850e4a2e1a74ace9521153fce1aa8b369fcb11b42378b0c9fc711947a7855a9fa33f444be9037166d3f4682e89830af22d4a7e5ca6d05d228e27e2cb650e462da27ded16f07413ee639189269a2b1c8449649079a2a065c6e6437d865a0df2439c873100e1d5a0e1c3e903852416482890701013e8605980b90cd62e327cfc0f920293dbe3958b868f5b3c9c3d682c09ea308e47a84f65842646727accf591d8d3d4e0a790489e9738fc69384fb1c853d262368fd0857b1a0415e4f178cc20eec3874f1587b2401a3e1c46f064a3d9425447bf8e4a2d9a1cac4f11f421f0c1ca88890f7d398e0918f489c270eac0b58fe4971f096c15f8e131cc518be35b86b10d7218ba248c25b171d1226248863109111ad61d8866104ae1f84440857f02d61c3c35a83929e0b196c363857b0e1d0af61eb8f29042a384c15e4ef58496082a778c27107493b9e6648ddb036635ca6b4c339066a09247f94cc1998206cc6b44ec78cfe3b9a756c6d1020e0c9a745d087074539e62c8865f1f7912ae1e0912f205a3e7c25591308fef0f043fb4e3d87c21c6a402c67f086e170c402409f813e2b1a4ecc071007a00ec037910c939727640e089ca8fef3df43fb4d259a4a13f471e4e35995e06fc6a945838b0640ca719c6010bf62dda4edcac103822bca4e6c9db038227325eec70317b938a620b84131d59386635d85608acf13c40b785668f071e0c2b34bdd82de11bc5ee87df106640fc35d85668fef1fdc8974783906e1e0c0e346178cd6185a707c3b3131d1fde3fb912c8353167458640a3839a028c0d44d6587be0f945524be78e4227e25f2c85b1e7220cc3748f670b012e3e1ee839090bb162c42e91a510fd26861f0839090d721ac4d08591171d2f7612d915c96e70ecc4c54b579bf215dc76c4a3f9c6a159a4cfc4ef0836) (ReplayFast.packedGroup 6 0x4f42a08821024d12d640185530b2e29b42e384b51e8e299225ac829096a154e3998a6e896b29c425a8a690c02194436085bb08da154c2e6c40b0a0d12d630085cd0b0212d442388131016061c4b348298afa259a401c72714f51dfe6b28a4d07b6297a3bdcb1b05d2299232ac833106e3cd4453434f869e3e0c3798f9a8ba30f7c834454388da15f42af44ab848e0cca247c67d0e35107e11f915a840f0f04103440d8e021dea130c473081100a67a384e0800317444958001006200cc44d857f04c2246c206802911ee107c401877d0356059445840299136098448d840d0afe123c01489030d923f244a4448f8ca6135c492441f8cbe123a206c89b074e0ee41d983bb11c223cc4648207840e12ac1338671055e44ba130c57f0cb2098441f8847105a200424788f70dae242419284c311fd098601a80370cb2250202ac6150819014e1bc8ec48003243c2e88001124a165c3bf4001923e24ac20f85490a0e165476585930ba2242447f84370cfe226c27a86fd0e0a16c42e180050002014c02a8597126e135c47b865f0b2211ac4a28e590caa1fec2a183b30776398442b8829116241ac1304655923e10dc018865518cd22560458174902b117c272477f8e4624da23fc47f0ad5107e49585d10efe226c1d383b907660eec44a890f11c223cc464912d225e107c10086d30db224b449b83fb0e4643dc492477f8ba2240c487889b0d92163c40a88f70efe165447f48159206226c2c786c9006200dc0198593121241dc40a877d0356058473f477f8cbe251477b870e8cab247c01a80330a2210dc7618e071a62390414f833107a500a601b866f085200a471f45d1923e24c42e88861119117467a38031006e0b8c49288f70cae3dd448d85d1108e200432a88ff0b2a226c3bf890e8ba319442e84655806200dc23586550915253e185901091db0f94476448f806200dc236857b091d25262bb89488ba300d401b85f90ba1116601a80370d9e174a014c031006e00cc2148e7518ca34b414f83312216009401484591d3d25262779156928b00c401b913892831b1c2e94939932a23345e44015802a3f8a3a5c0150e951f6e00a87da926700547a74415802a10521bac01506e924b600a8efc924f005477d402f802a00ba040c01501011d4609e875092431a14273491d8af6260248bc5910afa2d7247cce9305bd23d603381d891db085447142f38276409417948eb855a09a4133817491d3185477a48e78d164542240c099090123963638ee491c73b1c775875291bf00542328f3691b704ec09248d781aa4412039c30d00e523561ee8b8e8e7b025c39e48cf87d243e2466c573172d20763418e3c90171b344cf45198cfe202a25ac65b0a3111ee394881c8803038c25a422b88961002038c47b00e1079e11581e6919705540ab86fa918f1c0c88048a78e0644fa452d0df1d69228e3649198914315d48954899875e3f3a001c13d00050a4e1988292912f0a54875484f93f2274c1d889ba8bf717ec1dd83b9145921361d98fb0900f06bc64747a38a8e14223cec93d12321c94395893505c624a23a4c22d1f5e441239ec01504e24352378c1df13ed148636a8e9286b314847fe414f829e0d6429681308d8b3db406680c909d2138c049868f21ad18fe022873d043117ee83c896880b303cc02c45e7918a143a2f0d0bb01660a745c645dd8cf610dc2ff84a58bce201c25245db85720adc70b4407997e32ec15a8cd085d73b4487240a181420bac13f438786160d9444c437387820cca181c19517410aae0a786f08447022c4264127827a049a038c26f018a026a037c6650c2a176a036c01500963d6a00dc6c90aee3b6488940158036005449c4063985e33ec0d08dd0802b005436986df13b100e660781b317d5006612a83af0506018c794401580de23e400a80390bee1e7400c88970da60c0a01cc06f11c6006401c893311f2005446583b722121e8a00ac01500da01c400c830700720aac1e6914280e71b2c1d6916680df01b4039801900de120c272406f803624e400c8927080e16743988916807f1cc4815403d836e06fc6a4401991c6006c49c807100de22841c3803d007e00642f0891c803324b400c807100e6171c36d86268033177448e801511be006403886db0dbe088c49088ed06ca0dca2eec03d007e1772203c03912650dce10a884e807301b4039863f00723c8c389867309d50c0e03880730c56005446f891d11c6232c49689270c020c0a01cc039080e0f0c47a4039874e225c00a80390bee0dcc46f88ed1e521f7c42887490db624821b9c4071fda01c4039837305c618aa01cc407002a0f1c6fb88970072249c20385fb06e6225c1e386db07860e9c00a88df11960ba436245fb912e101c00a83c71bee00e42fd489d832605fc60e45fb8bf6249a203c40720b91b1600a88df124223d447682bd84b60af22fdc63f125a1ccc48b4407912e1b7c1e288a11fda228c496891d1242227447188ed11961b142fd830b06ca101a451c6db112d228636988968f47005446f891d11c6232c3d1892691331b3c81a4303802a01b401e807104ea0ba40fb83031c01225e00d89388c7f0b8c00d893900e601b47a3859d09c90f2e380863e8073199c34586ae8037006c499803905c6249a01cc01511be006c4998727079600e43ec892d11963d1c886837311f2))) (q (q (ReplayFast.packedGroup 6 0x262a0c6cbff031a377a4fec69b0da627f24ffc9ff1852066c6dd49ff830206146364939919a24e24fec4650b7620842ac49d98e5a2632485c9e913f2242c4f649af935e284c50f89fc935f26bc4ff89af0aee2812459c46509d5201e4ec8807035e06b46414807994a06e46a445db9ace447c6d3440796ae449a090cb8f0242201c45942bb8bb6101c15d8e1c9c370e941e74dcd836a06dc6434c4d832e06740c28cf0932b35540df8cb088ef11dc626819d1329313661781a51ba111de70d8dcd0336313204dc47701352ffe5ff8ec118be06046d74c0d8322069460c4bff830606747484b95981a34dc0c98c6c80c7018c5ca819b032e2ffa049c093019133b60218d84913b33b444e818117fd38067008c7c972b314c0c98d16935309cc01749958332314a4c9c399079d24e64ca899313510ba64b282e912cd0aee15d8e0a919b233449c85910afe2e52775cee513ed04be0c48d9e81f303e40974ee58e5a27e263ac1571771302e0218c74971f04846a34b5790e233d40c08c0a870705741c1486f90de2d5c5c7917719d133b644e8cec9db3307c0c98cee9d97274c1d989f89d87274c0e78aec821f01fc0874ec1833606146104eb5931625a41b2896a9d230664613418d987a06346cf4e6f982e064c6734e3d9aaa37a40dd8d9e8bb7176c2034e0987560ee457b4de18326065c6334555828a1552630c28d053a193261fcc3f1bc231840ce8c6c9bc306640cd8e46987f30fc6f081a51be934a67048d29032a067469b4d299c8e065c6944e118dbe0e12704cde11a16068c6fa4e078c864012702c64123291b0e7038e050d862fec0d28d089c0f381c0cc8195033a302a703d137032e066c60146c383461b0c61e4e0598661b0c67f4b9b8c0217fc5cd445b88b61112606c19703363032700c193032e2fda6fec095019d37ee0d08c3e9acb35945214a7183da083a25ac4b514e137de1f08f629acb28bc0ef8a3096030f645804d578d2a0b7a049c02501263b026a0c6951f6933de1db8a2e85470a8c862479b8c861e6a18fc31f19ee33f418d8cfe98eb011c63a4b6d9a822db45b84d45937e0ba44dd4cb39966355c0df8dea9613360c6c685cb1abd0d261a083491c211fce58487f29a8318048424adf8376365a3f9c7f315be324c0df8d3883af036c0eb4233846608e46df4c8180863202470c8e11b850c7e833831d063e370269dccc3036a321266dc041191d1e5e2788796883b172c20e4c6f98de336a640c04119012f0611e8bc098ff35140da8db098df31fc0d781ad18dd31fe66e81b918e52c2656f8b09036e06d463f433b848e093419d4bf197e232940688c2e8023113c0084c4993a60f6c4fd4ba198922e846374bf181ae034c5f84ce5926a1c8c49e4ae595e22b943ab8ae8907b3394396883c8a332cbc5bd851916b9337e34d8cde9923324448c4d2d8ef628ca68aca4305d229da66fcff512c21c9c5c24c7799be33f40d98c769a1b27bc39889f899f31a6c4d5c9ab206533965b487331709050e09f814299b731c467481b319b5338e1378f8105bd32ee81282ec992f1b847494c918e6224d263ac0411915319606a80d917d91d4602187508287050c09b8d5298a304e40a38ce4989306cc0db8ce2988306d46484beb836606dc6c04bc994760ba45374bc188aa42725d0c1b518f51f3e15a82b918e91e361ea833f05b629323bac77f14f5049616482410441003611a8341214a1f343e7876f0f1a003409243678eea0d9a437cb57033221ba5cbcca91b2e06e46a64b8f831206345fd4b579ee63a42584cd411b3206cc64e4b0187c6297a56fcadf037a06c40dd8c8095bf1fcc0d781ad191115be4bc856f13011eb610a84370f592b760918d60955f260c398898c94ff2624530c98b0e66260a3e4c4f11f660c92368c6d120a110e60b784388e1f098c318c6710c99157e2bb86c90f92157c7808881111e1c3c316871a8abf1f2427785770d92157c318863514af1c3c46488768f93242c39087050e321f2474a896109ae2c723e4c72307ce1f2436c8ac08f931c941f3890b0db22ad426b8abc8f5b02f43438f270f5a1f2431e87388a8304f428a85409443117c05f4a1983da08224f1c091012e0b824c8c5d721ba26424eec9dd02591fd602181b30e9d00463ca87f5002127763728f9e82171454079810a93b3325c6c981b31a75246e12281f08fc71f8c879430f861e246a4cfc58d1f1d25d66798d990326308a402d0cd1009122620d87fb0911257e6f48d2b02fe36ca4abc02b1ead252675786f70a11251656e81231781048609088b3035a06cc6514941935a278a49bc7110c8615aa498c5490a0d24ae0c381811a012496492895f14322772492c92512ea0594580492582c605bc4d4491f814a195c2368edb2295013602682450101160e0e7858302ca452441b491b9e4a047c36a87c68993133c264808080330ba400c49098daa18921e5c3af0795240e3228641144123fe47f8b0915be0f5c53f48ff91fe29841f28aae91ff0f7c1ed8a5691e70f7c81f48e19bd6172c6f143cb84ae198c1e548c99cc21c6a169c2d31eda193243ac2150d020f8c12d83131f0a21d21c8c25b07be0e423c1c1230f05229e28e88329137106c7c685b890af13b429a8f8e90530294083858d1815208603e8fee90072e3486045538086001c2268f98824f) (ReplayFast.packedGroup 6 0x333e30d81431a0d32be5b68b6f1c662dfa63fc07d00ea13a20ddcc7f1b3a379c0dd8d528e1f1c3c1318ea49943333c65341bd994206f46f3440588be10120decca11b3a06f46574e019eda1aac3528e7a9b6306dc0de8d9e80a3017c34b80508c23184481b405180f603bc184805f00a22082026c463009928365068e3488f73dbc23d4d9785860fe2200c401004e428a667cd95037a3752643c1af035a321a46dc34111b531fe8048c7e994332846d881af199d32860d881b7194135b64e189f9075a274a6a0cff1005d349607d802e998b33147a549959bc226548bd4bc197823632691cc33031e365a3aac19d1825126624c87549a3319e43fe4cc59a4a13dc27c8d22889f11542278e5898f703bc63d4149827a0522646c2a3145303a451490ba829305246a54145828a04e46b64c7b8bc23184514cfd50015285e750856a92c739fc8b5495b992a31ea1f2c96712c60fa41f2895a92e3285c514496392e20f8c4b14b0b81d2423a514cac1161628a250bcac107b60f9c4ef4a0d836a06dc64649cb941a272c50b4bc182922f025b4c13b1aa523a60d98cc48c3f191416f45b79c7615be0cd8dda8a7315bc2c38573162514ce6aa8df10a2a37ca0fdc1fb166614e45a643a9a0f60ea451643918e562a620f6c71503d907ee29b8533167907b64d585a903da07ec1c883df1e3205c45b489830b5a16dc74a86d913de2d1455e813322c116de2c884c516290f7e5b48983077628ea1c8c5a91c0207ee0f685a9072207ec1ef438b8716219a1efcb6b15da27bc1f08e3b1a320f7c51d439183da07ec1c889ef14762bb41efcb6b1d2a095c1ef8f310b0b1b6455e43df87c23cd4448848f0daa2d8a1c8c1ed0b522bb45b58b6903f6260c2c88b15230a39fc537816107be1744739839083f72da48cd8aec83db161463d861f0b5216b42db84c50996134474a8f190ad217ec30786fb066607ec0f688e88c1f0dec30745fb8bf6263452283b51539187e2c285b718f60ec61d88d4114620eec57b43b192e625941d8898c89b7187c1bc86fa80a7014c7d644d589b6135404045b78b5216dc700c83b0b5934662d68d1907f116de73785850b5216b423c84d121ee15ac7db83f91de216dc66b8e011c993bc61fc8df31bd2233c4f4853313d539be850866b0b5a1a346d185089c03233c7b089fa9a2316d42d98de68b0b34442c24da381f646822c2c5850b12161c58f458592f216144c64d11898a16b264ac5b30b6a377263dce430b6e377a614c66b1e15276e4ed8b7e97df39bc6aa49b796fe2b041b28a98936b380465846f1938a1bc44e94419a08e2bac55d841916b51f3e3e789b5056a0ae45f749b598522fd23e7c7cf030e26d415a82b9192926d664e82b71b451f3e3e78d11056e31ea4d4c9a90e5e1ca44dc49a9936a1c944db40ff81fe3bc44d483a493b7276c59d447b88f62dfa362c0e30d8936fe6df89f89dbb113c2298e509c7b1a3c7fb86ae9a7b34f464c81b31b2914162828e3c9bc337840da81b319a137866bf81b7191d141628281b5035a36ca282cd47036235fa06cc5051ba2036461e450581b6035c629446182ae1184282855a9b97119486d4dbf8e5e27da0efcaf303be2b02546cab706ca2a326cdc03f1701357639289fa90d30be417d8080872321a41c88a3b230a29ba6a8c0e31f25350e39289f89217242c4f2460f86f202022ecc60f0bb1196632c885c90eb02f443a4ced804a409a65ec733131532b66ae82c4994b427c5b5457187ba15c2161c2c3059e19323bfc73313ed1dd63bf90430ee9327e3958ac69917301c6568c519aa206e46cd4c07980e327c0d98d42980f06bc0d68c8a974303f48374b9b9fe62d9a4c8c1971741235e2c68edc90e31b9c5cd47499ff2301a37cc1c910e110e61ed84388a8311342a04137845a235a086c13702190ac637c82b08c3704fc628447384962642211c473084507f630d81fc808b01143a444a58cfe1292641cdbf04f230c201eccbd007a320c0da8ca4996737dc56348cfa1fa233c1ee8af8988332cc5f58c40808f011c6764dbd93161c9c4c74ce98d3640bc3958bc8989b30440d08cdc988f2fb40d08c72867f0d0419f8d6298530adc6234b9b8e4e411a5c7c0d301b632fa119c2331b7a08d46e541f99bc22e3a0c8cb9b03f104be77e812f032234240c18cf4832331340c88ce8825f3bf46148195025d3bf677e8cff189a349a77ecc291bbe05fc6d74d31828a04e46b74c0781ba0cca5fdd0eb0d852e3e603819b1a61101e2038871171e30640d08ce8971f063c0c58bfa940b263c3958982840b2e3c88b41fd840a07f2443c18b140907be01281ef110d2e760718fb68073066c01c47718ee2420a0fcc1f917393bee07d906e9bf730fc34f84769a170f3c1e6829f066d2e565ca8df51bf6342a77bc02b08593bd62be8aba97e341741e64bb1976211bc5e54a1f943e2fc276cc46d00353b2e765895c9d833b640c0817f18013a462dd89989ae305e46a4c5a309c135061d783b31489343633b88a4998f331c0d98d7098cb1b7c11249fd8b761b4c4fe47ad87c61eb2614c1a3189a062c6cb4c218db61b7c6a04bf988ea3fea5c7c6770522193244ec89d1ef52d5e7a38d0c90e321c4203818503362fe250fc0db18c928160d081a3184127f64fe8f4710790a5614a9158859b0b3476a49d993b2)) (q (ReplayFast.packedGroup 6 0x34f44ba8ca70372352a4bac1af035a3212271c975136e0a8e3998d14805300a415180291e46077401486c31d7201d4033807d01f61db484381fb1d2a2d843c8839f012e42546a085a309c52d860ee80291d2a1a2c3618eb900ea01ec3b680fb20b607ec1f788a51f6e19943358669042217ec5b08d53192a448a014cbe9189a11ec0ee8f750db62e5475c90870eda01f40148ef9028d00a623d85a300512e563108b94989b2fa441e4c47813215a40bb4be985c607ec1e9866b1d2a1a2c8be85691a4e0f4c33581fb1d2a1a2c86f917d0ad205dc07d80fd07320e6c0ee84af136a354a50bc6a50d5622924dac287134606dc0df8c4d13290a1e4da8be9188d07ee0fd8a17050e0f2438b90ba83f720f414381fb1a460a1c50b8a2883f7285c0fd896295bf33846788adf1a99285e5f89045142d36b60b589ec942f0a1c50b8e95107a0c1436e84c50b4d354e6df89ee98f307740974a1797e207ec50b8e9517e207ec50b8e7f050e318641e83058cd61a2c158c0e922490a1e5f881fb03ba06320fdc28703f60f24151c71510790a1e0fd83c902f2077479182a301f63ae474a85a30d160a1c8d042a3a22e1b0a0fdc1790ad207ec07d8a8917e2411441e8175012e354c8c841fb97e207ec822883c83f705e40ee8bf10d86225407e808b0ad23c8c74a8d950b42168c1518305173632540fd8e4285473c6c0ee8f231d2a1a2c3358c6121ee0a8c35785e7056231e46df9123039e162418f8a9c98f307744f78a6f164e2a4c89180bd063e065c63c4d9d9a7e1bb47154d53812e1daa69fc6eb0dd2389a682ccc11ba5051e7a3814699a7334c5f58dea993734fc0d98c9a99e306d40d88d3e99c3376c6b981ad1b59300e37486ed1c6113ce06784f301992da66708db90eb31d646f94887999235cc0dc8dac83f3221c601818f19e1068672c81f91a0a068461c41479eea3f0a0a2c147028a2da46eb447988f241c2544c0fb1129280663282e4937b277c50d89bd15122802693c5a70dba16aa1c1c10f0705348e345868d0b5524960bc8b67124a1bb46708db899d7338437685b316cd33866708c2503363672670c185031e30ea66fca191dde084266ec70f0f25333e0f58220996f1c9c54d4b3d967a2d02634c399079130165468a8a88f711ec6024c5f84ce3f52627cb85153a0d945624c439fea258466f483d907a354c5b247998852142a10cc22d056e04dc10c87990f69062e0c58c928eb3060463440ab8eb202aa616cf47185d2d8658a8a931476310c5b043499e3a38ea19fc349067e35ba5f4c19b032e2fa2401cc4f0336373a30dc0e91005115e06d8456856b2d9c6938a9283df0ad40f741438c36050a60dccb7152505260a48c2c981b0a44152864c97ff34545bf418798be061c6d74bfd9a6e397427d8e56949729345258a76831b06345ff8c0d1a45203e6cc818b1a01064e33a8673220505fe0bf819d032e33820bfc80f1aed050e0a18ccf027a33720a4c14917fa06046754149832605fc60d4147828e0522690cddb1b5a05fc6904cb787562bb20f7c2b9196d07ae0f581ee8d27090c3494d2786ca2af25e6caf506ca2a92546cb1d06ca2ad232eca8d1659011606a8044830f061c6934205892a08122f2cdeb11c237946e385e517990a160fb865d05093d8e61d81a11a0d3d6e7a38b209d8334cc6f9819318d1116e3978b4c864b11bc4538324888f116c2234e87966210dc5be4a89875e095c05286631d0d0ea683d83a9151138267e58b589b2b382454483b31539364e0bf8c7c901320245c44d1f8e4e2c7267ecf5b165533be27884ef166528b65168107146931564d18f1118a930be05b84f301712e566578b94983f00940118ec10239307660f8c2f0336061460e4c2f9b4e06046294c1f9b2637440c78c2e949344a4524819b030a307a524ca491b29316662c8cfd032e06146774cfda28a347a62ccd951bb2062c67e4c5598aa066c6ea4c018a4a347c6ec819318b11496292819703363002524c18f18611dee3bd8a489ec3101c1cc89a29e7b1a042064ec78e4629d26c8ca9115760d945ad480987722a7a223cf3d088d20165ac872d16b51e8621b8804895319fc21b880910a212a47b28ec684271c0433f82128caf15247cd428384ae0a0c3d0882d1d0236422b2c6571ce615f423680a51db50f2e23683cb075e159225ac4b514e9247e2bc891e896b12d453b4f5d96b61c9c5af4b3d8e4e2cf27adc72716593b8e2be8da68acb1ac42b24e7b961e070455a47c387b62b0a129c58f0b222c3a109c4370b8613c479f87c31dc620cc05d825310a2084c17245658d6e1ae473d85649eb31c845ad4f4f95f23d2e3908af49e6f1c8458e4f278e422cb278fc32f1ead3c2e3908a769dfb15fc19282151eb13bc63918b4a99bf337c5c047c98e462d6237fc5c10d9a1bfa3abc4f1086e3cfc3e4883310a21ba43ab4ec18cde3b02771c46f1dc60c92760c42922153a96300853e9d4310dc2524395861a0e5273dc703231539ce2788bd69cdf2fc438a4e2d8dd21bac716421384263b1a71acec11c6939660fc8df085ff09b417f4cbb81f6268a602cb67234e2d925e4c239197525d65e48b64882b10a420a492b92ea24ac61a817f180938d667e8c31030e36520f8c27103e1030e34980c29c6715ac6cdc6430c8e11d48924d53907a366a2f9c0850be5) (ReplayFast.packedGroup 6 0x40b488c83329b3b43dc7b68f44949b297c52681c114ed35c64c78a0393121c9c4c549d595c639ec58e49c793aa271c0e08a029427308c0da8c0e870341ac12a83808d3b27d439389f685070f2c34e828293c33be424049d193c228ac50981c113a135260918ac49a7f048c5614d3d85fe1daa16cc97b12fe23b44c342d385b20b4a646c1c5164128760b78e8c8fdf05943f7485f87c62b1a0dec437130d06ee0de885f037527364e68a1c929f0d944a74207840e32324ecc9d91311348e77589f4879705ac1e54d1593f6265e4fa872313f11eb634084370f5a048c10a86bb132d33ae0db8d6a8a3314645a74cc7998632e41a18c88995b053c6d689d28f9f26343e7898e8fef19ac3fb88e7225930fe61f89e8991b26ec1dd89f8990b27ec5f3cbe713ed1ce639c887e9807300c7168e4e990734fc6ce8e4491af1ffc46b4c798cd644bc452912c928305944a0417b87c205ea62ec67d09cd315676a80e11959030e05c911b00ee030a625c3e715890a6e14d82c2818742c405b80b905b600940614c3f93ee14d44f54bfb92ba0f9c4b54be993f20ee44e14a6387ce29324dec5b3131d24165a08b3f0e462cea249cb21163e1c8c58d400d82720032202c5bb1b95015e2498404806f00dc02b47f582721fd2006c1b50019154e09e85528ea311343a8474b8cde1d2a463c3d9118d1f8e5fd812e82171134085458387c21f8a2b9c5730b05226e366889a8f9f1c844c5478d940a26222d9c9890e4626321d7c24b06650a0e1d782828327064c3894355818e07bc1aa85b30a5a1b7c2a845b393ba04ba2b7c0fd112907be1aa81ef0ade1a2c0748fa1098a12542b586dd0b4d15be01480c70d1634543458179151215a4646833883df031c0f7818c87bf1c741d04355818e32120f7c1ef0052031c3bf82e30d8603ec3c687cf113a16842d186df1f2a0d546a9899513320f7a1aac2e30d86354c1aa86ad187d07be063877f0d8603ec3c6889d0b4624140f780c705c61b0c6a9899518960f7e2d9856e83df00a4063878d0d8603ec3bf889d0b46241436f87cf05c60f7c0f749258ade26520f7c77f05c61b6c0f78d52920b3e940488fab02e907be23b899504d215bc3a481ef14dd22760bc9095073d1f3e7eb8c7886ab0f7c5b383550dd62cdc08a91191a091e36063871d0eff1c5474a45b3932a16cc50645a5806230aa2b7c5cf0ade3172063c1dd018d09a63dc8e3c82933f7c28440c7818e3d1c0a4414f82ca058c5754149818e05241718c548293031c7a38029018e0f0c2d2826914c60cb485d8a4918960b8c4ee8ceb024224dc492877f1379031e67886dd04d2031c67883cf0b4a41540a48e1b09723f620a4c5a504d2031c678883d0d160f3c82a839717d2190c2b584b90b4d031e0638cf10b4a27746f540c799e21b7467885a504d20f3c36f802920aa298c5fc80c70f1a053c0988133066e01ec03a913b004642f474f81491139031e82a883d0d1619a43268273018d1e361e78d53107a1fcc34586691209052638e81490f9e38d43c6892a94c7169413486a9a176101a2d2c6a919e216842d28d268d5300a46788d2319e209a43548c83177201d472f909b14c5320e1349117005233c46918c8289c30b8c2704c8399e21aa401481152092298e41e82690d520f3c07d8c470d1645f46a986a90cd209a44c9802906620cb48778c4b0d561a9c4ca803d211a298c50685b30dda1ba451d8cc719051f0e3e18af48d5333c401486a91a470f0c7a382e31ae11aa667882690d52374c41e46a98d5233c46a986df0dba154487789b499e333c474a46a984d23fac4c98f470e22199c6a4847a8d471a8c3544c5589721382531c99518aa1bac6694305860a298c5604c61804e19943348f569897147c4cc4803900638722e2c6490c8a368a1e3c18118950c16560901913bd09a601483c704d20a442e2883d1a7a0c12145c35707ed09a60ee8029078e20f401483c707821714134829b0516318434582f718f200a41e389dd1aa62fa46eb4c7981f631e2630c407107a1a2c758817884d3077401483c71a4620f433585c518c20cc43cd868b0c9a09a487b89dd018e37ae6a98dd78e3a1fca691c029078e0f042e28c6101f620f463cc68b0cd64682630c40700c620f4877871d050e3d144d182b914de29dc3978a788b8b00a41e38e9485470fe41fb81fb86ba1712014c02918c20a8c0fd8d23209631e438b8c2e8547318401481fb078a30b46eb8c6103f60f1469180290dbe41546e9830106fe077462c82b5136e0a8c5c84dd798c233c6171847a98c331846788d2303f600a474a83a10e3e002c1338a2898c300a46918cf11d2a07740978c61185d33c6678802907a607ec1338e951a7a20f26e9c68b145136be73f85aa9a4700a4691819303f61c4c1e28f47220534f6345800a9a4720f401481fb1d2a1a2c68ad1171616099c0054cf1907a00a41e983051d292d864f7877f13e9138e6a289f4805300a45b081fb107a11ec82590550dbe0c041bf81dd1492138c60e4ce19c0a0a9c7038ed704192fa632684af1bf92d860ee8b6100521b7c1bf8be9192b31345244be997d2416c0fd802916c241540ee8c950fe612e42794c958e3a2d82063c0cf09a2031a642cf231d2931364e189f706ca271243cc5a910f216b25f4c1dd0052101a5cac1dd080d2d861718e9492eb))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc36c872717fd138e7a3895d05c6412c82b830120ca138c2958c1c8fef3d1c58747db8fb60b8c59d47dba0961f6c7ba8b388fb7194459a8f47161e11b451a897d014a15f44f48edb0a691e2620d857508da216c8b888328a6b05947a441f3880e25720a7c6d30f122bdc57a87db0dbe3dd428889d3154a25cc09181f30f3a0b8c57987331c32165c0bc8aeb029e15f46a341f392e62bbc4e9848315ce13b429a8bd90b1a267c575889b0bee165c83e81f303ba3b0c2188d0e8f131c143fb85970f111fde5758af70fb61b7c3fb89d302462a923fbc7db1e8220c440c883310a22bd43fb85111e1e1ba436d8ae48fef2bd465b87f70b3a1e223fbc59d160d1f6e3fb87db15d238ac57b47f78f121f6e2cd8ae88f3b04b47fe85088f132db4576474b82ca15fc809473d8522002a307c9f707c22bd22b1c1910b5d13564af8f21101d06266cc81891a0113262dd8508897740c42b1846d161d109e4678f5f13f5108e3458dac882b1c944f7401d803a1fda1c9c01d08290dd600e8d4080a70074029432f803a183a0f6c01d03d9098600e84d483df007443440ff803a03fa0ecc01d0991046600e873c8137007446f4097803a12ea040c01d21a5005600e801480d700743a54069803a1f6a033c01d1265018600e806080cb00741ba404f803a24b2025c01d124d012600e8ec4805f00740174021803a020200fc02109ae00ec36e8bf9003e25fa01dc6d3018d008601d86dd004100ee36e801d0d16135c26286690d5e119c369871d0db60e841cf805b21de00ec85484230e7a349a01dc01d08ce19a419a83330496003c26a86271fce09840888203005e28a486f82730135008638e839f07421b6c369904d0dbe025c8968791098a00746d1913b084e446422283350846349200fc68b0cd245f428884d7098a39fc2d3401d916e019400e804f00d600ec00e804f120500760258a0b00ce019400f801d004216ec7ba8069098602cc7ab80490a0e0462024c89f003e0074203804902e9012e0ec804f1251012644f80490096076e20386c3073226d2034c04f00ca01ac7a384e4809f019447a8069110a01a444f806700ca007c00e80210092012c0ed8175009e07bc26b80b3116e26541cc86c30232045c2a48f1f0a0d013e0ed804f09ae227c49a8591115a0e4a027c89f126a16442c7801f003a076c2c9859500ce0194027802100d61b5426b80b3128e2c444a1893f086e15240d08507022e0cbc21641db83b61e721c9c1db127901a60ed8935113e019c0328049009601a4035839311861e24455894c8f13076c1c988a909ae25521c9c8a907261e2447884d707261e24024804b116e24d444f88ef115716440904789926a1c1448c84d7113e24d4024804b116e22ac09085910b2616542ae8c8b162224fc21b87890daa22b6390894a9157135c49a8393116e012402587f307aa007403280b3115e22b439081db1156252c36b88fd0b5d22b649a889f11a615fc39088ac915f076c58183fa915b227c46e88d30daa1b5c0b288d918ba2342455c93503b6227c02580a51c7a244c0918165181d22a60ed8e3112691e264a98e7f128d0e4e36c81ef83b624bc49a41db8726019c44f806503b6012c36981ee87271b6c49a889f0b2e166c2ce878903b222fc45d88b9115e22f42bf816b072622a43ab8b0311821b6445541d98b2e16742cd86db03b11e262cb859d0b361b6c49a86df0f120764455c89f115a22fc45d88b911563bf445e41d980ca019c0ec801d003e05dc6458923121a10dc480493585c624d2648c68b0c9924a667289289607098c17b868f1605246649a872512311e261f787889207324449447898f12240c8c04e3d925e1b5c4864e358af61d5a50ec57b143924be49e8721125d23f626288fc9c631c9449e4cc7817a0f8c6634db586ae0cca645c04f0092012c6454cfd9e6e2c8265bc72f15ed30be4c5836512d12db63978af4936f1cbc5614941951e2ae41b28b4c923b24744bc47c39b2a1f0c4c648718d163aa23e1cd950ac20eb44b9479784c60bdc30b8f1b1e851c263528e048ac336544b441df82de13c418983d90f2e1c242b041919e8e3dd4715900b0dae38c42dd85070816166c1718599126e1b9437089b703be10644a083f70c42064443887c3208d06466da8db30afa06420efc2e303be2dfa4dbc2e30b7641948258c2f06fe2db44db8a4902a6076408b8079028d2db68238b6d0e4e32dc67e8b1d16e22d6c367846f0afa4202718ce2b0b360b8c6b84e2d83ba0d52715c2e31c552e365c680709c571b7436b847a9c4f27d41ec8af29c33260c06387149c0f151c4fe4dfd8b4227f21e5c57d079517b632f8ed8897f17b425f805a8e1f0a9c7028e070e1d31262588fc691d323a46b741478056051a56ec6671e1928962c5901a942304841cc91229417019c03281d8940f31241f383d915f1070650581c1140d16d651281c114210c7e2da831e905f2e3474b46b582de13c415f846f105e1ea2359c3e315b90e4e1d986b304ae1ad41c98f011c312c1612d82151cc52a0e57a872715f1250684c872712810a0e2be8282841f083c01280b694d329e47638a830e4629ea526ca4d14d1283e03b8fb6939b273450749ad935a25dc4a08b049bd743b44044dd78e0a32125e3cef1178d374e38289bc9b973e7c30983349b5b19ac75e4da3a276) (q (ReplayFast.packedGroup 6 0x15342a78020819b01044d140959c9639346bf8d2b1c9213ec085407182b61f1a013c33f0bc100360fc8186800f35dc0c18d5480070ffc19d80df00050016376836c8007001419d89dd1a8e309c6cf818d00060c5c198832d1b4236ac00384b9004e307413c800d1b660b547b8402785923b52003c00506760634001832d1b560cc46d0831713ba001c6dc84b908ca16ec36240079a8e36941a18235184e367c06b8139008600c400380e31ee20acc0f387950f9a1cfc1b484490a7603240138070800f309c6cf80d7000e351a001c005184e367c06b818d067627746a38031217e009c0118fad022e04746d5807d02ae13d46dc80f7000636941a1800713ba351c038c6c50b621d446db8bbb2145000e19d8005031a42fc0118fad1b5603dc08b81571b7201d403d807d012a00946138d9f01ae27746a38139019a307400184f305660b5416b850519ba368413c84570b621b12001c025184e035c251807104420cf400140cd824a0b2419e80cd000f128c001c003000d03de1178235047236946d082931b4d001e2608db6800b0cec257818d000a0cb42e48fac800b12bc002818d06ce031c38e86d70b5a16a425e856a800b12bc52484b9095e0d9c1668c1d0472036419d89dd0bbe04ec07b80e31ee2032415982d5004e0f1c1a185bb0eb200140c08401088214442f181290ee60872002c553000e001410b41819be2060463342d385a6417a2f0ce17067e35fc1a18e2e86cf0d9c19d8c630302037c6f443c7878e37221b3c4af031a0d9c5f885dd874a19143888fbc86cf12bc0c6833b062e0cc41968a490bba178411a836713ba177a2f0cdc5030231122efcc17030235522eec9dd0a090d9e07b834102760d9c46d44af81be0cee5ca82958b7e101a065c4af0195093e123824d053201ec04585dd067609346b782471abe0a646bb831b049e231414a8b091529177607d8333022d174e51485e1051a002a2e5c6a51f42125463d45c9804642fa162c68f058a1aba2dcd0c71ead16de0ae832f0ab115d623384c7004115ce34d88148a8f03a40104503849e0182253cd4313f5105e25381970346376a020c1e303ba105c0208c351512140c89691168a07022c843876d118a141a020c9ef03c63e7c0ee841700822af409186d7168901064c189ef0396073460a83ff1bc206746b985f51e2200f46b58239122a322402086e70a0635f43b680ad0de60c5c6bc8beb08a61552281cc890082022c2818451118a35e2281c555106a0c5c27a9086882f078c7cf81dd082e010c01886e713de260c2818f110ae600246ea813b0a8e379c2ba8459104e20d4789812309ea1f4c843831706d1116611a84591b8515d606890ef1955151e63a876d015a151c379833111c2177c4a24573833643bc4ca4503813a173c2db44179306353c0cd8d7e83c707740f18983082e277426a4417930627bc6cc87f307fe308c0cd8db283c727bc4c181e303ba24ac7cf8417177a30d222cc239045e373c1498dc6882f06b40c08c1483c707744f783ff03c613544c141e39f3e078c3f941898312060c0ca8cf2836332840d881b719310ba6174898888270eac1e2869b13790f161d5869b0da627621d5c3ab12f636f44c5846b14c2166c4bf85dd0db6261a1d5c7110cda26144bd846b0daa1b5c4c3897f0bf23a82191c0ef0b7621543b58a20847b0f74237816f17ba1adc35886b9147d06f60de897a82d70bdc13191928207263c08180a302d613145a0880917121964598410381462d0454f816b1706040c328898f17120ee442e84c3166105ae7a380a2820726ac0518673153e2d0438983a7131e2dac083857313f5006e82b912102c20e9c00d40a396822c842ba841b09de028c32d855d020625dc36889ad229e2032081cb210aea106c23684ef0e86196c367826702d620cc4188f011ece204444085b9047a140c1908f05020626e20b5c85b1641040e1e286751f15028e34e865b0146172c081880d02d62e4c4cd823d89de15e4368416b82061fec34e80a30b9617242368b410aea121a081cb410cb6040c082c82d10b5040e740882d1726266c709863d0209028e3bd863d014620b40818b9313360416277857922d9040e2ab8b4081471dec12e825f0c66196c186869d0d9e20fc3bb87bb0f12174c22c85b9082e104c4d289510afa05ac1d58a15064e0c8c0828103047a1cdc051873e8ef7196c3bd84ef161e26940b58e130fc23c047a4477b8ef6196c41f87890b7226945eb8f3b1c251e263dd830d1726266c1d58eac8ef7196c7408e131336196c7408e130aae26923a1c98f0cb62c845a08743148d1a765908b41083615d4277865b0b02211c40986d1131d196e550865b0f122a8a295cb31164a165c593428185c61b7c36c828109c71a744fd428189c6077482b82e320960a0470490570dbe412c81781c90dca14ac5a5898914ea05941f48921038615f43bd8b2a85031b7c171904b20ae0c048328281100e1b7c7a386d9101e3d740b28ee2901f347c590480796b205946d3857d0ac73d1c58d4281a0960a02271c6df05c6412c82b830120ca138c2b188070503259c1d3898912ca25a44c7867907d2095438d888d0f4a0a045ed48079722307482d8089100d158e36f90570dca412c704902f0a562d2c4c48a7502ca0fa449090a10ac615f43bdc4c30ef514ae82b904b0dbe) (ReplayFast.packedGroup 6 0x2fdc8778c26835728ec5a98663014a15f4236816503561de424641e38032078c17188211d7224da0f1c0190b2a0b8c49b81519f823ae204ed05b0139047600c83c8813b421c08e85c9007307240908185007100de171809d0b1a161c241857d03c602948448037166e2cd400c8593217616547e0811f0d86101c63490ef209226d44f44037806e1aa438a801917e2440c28485bb1c321e8c10781511821083e09d86d912922af41a08c00806f1c44333871500323dd482d8c2d1822010c1078eaf18d23ae43b68c31028a30d403d862318760d043768211046600dc1b58c370fae100c3f685411871083e38a801917e21c44321856b050230b482d8c11032227b455d81231685078e0f1809d0afa161c2418019041e3ae43b6908700ea1c443338a391476165440a8506841f02742c68587146a132451d41e3813a15f449b8a38815b16fc014409da11202b4052801902f6027438a83a722c6078c82d8eaf0eda35546ec8df306821bb451786d91485078e0f187110cce02b40528f75147a29041078a430c021c9c6fa90e7148d083e28485491c0e28ec3958a4683c702b4052809d0032421c5168d08813b006405680a5013a000c203905b024226ea0bdc0191cdd02b624182e3015a05ec0f141478032045c0a3811e83c742ec61e417b9eea41d471c90c3223a314c34f82ef18d902b624180191eea02b400c8f75153229040fb8b6e815b02b483a90c304223112056cc3d041e371200cc221015a006438886670e2a0e9c1e18f470fb23dd458d8b6f14822bcc0bd8b590b2e2e0c4fa81e31cfa1ff459d87df0c6a235a0bdcaf3148215f41e5827917061a0c595859915e62d2c0bd89f484f3170436986df0b362dfc5608b4b13ea1b0446342218e2a0f0c7a3822105060b2413c814f15f109e63ec8f470e2a0f0c00c80ad044209e414182c9059a2cd451a8b410aca166c59942cd8fb23d1c38a83c3074e02b4110827905060b241668b5f0dbe1f647a3871507860e9c056822104f20a0c16482cd147202947ba8b550b1a12247408257157632b442042cd923e452c52388370dbe3cd45178fb113750b2659086df0da62752141cf750fb23d1c38a83c3074e02b411082790cf20a4c1418a3114723e9c4dd4283995a02941418ae715de2bac2c68d1d105a1222141c0a505062d5459a89ed0b1a39f4740848885272b8c5898fa713c909e605680190e2a0f0c7a387d90b2e09e45198ae3164234644f242798e2a0f0c00c80ad1e8e08847ba907d0862165c3ec8279147a28c451a8a471376106c2c683e10e4e39240668a4284f31c541e18019015a1c442c98f4704423dd483e84310b2e199c1d38279019a1b641498b4116ea2b1c2c6841b140e3922149c6790526163416a82c915de0b344e942d593d62d1c166cdf722bd0b2612b84ed0ffa27c437f89c485270a4c573427984f2163459e4279950609e45a08b75170e2d44769885684f319e414982790ffa27c2149c7fd13d109e633c80a50e4e122430788c88443078c3ec8f470e22190451480ad0cce1c541e18f75044209e437286d70dba1b8420c8621195e203c052857d18d909e61108f470e2a0f0c00c80ad074e32b413c89e515c62c4c5888293164216747f28b0d0ace19ec32a42938cf23e9a13cc0ad0e2a0f0c656822102f21f6438886411452029461382790afa2baa13cc0ad04421c0c12b828313da2d0c13c8d1916bd09e67ba8b550b8202b438a83c3195a00642dd8179044202943ec87110c8228a461287190b6216742df852b080e3a244ee8515181d088605680190e2a0e9c1e18f470fb228cc5188a391376088451b8e73106e3cd47d88f89145e1b7c52342218fb2166c37286d71ac9078e38a83c3003241f47a38f750b763d5c28340ad8e22199c4c480190e22193c38a83a707863d1c3ec8f75015a25e44b2898512e60eac12b859d131e19e40f186d912d5078e2e08ee10fbe10342ca8980815b1c443338a0300323d1c4bc898f0b3a0eaa00cc7110cce078c4c180190159078e38a80c70033006438a83c30da6033636c83f680331c4433380190db21b7c23d40198e22199c38a80190da6031c53f40ad997a262200cc7110cce1e34388866708f61c5406683c3003225c45038c9e80331c541e181e3228233b43ec8f4722060774388866708f609e436b80cd0c823dd44d180ad01f60cc40ba86d50de6110c79688b30032278c03b902904421792066c71507863d1c3ec80cc84f31c44333847b0e2a0f0c7a387d904f203364c181dd03c6329488180cc84f31c4433386450c821c541e18f470fb207740f190ef1e5a0b8400c8775205234446f441e38e22199c7a3871503ba078c36f86d30dba24dc063895d130609e429c850484f3208409841e38e22199c23d86d72141006638a83c30e2219d432286411e8e281413c8019194a078a13cca050e2a0f0c38886751e8e09e43958b2115f2291c563889913f509e638886751e8e440c50287150786190413c89e303ba05d46528cba84f3440c50288ff19d2077440140198e562c8457c8a47158e161c00c800305c229ea10ec3570669085e204802e83f3197c2368a1c80e3056403841e787c62c120c4cf5916b9061e0c48d208303105c1a4413b9ec21b0a09cc471093104a607385d2824b03bc2e5410ba1be2e3207bc48305a1037e606833481af))) (q (q (ReplayFast.packedGroup 6 0x2bc084812703d61a4c7498ec9092e17641bf412792ba04846aa8de1073a359c64782751ac608b415b81d712ce16c46ab82f105be03cc2d5410987d60d4c4b380f5856e358a079c6771aaa09d47688d63045a0adc0eb89670b6246143898dd30f5d03966bb810102fe19dc06d8d6f1ace04fc13a896904ca03941c483bd0fce1fa43b487b7021204dc0788d631a1a0d4c34940e5820205fc4b4821d0e3a0fda06dc10106c6036618e833512d1025e6b38c8f01aa0b340198d7704ea03940ff90b91ade050418e82392186025c75d874d008a0acc19e8ccf1ac5025e22480971b12114424d8d82819735dc13a8d67191e03548458ce71afe0ae406580e503fe35bc0a0831d04720bb43da87d11d6e0cf401381eb218643fa065cc8f1ace35fc15c8d77182e38140cf903912cd028e67e8b1e812b0064545406d81462e7a032c9f113f227a442289e480b3281c4e240579c7635dc0df8cca808f0d5c1fd404387b625ca000c4df1d4e1bd426f84dd00ca0cbc02985090002093436a86a500da015c021850909ae45e426686d709ba1114171806f0dce016410883d30bf6011a02cc4df0d4a135c7d086ab099a399402c82671a7a3ac44f0405985c601bc37383cd02f20fcc361859707ca0252023ce031c8e390c6bb8e3f1c82331420e404380a6137c26e8001049a01b4352804300de135c0908fa103e5010e35584cd18a9000626f84dd00ca014c36b804721de184c0378003200e167c284800109ae1b9c2d8814300b2010c6f98dd11bea355411d80f3104637bc8bc82c90cca036416280ca808701bc26b86e70086362472e8e231b7208ec06d81d105920b52021c06f09ae1b9c2d880f51a8e36ec6d3804308aa08ec8d440f581ea425c0938d8d1c4a395c06d87d503a6145472d412788aa07546b385db1c3e049c3ea85151c41075611d80db059207446c140599a66342469b8d1719ce33d422a823b01b60742023c05309be1374032800100b2011a000c6e70daa000202cc4df09ba019415540478a1201bc26b86e70b62050c0238e5d1b1a37d469b8cd903662e3c0ea87850f0e1dbc41280591cb61f545fe8f551cad011e0378047047608dc1188dff0a42382a023c06f059a050c26b86d70dce16c434d8233171e0b24023887b0bc6182422a82d588a6394a166c04319b5011e5c781430dce16c40238edd1e26224c1668835220e1d3c7d18735132a0acc7bb42cd99ae36243fa8e2285931a6c3ea9179008e171c227860a8467050c6f98c811ba232c422a80d5104e20d429987d52229014e0aa80531e4a0de4033406f80de08cc2a4805389ae137c26e80530cca1fc4024850880a714240298ef70a0d01be119854909ae1b5c7c886d30a0e187430a90ab0a461334353806f1e1a41f42d74253923a2632037c2330db23e4436b84d7099a17dc36986d505c601bc12982850b222c445328b21161a23b458c4285931e0b644b3406f80de2cbc5bd8873169d094e4b58591156908ce1718233167e08cc26b825312f90a0e4fc858b13c909fe13f84f704f109fe6bc8ccd0366378a119c4d705c64102037c2331621015e03782491ed642d407784dd00ae1dac1978289143109e67958d7c84b32fd460a81b3186908ce5c58ba7159a29f44768ba2844302e424f882e8293003485b812e81073e0c214866f0942119c04140a9930205241108983098a3d1c05485ad0dae26a2110c4d702933d1c4c089bd015316843698607044225a42cb898312ba39fc0548669202a0b8c345887121de108486f811914e21dc41e881750b8a03f428481490dbe448c1c1831e8153088436985a10b2e168c11985090152408a119c2330b42181c4ae85a31cfe1db482d85071f8e1b7c12c42338b42165c2d18e7f0d3627f42848c7f1d71088636985970b42088428389990a1908862d08607044239fc36f855112ba165c2d184251f8e08cc05485b708c20cd412c81f585c607d212cc96f133a269c4d886db21ce048c4d98e831b0d08ce2d086071cfe1b7c2a88597130625742848113046625bc4d38b7f13621b6c87381230a6e26cc7418d8a846719a4345801f234108862cb8f47155d07d61e7801f07a5078e397898a839b1bb4801419188ea0e4c2a78f9a823b1c944c140bf9bce353c28a8de4813b1fdc01bc861090642ec241803703921c5404e8019023a1be40c887110c82199c28485bb13de43bc23280bf1cde018c63490291dda35120c8c11d0e2a027400c89bb138620a44f4411d823a00dc0e4801903223c94524811f0e2a02747ba87110cce0c3c0e64191806e072408e8715013a00647ba89370e22199c0c885bb028e055452481ab039b451c4ff86eb13ed06ae03d807d0355051e0a3845f0a0d0646014819103971b4c2d4411d8906006475c807d00ea1c4433384eb0032421c38886671d72120c38a809d1eea3f042ca859d1df23d5c49884e2813b120c85d811d006e072404e86f9027606dc877828683572424465409d82020e9c01b81cd0396073c24180191eea078c0d5809d0e22193c110857d033628e44888b551522243c0fb86cf0466211c42488010f4e1f04142827f03ea0c9c194863d04b208e41888e29091508ce1718b5915223a947358b5b081624c2110c019006e16ec04e87110c9e120c0f1905b041e029451c846d0a6a20cc3ff85cd090d083e60b81b3035a) (ReplayFast.packedGroup 6 0x27e44f486c912ba03043ad89eb0e421b5c4fb401393f603cc4f2846d01d627e432f89e90566257409b801b138a004c060c20717d1004e4f484ef01e6279407589f90cbe1b2437e8283116a22c43ad85ed144a21744f5816102d2059c43f887d10ee22844f3800310a20c54208873b00261d8c3fc80c104562f4c66a8867087a27cc297918f068e323a09bc0eb1d9627a407589f913f603cc4f2865f144a21f443f86c90bda11b427786fd13a604dc4f986e30daa1bc209bc5c30cfa0e2c42140eb81e603ac4f240f39e8e03cc078812793de04263698dbe81e727ec07989f501e227bc39280f585c627e2079cb5701e303c426b89f481e33d1c07889fb0da63baa078cf4709ae265a075c03712b9039e68a89f9190a005e30a8f6b09ae1334072840b13ca279c29885490daa27a44f98fe12042005a072c0010df503864f486c90b2e16742cd89ed13ce15dc6778df91062204427f86d3187d03761d3833517d1036e06d86ed0dd2316a06dcc570dd631aa028c05118fd036627c8b3681a709bc67190f105c1032e05e8a76815f02bc05e8a7b0e4229e2057cb310e422cba054cb850b222c72053cb311e4e2cba04fc18916bd025e01b8b1a810b190430f403380662caa029c35b073d013e68b8d13056e31f2023c723153d01165628b8913f22d3c33c845c80672cbc3918b30802316d457840078196001c0088fd7015d004678c80071aee00cc8458d55132a25740cc80108067001c6738f191aee02140cf8011982e3f5c87540079e3205c46bb839d000e0044673803321d6305c0cf8c470ed60c041f780448067001c0088f191aee00cc6aa8be301d607740ac80d901c2305c14e908f1b360b0c26b80468067001c0088f19073a323c0b8817f12ba311c02982970586259c019804e80a7339c6bb8d5f06720c844b4404f81b2093407783068023001c78c8d770022038460b90eb01ce0a746cd82c3024a011e073824f060d00466478f19211635540698007059a05c4623801112ba3c648458d77008e09342598eaf1b6a41fc82286d70da61bdc0f680531379011e13a908b1aaa034c1ce83891ade011c18b8373077a225c3f48c170eba418a023c9691d720c6c03d80751abe0a5c161830712ce00ce61480bd12f5004678c908b1aaa35dc8758c1712ca09f46af8247096635bc69880db02e2311c00890eb182e00c41ce83170e3a0fec01981570c4636243518bc080670b1c6b1822f21d6305c018908b1aaa03bc184802115ba11244c685550e5e1832008c3eb0be1001e00880071ace011c05340079ace323c00380330022042406c4033800e339c0198d671e320e746478d77009e355404b8c17054e052c702819f231202a2027cce71e32323c0b88d7702fe25a41908c471abe02a41f790f7008b263c38a85b2800f013c6bb8f19211635540198eaf1ade3ae403a839d191e00444b4896b000e0c6c617908f1abe1b5470288f90089013e822903b0db200443e740339ace323c027908b013e35541ab8d310065013e78c833904021c74027821d0fb200441fd90f71379027e3ec908b0022001c4c6801d0e3a374a022cd771ace305c15381990be603746b140119aee3c640708c1701ca35540578c8f00222c2a019c357008a35ba008c27502fe359c78c839d0cee03c415484b31ade34c401983fb008a1c5c008404584ea0c5c022403382fe3c642598d6f047234c4078847504ea35dc06a80e1182e0e741c482b3224243dc17687b30f3e064c008831717920efc3738961013d00460bf8f19096634c423a8d7701aa00cc5f481cf002103c638f8ef281cb422c864809719cd03860cf819919ce422c6aa40cba1de3c62042cf191aee03846b3808507fe305c13d8965225a1e443878a0f19c102166bb8d6712ba3c640b98389191e26540658047010903864ae80e1132a422c0758ea701b1038678c8d7f01c23edc7c991210b462fec4c740d99ade35dc06c8ce6808f35dc13b827b1abe011c60b40a992ce037407a40479e32397c03a855d220602a45dc8d77219201dc4ae8089132a011c06dc5fb1d0a0842023cf19073a0cd40c9871d008e263c40f85b2815f3c646b38d77014e09ec05740a79aee323c6b383891e3205cc0428d5501b62592042c0d5211642dc6738c17033e02142f980a71ac61d7c3f283bd062e0c843c98d5e81b735dc0cc80afa22e305a022c33d06ba3adc6b187d30f6e04da019c4b31ade3ae43b68e8b00fa01ec6c48f9b041a3b240f28d6304320adc2f18bc90dce1bbc3138d8c802312cc6b783171d721db4745807b1b123e6c27a820d1d9207946b18219026e178c3da88252196363408d8e76800f19dc0038267055a43ec6bb80111aaa323c6b3895d1bc200cc673813f01ca036c18b81271add00ce4ae82670cee35542598efb1a623bcc38f80f307d6259c15b80bd1ac625ec23c841e802335546a3812103062572003c6771aaa00440bf80070066351a008c6771aaa35dc4ae8de1024205e40198ce7027e036c0088d6f06a60502019c0fb151223aa008c179228235dc6b38c8f04ea358c11685f3056e04dc0eb8c1712ce1ed43d885b1015e225454482f104c645fc75191850ed216b40788ce7215a11041818511006636146b78045089600441248d831b1a1b5c734414185d63aac1f941278cee25740908d551bc2323c6b3839d055a)) (q (ReplayFast.packedGroup 6 0x4220a1cb1d006e262a0a0cb2d0b462d6a09fc109131600dc7a38b1c82131a6c621883d02121cb409f859d165904fe34d883d1886166c00b81090d36310c41e813f02121cb45a681411586048c34d8c4302861b6c5bc414388de13c432986fd086e1e8440d851a82831a6c36f8c42827f165c40241378dfa077c383810a82131a6c62181090b3620f2084c69b107a310c2ce81090d361b6c62141098d3620f462185971dd604245c24127a22a13dc27e8d0682232ff40888e5509fa34d2088c4f9022104663908ac2822313dc697410b86260f6427885eb0ace13c48d5410996f617fc28c410588de10dc4538764820332840d88da9035e330a07acd3b036633aa079c55113ba03f4111813a81d70ba448b8d2c81c332544ae40db87d2217a069ca6314f501ce0fb855680cf1a3c06940218aea020a00ec697021500562bf87ee801f005c3b0800f00ce008400a80dd1d9a42fc74a84df09ba135c2df80a31e3202cc3e785690d8604b400e912100e61b8c199841f06c20e743b591910236036c2c880e1038a026a06dcb85148a029406d40e18e42164452183bb22450076033800f01ba00843b08e950b7e3b3426b84df01661f3c361812d0146133400b9047003a038407387211a7e2d32073cd49169d038678c8161000e16445228b2f169e2b1405286830eaa117206ec5a9099a16ba007c71d0dbe007c007801d0db6019c010839f0742192c0738119200e165c2d1887b1f76102403b847320fd003e1ef800f01f61c7444e400f801e1c74896400f80421b7c19a8385067241341ef8b9d01ba1b6c3a4801f1e46005488191330e3a0e7c803800f0a160b4415d86c312cd037636f8021211635a2060c4ad0901026e1078c3c80cf1b7406080210dca026c033833320fe4464128859e80cf1b9404d864301c20e8c06090ef073e0fec47386e11d260b7c2568eb301ba019c2d5409b81c21dac1d1839f0042239c1fd864d21de0214075809b20fd038632486450182038403380dd1e9a037432486450666092c35740e781de037417f40e180421d8474a40c181c21d8403a8021018205540ac8c5f0d861f3a060c0e104da1b84138826704e6192c010833506660444060802f200e003c294840881c31b9407083fb073d03861d1807b0042448483f809b0d1e43bc16f86ab0ed6437c25685690b563be46ac409ba242325a010c02106f60cd408883330136232c010837b066a04443508c78813701ec46586a70d4218541058791114a086a010c01509b60082043c28512d5008636b806701360084265808681371344043c6d30b59005600a83350dee119400a833502ba0ce412480670a3e156200ac157013603840438067002a266436e80e6810f055c04d8087200e03c612883ae810f055c04d80e108ca03c436e808681e303c41cf81570136038423283fb0dca021a078c0eb02ae026c07084650d1e09b4890904d05be3f746a88e91099a039c2ad40eb848608fc19940e78a8a1dfa04dc0dd0135038636c86f70666148437986d301c2401c47383fb0a02101416f40e1a25a0e7c7d586f70de60ccc060900681bb093425540c181de17f2039c36f06e20082021c98f008625aa032c6d70da607b200dc535209e3f3200bc0c113ea015400082e317cd000600086d713d5000602a86d513e619f400089ed01ba005c4f384370649005e06089f5098a279407a800113da03044fa805500361b544f9895d09e2150c780888f091e20cc42888310e021c944f7801701ca1b644f885f7138a1b1c2f48345201901564fd80c113ea01542cd89eb0da627dc17189f9000227b42ce89e712ba15fc3ab806480ab27ec0758126803703ac4fc801b13de01546a9401b8a62006c2a2854913d6321407889e513f200044f684f11e8220c440c851700e616744f340c18d3603ac0608d1481bb03ac4fc800101ba27b2060c0c10da627da06ec57f12b903060758ee48003000436980010b2e2d84000859713de0b8c0844073886e019636d89f28003000402dc0eb1a29000607a8dd700360b8c4fc805b13ce27ec03285070dae1b6436a879d13d63f1c4e289f3086e1c944f7806f0002361471b83430682238a032c5490829016e2ca8d5d13dd015639286d313f5006e00d86d3002603ac253401b802603ac6df401381d6004c02a8c84802703cc4f289e9002627c420d89ef01d627e4364828300361b5c4f584ed00b617dc7c780650b0214c44238001102641dc4ae810101b9016e4f480f313ca27bc00989f10036016c4f380e50a62165479c89ec80b71b544f7801b0dae27ac25180f313ca27a400989f1083603ac14189f3086e016c2dd80e480b7149c02d8e5080ab03cc4f289e9002627c420d89ef01d603844fc401b81e627944f4801313e2106c4f780eb13f2038468a401393de004c4f6801b01d6165c642401b8dae004c4f6859713d603ac073401381e6279407589f913d2004c00d8055144a0e9c0398d6d04ce1c741cf407381d627e400d80131fce102c070405581e627944f4810510ed006e4dd80eb13f2006c1dd895c8037157407980eb1215004e07989e508da03ac4fc865f0dfa27a414189fb002626fc342801b13a6109c12d80551376213c7ce862f1e05015607989e901d60a0c4fc801b13a6004c4df89e50cbe109c03989c31a2a03ac02a8c84803727ec07989e501d6) (ReplayFast.packedGroup 6 0x27744ca412193ba0482186c3f70fd60fea0b4c6811fa5006600c816881d70064075417f803205fa053c019014d00ce00c80328613006424940a38032028a129c01904a5039e00c80e681530064054404580320112183c0190ac10c0e00c87c28603006462742ff8032312a179c01914d10bc600c8d2285d700644e842e980322022171c01912090b7e00c87ce85b300644de42d7803216ca16ac0190bf50b4600c8d94859b006441e42c980320ec2163c01917610b1600c89ae8587006468542c180322aba15bc0191c350ab600c8938855700644c942a380322332149c01919f10a1600c90ec85070064621428180320dda13ec01905a109ee00c87ae84ef00641e7426580322912128c019163d093e00c8ac484870064559423f80322b6a11dc01915ad08de00c8a788467006457e423180322eaa116c019174908ae00c8bb484470064515421b80322bfa10cc0191319084600c8bbe841f00645e5420b80322dea103c01914b9080600c8ad283ff00645e841f380322b820f5c0191509079e00c8af683cb006459741e18032289a0efc0191785075e00c8b4e83ab00645e241d380322eca0e8c0191501072e00c8b88838b00645d341c180322e020d8c019179d06be00c83d28353006454e41a780322b320cfc859074902d640f90f7016902c600c816915e5023600c80b10532023470d40f7803213d42c680f70b2a104a0cbc2d30545064e00c8b84831f00646a9418b938e2c3a008c011139d060e69c818f182105ee5088994817702ec6038c5082b732c40908ca313ba364a0a8cc93031e2fb2065c15b032e062a057c019015e032a04fc5bf003205ec296859b0b26060c36b809f0afe054400c809f0afe375c4ca81211fd605e40079123077237aa0c4c003024105ee37280190b362e240c186d70b322cbc3418593013e3214625871b11123bfc29a817a8307166c00c86d7188505ee26b80a282bb006404f415b98e6061463841558032060a0a8d0ef000504f67b1819703363022086c13d0a7a1d9c08641419e360b7a076c0191355006e6c78c2b031e371200cc019003501b636980288037006c36b801b00da072c7a3814101d9034e06d80d2828f306c4c141439c4e2b0209fce8716a101665038cb300b1006e00d806d027d05062d1801b003201b45498a9f05c60e4209fc02912d1040e09f8103136e005c0a18147062604fc08f872f0ae215b40a04147827e078a0a1c13f0e5e2dca09fc6d3023d03561eb831304b61d1c3e582c11dd20d2c1a880d504720bca08fc10311e60e2415983fd0e4a1c1408f80170b62383c0ee8ecf1bb5047e82383a70dae2b1c00b8b5103ce1b545be403f8e621c9401f8b8282231f840918163039e10ba01fc6d3007d040e36f85b10e0a1b6474a40f587660f7412d857f1f0d01c618683e1071d00de2e1867d0819006e17180f500e201b407a801b1e8e040c01b8b1482073d1c01b872b164103d6171806d0f1a006e0bd801b0b463d1c076c06d09c1006e171871900da015405c898916ca2d648258a41076a006c2b140b98da60422050c0f51a96329c0df8dd4812f1c6402a406d812e01b4171815c812f0b8c04b409d93ae07044e4409780e20424036c6d300d901c67a3809680db3dd47a3809d0e2a0b8c036801900e22fc42ae87db02122dfc58d8be516dd02762dd85090b761c4433a871505c63d1c036801900e23dd40a385bf00f63f040aa914721c212e482d86750aba050c00b809d1fd606243dc8c03096a0fa4817409d802e39bc2ae8281024225d46b8857d180901b67ba806d0b760b8c28481ab028d01ce87190531f2101b67a3807300da25e2039c06d12fa3dd4036898500e23dd400c809d00da0284825896900e62592050c0710032000436685c109de1c0442d855710623c0436a86d91022223c35e8df71016123c18c8a96813b040c5ba406d85c600647ba8f470dce01c40368037002e05945458b0f11ee23ec58b8b1b0d9e0ed4083857903ee12ec4198831106e1e943be80a1027e069a036c0191e8e01c42ae8f75006e01b45198b1b2096411433c83a7052501c60388f47130200dc589407185c601c2033ce011ee2019c85f407180e2064a04ac07f00ee1392038cf4710c2025400c815100e203b404e811f0b2a3f0204ec151013a041c01b8b1b00321c541e480170222022405c9103016e023c63780750b26433a088c017006e04ec08483e70db22ad2076cf4701d901c67ba8f4702a2006488e90c3212610cc03880ed8b2a067c4c44071813a03b40f0815b02221b5403841118c56044204acf47003225a401b8094833f104c4bc4151803216ec1718f47126e16540a885088327263c01b8f5a8313416c6348eb901f605dc31180910079044668d811102124242093c127222a37b427c8d0283072d7c0bfc72316b905a657c872315ed059e08489da82bb04244c4415990963cec3b2414b87c205bc1ca413f83ee20ac3de853f06520c9c302860306163afa084c109027e1ccc70c81090296056401b859d078905660a581090d3600dc6b8414b82120064084814b1e8e25e20a5c10902963d1c407414b827e04243998e1902963d1c0d4414b82123dd409f872700aa04243998e19029605640b2846f1e8e2a2c5198b17076a3a9441f8849105a1f0436f859b0eca0e1c55c41598b2e3d1c589414b90c2)))) (q (q (ReplayFast.packedGroup 6 0x9c2cb8982804b26040128983004f086436981e2804b009410c895d12e61c0c00883f10da625ac013898a804b08644ae897312ce096c1ee8049130200944c1859d12f608f438581b0804b00944b9404992ce08644b985970206260a013c6bf021500960818218803f0fbc008c01f0da61b7c0248167004e015417c859d0dbe1a54369801f0092367470080250b2e1b6c2cd85bf09ae02dc00880670aa204b43098407020209dc6e58eb480cf16742cd86db004e1a5436f86d30b2e007c02481d30023273400889cb013a0bac162818b0cbe084a012c0270d2a1b6c012826f1401015602480270dbe165c36d859b0b3a005c26b826901c643bc06485bf004604cc02a40498b76009c36f86db0b3a141c0248079012e09a407180c918c2019a03cc0270dbe1a5436d859d00f201fc0498c20812f1b7c369810915822dfc2cd879d0b76007c36d814305e20c6404b812310a635f43768d6a809316ec36f85070b361e74369801f0db6012422f8edf012f04245608b7f02860bc418c8123021d01262dd80270dbe1424283859b0f3a007c2cb86950da6137417d82f91b3a07bc0248153022a0ea45f8822102f22b7c070405584fa1412013c6df0b3a166c36d80b9004e1c640b48054804f16747b88027003e165c26b86d30b36025c09881330f3a01ec85e827d0576293204bc5bf01ea16742cd86db0da6165c00f80970fe605840be822902b2041416e824081eb16742cd8597003e025c2df86131ee2074a048c57f1591009e36d859b0b3a024401680970dbe03d43698597230e16f40a68e8f1daa0a040ac81e50482009c113870714be042c536415994d62ae46638b2281eb166c36f86db012e167405c8168812302442cb86df0da600b436d859b0b3a025c07a815914a6294452c8a55040e296c3ab857b09ae293a0acc02d012e2c042ce859b0db6024436986df0b2e03d476a81d30aa204b426a896681eb3a3c76a82e702b205bc12d83dd01ea06b405e82bf19a21ea43868744835b0f740d68ba9062a0af43868e16835b0f7409b8123175e2eb410a825481eb0b9c0d68ad101ea25b20d6c3dd04b602f415f8cd119561eac3d4870d103239c446a8491071a2b5456c81ad0d76405a0b7caf102de2aac5568aa915621d5c2bd84d7154d05be1f182151b8e32e40d980bd04aa2bea0acc15915e2090c11987ad0435056612d83dd02b208ec10086b5047d05660ac821103be21d4118415987ba07ac0918255042a0b1c107816f02b1024605c809103771b7c5604091817200b436d859b0b3a0cf418285970122154409684d503750246173833d0122074476a81d382f21fca0e8c6fd067a0c144ef89c11436288c504825b057a11bc3858f06837725744ce89b3134e1eb44b3405d81de01720d8c4f11d35063e70e81b7197d05a60c78b4a812306c40ea402d8e3a007e01685bf02d200b436f801f01220e9413382730b3a07d436986dd0e3201542ce87f31f3e184c1ac81010376135c05b86ed080e262a0b4c02d01221b4c084859d02d21b7c36d8719031e01520d8cac103c207440e987ad03610796105824f064a079200fc6dd0dbe1544016859d012207d417286d3021205a436d87191c220dfc02a8ea7225a063c72f801f001e26542cb8f11136a094a0f5c1f303fe088c0f587ad04550b960b080910da60424016859d02d21b7c36d86dd0e3207d42a88055031e165c31d824104520b74082424189ae090216ec6b3198e085459441058b3a29cc5338a6d0cfe0412120c24f157e2adc5618abb1c6a2ad2113c3e3024635f46448d6b017a1bb4596418f958229d45bb87ad16550246016859d0db61a5413690550b2e063c0488f9305ba01dc31d8c64831f00b42cb863b04da1a5436d8eed05ca0904632410f9b021ba46be402d8dbe063c3698abd059a2e6c34586db0dba0c7c749831d04523a741138e8f005a140408785b90a0d0c76369831c863f063c19386db0da62d8c10a831e864f063c4f786d30e3a2d9c0b486df0dba2af4091825507c60c7e537831d863e413212acd6106b2184c70a86ed1c19063e38e86d3059a0c740b486df0db60c9c5618b79031e09542d18b2d0f5a0ca453b42558da6290c0c986610db62de42e181690dba169c5ad833b14ee131412a8b1d10c63cf4419433b8da60ca6826803b13150c9e0b486df0db61b74397824f04160c9c826839f0742154411b9059042a1acc00b432780760862192c7ad046d0c76369831d0e3a3f5c063832183c6086218ec71d0da60c7c7eb41698dba0c745a2871d02d10c565d48215159d05a60b486dd146e167436986dd04ce0e9418c868b1b5a165c62384d71efd07d618a8fa5074905a636e86d303ea0c6434586df0db62ae45a48a6b04aa0c8400b83e302d10c8636d86dd169207d4535825503ae198437e831d168a1b7c55c801f002e2c445ef859d164505a65a68ab912822a3c185894f02d23ccc2fb82e721662d1a18fc0c7130507d682a8161209a0e9c13a831d0da61b745a281d7169a1afc2cb8b431f522c440fa8318863b1b4c36e845b0dba075a0b5c68f0cd6098c30d816a832f1a3c33582f7032e367218dc6d701b904860018121080d094658a82510e4a2c8216dc24f19ee2a1a026c503009a0b6a18cc10916950bf687282a705fa46342338546862b09b47ec43118b2a429c7c9856a861f) (q (ReplayFast.packedGroup 6 0x59e2cf800082cb239c00041598c2e00020abcf0d0001054e7548000829f09ac0004143a1ee000209ec83b000104c685a8000823f1dac000405f8d36017a08ccf6b0001045630a800082271ab400041118d560002087c6a70001042e3508000820b1a3c00041038d1a000207ac68b000103be344800081db19ac00040e18cd2000206dc69b0d31035e34d84ea81ab1a6c27440cf8d36188a064c2f7000102f626b80008173131400040b1899a000204ac4df0001023626e80008107165432e8a4b189a165c1fd80db010602340678fa508fd023618180bd17e23322041c593128231345258597208e41ac44787810cba0fec06d80bd0602067c0b081c702460462035c03300d60a14016904680d72504084800106021b2c3ad84d715190186180870d128213c4626806101060a140359047102e167477f8f3f0cb9020e18083b91d6901860848001060201842ae8cf1056a1cbc54d85a7010612b4211408386020edc521836505b5016e016805a80d72a6c0e68a8680b7016c030c301060e0eb45e6405b80220f541808c4d03f2053a02bcb4d208e1c840eb404b9e1608da021c1bf1a9900ee71d8d7700ae06d48688dde800f31046694001800e000436982cc8003001c36980070b360c64000802d15e5000600080170382001c09b81ba8067010c1664025827a3b02010c5f50119007e008803a802703bc69e40079706009438c82d9000207042bf801715820f9c0b2872116fe1b5c06b8ef08003001c00082cc800f001c0e080011009001e0008597050500060258b59002602e4003819f1e321b542b5847d0c8e190c000859700d60cf41fd8e7f0a92141c2848595035e3d5c0fe837d1f223f047338060800f2d6405c85950a9214240008eb91f8202e42a4850900023ae401081aa8003004c01680ed002600045ac802d00d60cf4041879d000e0f04520801f004245ac041806b03820b6418480a50b22305c0918bc6803f004c0038b590a921424198832d0226141c36a85950df6118c3128485048a15ac0f8817306ea0252003cb5900261b540418595088e01ac19e80010f3a00b400f8123000e0704019870d1aea10dc5bb401f81062f1c0e0401395e6020c5a589f50382004c5ac806b067a020c2cb814301922d92009c0ed00d60cf44b88b590106004c0e083f705c6016c05885950a92141c3ce80331f8e2f1c18981c10dfa048c6be8d7b1afe2f5421a8513086e1c34383886710ca1f7444587c51e624004794881d1e2a0d3412e825f02da256400f40c9806a0444426408396b216840e08b830e4a164c5b2406b96b22b04041859716ca070439786d916fd012e0098b3a807f39e42358738803f08bc31f4013838200fc0e08013003e2e0c03580c901aa2b041f3804b0f92157c2bb8439074e2bcc7ee816101af139c33e80e08097007c0258b8280d701ac5a5801f170607044b086d91312004c00f8b8309da07044b086c901ae03d2080d087074903d65608a990616407c070c6d516ed035e0e0858f00262b04091801f170601ac06b8b650d92038478b8a410782372c00340e1958221dc730901d0b2a2caa06bc0d7003e2e0c035801303821b241f080350b1e0ecc0b1883911121c6c31b862d1e5e268206bc01f0161035600f8083970600960e086d912c1007e5b2906116ca00441ea801309de03240128055003e16745958989158229d423780bd02ca1e0a012c01301922d9400883d5038200943a58f0111022bcc2bb86c90766020a064c06b1695020e81e88a280d72d9404f8988802713d4009404b92c20702010c0211cea3e0c12584290096143c2a5806880970324025806b08ea169a035c0830097032430380211cea3e0c12585750a9e1e62010c04b004239d47c1824b098e035c7cd402180963e0c73a824b00d618a434884710042337c010804b1f0639d4125806b0c521a4406484c31e120382035c4671f05012e7c1804b08d23e6a025c4290096141c0ab806a8097012c06a40e1805200d206acf831cea092c31486db08f5012e32b81910192169a010c40f1cea080c7c1824b02260454025806b004103260648f970dba11ea064c4290c71030e07d8a168183370465a81b31ab502762338fc1018212dc76b82ee812f025c04e86d30395027604e86d3002e1b64069409d813a02e636980ec813b025c3698b6b1b3a1b6402c826d131e162404e881f21b216aa04ecb6b002e3b3c0ee898f191a030c61e4097802e0f9c04b85850e3233c204bc7250e52064c00b872507ce1b6412740938e421efa043cf4f03cd01fe8778a1e80f315f405140679b3a0a0a02ac3ed002101265cb8c871935010e71680378642260a01ac02512fd009e01a85a4804b009428889730432263c013896704b6010c4b2866105be0b5c08f89830db21b5401b8595010d010e13a8025131e009c4b3868512e608642e88889112239c4436872105be1c8c36a86d9130e25ac10a80d4804f009416c8025004e08644b9804912ca010c12b866105be00de0128981131e086426b89790daa3d044c38037106501260128027130219ac17b804913060b7c73284cd1ef2135c2fb897b130e06f47f284a4809300944c787250431010e4c7811d0431009e012898f0432047401282d9004a263c01384d712f21b6436a8043130e19f42ca897b037a11ac3a9851d1119009e16f8025804a) (ReplayFast.packedGroup 6 0x27414e867101de036409d40ef83563ae204ec03b073a0e641578897048e00ec01480cf013e0f5477c80d902763abc3b68eb9013a1bea06cc03b005a05840e486d90e460112067c0ad0162020a061d0eb0d86036406780c281b31f8c75c818c81a706bc36140d1964216440e540cb8496246a05fc03b07ee2a2410e40b58b2600d2000c0ed04c605ac06481b105a600041fb8521005102be8238ac30e42093a006c2c90019024677a8091034d02b638e8010809b165c0264077829e440a026c02d009a168401a4071838e0aaa026c6d303ad00fe01681928063283413c4009932a1b9c00885b1013e26d436c8009007e00c417f81ca8063004439185910b1e2c845a084d9069e141c0d5804c80131fcc4da8f11014205144ca825900e200c40cd84b11f8e32ac0048c811bce116413f80d1106901c605081451816265412c8031136a066c22c8cab0012379c05f80d1104d00fe00880d2805301dc0148071015900a6038803f06fe005403b801704ce00a404f80af01aa032c6ec80d901420e6468281a5034630c463b808b1df63ae42cb856900ea0fec08480b481b30ffc2928eb901f601d406c40d5802e25d41ff8a488197032c00b8eb901f601d406a80d9862241b206ac0a1073233040ce88e88197005c6008c5907fe028463b8399032a3302057d05b0aa23162030c061227900fe01682df007e03540168082809701b4053403f805a0b7c01f85bf009501f60ca8c7c807f00fc1f580d5002e00b405380af009604240388f71012a02f403e815b0196416c2b58d9b0072054203ec0ed04ce0e647588b0b0379019e5af857f0afa0712025c02d19e100fe02582b300ee099c1d2802d002e01c40848cf101aa029c0fa80af00ce01f400b8a9f0566029c34380af0396029c08480ed19e2020c75880ef027e00fc05e80a280fb027c678406782c20fa466881c303362fd405e8b0a809700b403e80670095035601680c199e20424058407d805a29ec016806680ef00b416f407187820424007406d894602ba030c907033a068c67d405f84ce0a3c54483390075014600b8f1b15121fca023c0470351010e7738dcd01a900ee844813702f201845f8805101b20b44021806d020600ec54480771c0a0302021c061026e2fc402882d102f2005c02f80110b4601c47ca803b1bb632a482d804280bf017c09b817900c22fc402882d10ad203648a0801702063e5401d905b1d5e3ae43b685c5210e3b9c03e80cf00b20d8416585070c623aac21641038b2a0a4a02fc13702f201845f8805105a2036400b805f1d7200ec0c085a3119d036609b80d9020604147d2806d00a22fc4030801705a2109c01d905b1dcd036609c806101b204dc0bc806d00a22fc400b82d100e201dc6ed86c3119e022c0748bb68273036409b81790ad201b40288bf100c2005c16880711bb6233c0a180c10fc5036609b81790ad201b40288bf100c21654168803b0b8a047c03b403b802e1b0c0c0856f07fe00ec4c880d58c32353203bc06105a201445f88137002e416c07d85c50f1e0b842138ee680db0144030801100d9014638e80d5026e01440bc856901160fe40828143176e02dc03b80750321035606a83f701af1b6408440d5826e01441ff806105a215bc5f8801702f2448c54485971bfa01c44ad8ddd0a12036467f409987f20fdc1ad800080a301845f886c317e204dc67681791d7203ec2e2807d00f605d404c80c103d6047c0fc80510f1616540b440c1826e03ec0ba809900c20b445f8905b002e1e3c75c807b0b8a1db47578ced0412030406a811b03c2320c4658a9b16e207dc52140d5826e3ae403a807d210e17143b681bb01aa035c09c8506837704dc0bc80fb02ea3ae42ca81bb183e079a0fcc29705121c7c6cb41eb9c0a07ac15341ef8336304c0d98bf283d718c410641e7835604220e7c0cb02b5054e00b8db102b5052e008871f0c3504de5f88136828f066c0c28a12826f42241818061002e0634097905b07fe0122049c1090179020e2d5809f0b5d01c60308017039e09ec03080290da62bb4030814715262dac00b816300e23cd44418e7901261c8c36b8251017216b2030c083006f018401a859b006d020e03082de80d70b042cd819280c31b5c01a405b825e101c39e82a50561005600b805b208e00546c88cf10b2a197434183010e422b0c0848083020a0a1480e88890e820b7c2c18e791e96028c136815280b700cc00a85971b210056030805b19e21664030904706021c845618c4d07ce19743a988891dfe005416f406180b6166c019405b92820184035805b208e021c142814b002d016e030806b12820c0402d82b50e5e26dc57a8137002d016e084805b017a3012000cbe10001017634d805c8187030c000409d8d3602720f2c31b0001078e17e800083c3431c00041df8f2e00020b5c16b0001075e716800083ab0c340004197832e000205ac0b5000101ce34d807281d71a6c075406f80de00020e9c69b061107466488000801f003c00040e581ca000206ec0dd000106ae34d81aa824b049400041cd8d3638e20e3d193000107066d68000837b1c2400041bb8d363f020dac69b05e506c66ce80008027004c00041ad8d360b8a0c9c69b05b1046e08d800083230984000418b90f200020bec3550001014634d805082df1844000416d9e8600020b4c69b1275))) (q (q (ReplayFast.packedGroup 6 0x28a44b184b70105006e0108031005a00cc27a8005002e06248978109013e16c40c68b6900720cb4198850703060544013801b01aa01cc62480bb046a287c3a840338972038c1888082806316ec010c021021100be09780170b521e8c3618fd107fe2e8489140218da60a4a001c6d9003a1b642df80050006005c0178407025e022413b802100aa415c060804a805f001404f8003002e04b40178277059206340448048805f001482b905f005e01540028017013e04b40c4800312c60424018402f800a415c02a8017013e04b40c4803902a204240258595005d000e0198005000500ce36c86df19e1000e36f80030066099c1d140338db2005c0198163010d00ce01e803f07f21b642138017021200cc2ca8db3006e00d201fc6d9010604240588032807b035c131800301920564082803d03be0d740a0403d820a0324131803d03f605b201ec0c5217d000e36c801d000a1b6406385bf000500de02590731939000e06b86d9018e02b404f8029002e00d409081890006054c14c8291025a026426a4035802e00a4056808702c600c42ca819707f2109c26a8d9913ba01440a34031810600be0ae80b900f1009607b857903a639fc0aa4021839e005a00ec10903ad0056164801182860fd2004c5510749001e10c8011023a00240588006802700041f581b0800f004400e80070e3216ba003c01d006a00541d380131306001c78c40158022047400a85950042002403780bd003a00d40178967020a09b436a8987004a261408a811902620c8c0724025803a00d41368009020a25ec4bc846b12fe1b1c472802510fe0f54254402f802225ec4bc846b0d06198400b86fd07d20e043588024802b00544b28595003a00d40048029017a01bc003912f033e25a41ea86cb004b00444bd89790d06197c52b402193161c84008401d80221c6436b82de802b260c009c7250023263c01b802d131d0026035803f0069001e00882e7000a43bc2dd80070012005405681e500de03942b48171021e042c0098157114a09c44b3816f057500460048005000e005c00890ef0b7616fc00a80ad03ca03940b88113021e042c6e888a5031d0056002803f000d00460028007001200fc0374009800a02b416f4007816a05e2002d0ef0b7616fc04f8017000e00247f583990b2e15a401d9141062e10fc00a80110a1200840128005005e022c0748e9f003900be03181090222365a012c5b1021202f40468b0b0856009414381a117de11340d985151a12049c0864005873200ec2848005003900861af8550803b0e6401d828b066d001618b85b10656007401281a11802113408482390dda02f4002886b0b1a08b200ec29f222d004600a800700120e6401d801115120cc47f585690212047c0384015800e014c004c0070b7616fc004804701f6311c0088013002a232c37d8eb91772141c1bc845f00d207640b48b0b1bf500562dd80090b7e001c02380fb188e00440098467004200b400a86d901e20fec01781770106007426781d9010206ac2ea8332805f03c407d8c47013e165476686f506661b542228fc50406175c10b40158b7e001c00480470b7603ec623801100263a2c75c801501de141c03a85951f3615ca010c0070012013c0bc401382360392008c39d0b8900262df80090d86024c58540098212277400b90ef0b7e02b404a80bd0162019c05180a70022448c04d8199001232c2008c591002207bc6198ca9014a01b40ac8264802306940ce8bed001301b40ac82d5001e0b22003c01721de16ec2df8007002227741878009008604240d2819d012a019c2e78c11037e2fb2008c01103021b0c585808b0bce126c02e80bc801316fc877809f000e004400b816113ba0c3c021819d00de1c3436c8044800f005c87785bb0b7e001c4ee830f1e22028401886ed0026002408480bd0151002600b806f00121bea009cb0b040a445c544808b118a192489685070201001e008809f21de16ec2df8013161600841029117053e022c462849501d202f426184d30c9216bc084805f02e2001c37d84bf081200bc06581f100d217bc0af80db043e1542003c0171ea61bd401e869f000d017e01d832f0585004e0088017013e43bc2dd85bf004a26d414389a301fa41247a98551188e01ec09a8c01067a1bb4030807d00be004c3078b8680fb01fc03182b91ea1018604f90ef002e16fc4da80d70aa1017e0238017013e43bc2dd805f0bea26d436c855080bf00440c086c3024a022c46285e700bb06b40938cc5033a06dc03e40478b76011c02986c302520494167805c808f011c029cfeb0732013e2cb80cc808f005c87785bb0d862c2c05e80471a521bec34f812b00c1011e361911700be2c2c24e82a90b76022c2f3814b017a23141ea90ef049601a437a815f066a06b405f80f300a6011c0938cc52242041c0ce804f0369019e54480291cbd005601d802d0106130c03382d5013a00ec067802d01060e641ea90f5002e440c09d847720b63abc07d8eb9188e41b403d8d05224603ac89081e9010a005436a8224813b019c067803b073207340614067807600b41cc83d521ea005c0818b0b026e10ec06c809d2112019c09d905b224504de01d802907320f541538ce100f609241258eb9027642bc37d4103807600b4261808281b300ec016808305aa0ba4261809d807600a4067809f07aa) (ReplayFast.packedGroup 5 0x27c01280ad0032000c0a6801307f603fa012c02b0046005400680190006005c04f8133080e00940c440238b7e00560ee801480430064001877507ea135200ac00b02fa005400680ed0022007e36b818a803b002c00680190037041402d4015801a006400580f500b500360068019172a003400c8294801b002c001800d0022005415b400d80220e8c00c800d0022002c00d907501c242dc04781d10006008c7f48089002e0e8c16481d500b2221a00dc019025d00560b28a28802300443248a2921120052008d0890032004414884068023002c3258649038200ec8448011003221bc146828f01be0dec0f14011803a16fc00886491452005600c84068023004400d864b0016000c01481430eea02b40be4011803a000c05680111fb6002c056801f0c96006400183f5002a09bc0a440118c96002c00180290021007e001839707ea098c13b401b8032006c00f81dd030d007e00d801f19e1006e00c85bf09a9006600d8e990031006e00c802100350096005806f002e02b400180290049008604f800b015a025471980dc8037006c850800b004d006e36e800b009a000c07c80170312169c05c82ac8033002c00c80b900422e6400d4021801602f200dc00b1b5e05f402686d70b4d0066005801900360a8c02690a10042009e36b817c804300645cc401b8032000c7cf801703ba062200cc0031f3e002c00c806f003500660018f9f0032006e00b85bf031100662df8021013e000c7cf80170016006c00c85bb16d2023404a802701aa02040b3856a804f000c01381230dda2b2c2c881f2804f027c5a686ed0b762da2010c09f015a000c7cf80171ffe062400d80af0246015a00dc183030a066c6074019800602440918b110afa1644108400b804216fc0108005003200ec016800b004e101c02d8a288017006401d802d0042042400d80e918be00c40058a290c3602cc33880230356045a018c005004f191c019401b8042000c0188005031a005c7cf8189003200ec0168109013e06bc13a826700361bec52485dd08ce0fec1598035183a08e401382a105a600e450f818302a20bb407381b90f6616440558c18806b0bd414d8e6d095a11d48744027a2221e6c0e980d10ad615f40bf401b8076099c0018fbf049a09247928fad03fa44444ab850680330424369801b0042000c0138f9f0031009e001800500b20fdc26a40198036005c0108003000a0064012c3ff07ee1fca00cc0210006001400b8189003601641fb8019028e460a00dc02100060014016912f004e101c7cf8021000a005c0c4802d003600940d64027800a009a019c4b70ad6020a00dc021000a44bc016801b004f)) (q (ReplayFast.packedGroup 3 0x14678800b001a00241cc800f000a004c3b680648027002c00680090732003c16a800302ca00341cc83d5000a002c0178077027500260028cf10dae004c004800d000a002c2d685a9017205cc09e80b701a5004e002800919e20034005876d0dae16b42d481ed027a06ba004c00d0016003c1cd83a7225a005c002800302fa1b5c2a8818b01c2440c009817b0012025c12885870081004e877800c8023005c001805904ee2492000c00107f5002600b800303b614b40044005800a0036006800b0046006400d8011002a0034011912f015a0082008c015015a0044001803b002600741fd83a48027002c00a800d0076) (ReplayFast.packedGroup 2 0xe4224000802d00060034005804d02f1000e00281dd0003000c00083f70002003400480fb0f1e171454480031f3e0014005817d001e0042004c001000a002c001817d001201640c089a304ee0a44007c0ed003d002600183f70003002c00180090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25559 : (runProg 6 (evenMask 217) (s25559,get4 s25559 0) p25559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,(R Z4998 u79 79),Z895,Z895⟩,⟨(R u1 Z1663 1),Z6737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7510,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z174 68),Z3878,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1098,Z5308,Z1098,Z1098⟩,⟨Z1919,Z6902,Z1919,Z1919⟩,(R u53 Z2819 53)⟩,⟨⟨Z440,(R (R Z4428 u32 32) u96 96),Z440,Z440⟩,⟨(R Z1230 u96 96),Z5559,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2159,Z7073,Z2159,Z2159⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z654,(R (R (R Z4830 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨(R Z1443 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2359,Z7263,Z2359,Z2359⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R Z5035 u79 79),Z964,Z964⟩,⟨Z1743,Z6769,Z1743,Z1743⟩,⟨Z2713,(R Z7669 u110 110),Z2713,Z2713⟩⟩,⟨⟨Z242,(R Z4002 u78 78),Z242,Z242⟩,⟨Z1120,Z5362,Z1120,Z1120⟩,⟨(R Z1975 u110 110),Z6927,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u104 Z2891 104)⟩,⟨⟨Z493,(R (R Z4450 u32 32) u96 96),Z493,Z493⟩,⟨Z1305,(R (R Z5597 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u111 Z2222 111),Z7128,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u64 Z3265 64)⟩,⟨⟨Z670,(R Z4865 u78 78),Z670,Z670⟩,⟨(R (R Z1496 u89 89) u125 125),Z5699,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u111 Z2439 111),(R Z7316 u110 110),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,Z6794,Z1814,Z1814⟩,⟨(R u117 Z2737 117),(R Z7750 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z307,(R Z4112 u79 79),Z307,Z307⟩,⟨Z1155,(R (R Z5439 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u111 Z2021 111),Z6982,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z560 4),Z4474,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,(R (R Z5616 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2267,Z7179,Z2267,Z2267⟩,Z3331⟩,⟨⟨(R Z728 u47 47),(R Z4933 u79 79),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1531,Z5796,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7401,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1044,Z5228,Z1044,Z1044⟩,⟨(R u68 Z1859 68),Z6846,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z4261 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,Z5506,Z1179,Z1179⟩,⟨(R u104 Z2077 104),Z7043,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z599,(R (R Z4749 u78 78) u79 79),Z599,Z599⟩,⟨(R Z1388 u89 89),(R (R Z5632 u32 32) u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2318 u47 47),Z7218,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3382⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4977 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1569,(R Z6517 u110 110),Z1569,Z1569⟩,⟨(R (R Z2611 u113 113) u122 122),Z7451,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,(R Z5008 u79 79),Z911,Z911⟩,⟨(R (R Z1706 u105 105) u113 113),Z6743,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2691,Z7570,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,(R (R Z5327 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z1946 u40 40),Z6908,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u117 Z2833 117)⟩,⟨⟨Z461,(R (R Z4433 u32 32) u96 96),Z461,Z461⟩,⟨(R Z1234 u96 96),Z5571,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R Z7078 u110 110),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,(R u64 Z3171 64)⟩,⟨⟨Z658,(R (R (R Z4834 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1447,(R (R Z5652 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2364,(R Z7283 u110 110),Z2364,Z2364⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5053 u79 79),Z969,Z969⟩,⟨Z1755,Z6777,Z1755,Z1755⟩,⟨Z2717,(R Z7693 u110 110),Z2717,Z2717⟩⟩,⟨⟨Z250,(R Z4052 u79 79),Z250,Z250⟩,⟨Z1124,Z5420,Z1124,Z1124⟩,⟨(R Z2003 u47 47),Z6936,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2898⟩,⟨⟨Z517,(R (R Z4456 u32 32) u96 96),Z517,Z517⟩,⟨Z1314,(R (R Z5603 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u123 (R u111 Z2232 111) 123),Z7135,(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,(R u64 Z3270 64)⟩,⟨⟨Z676,(R Z4876 u78 78),Z676,Z676⟩,⟨Z1505,Z5720,Z1505,Z1505⟩,⟨(R u111 (R Z2450 u79 79) 111),Z7344,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3783,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),Z5134,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z7772 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4137 u32 32) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1161,Z5446,Z1161,Z1161⟩,⟨(R u104 Z2061 104),Z6992,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z566 4),Z4502,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R (R Z5620 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2280,Z7190,Z2280,Z2280⟩,Z3341⟩,⟨⟨Z758,(R Z4955 u79 79),Z758,Z758⟩,⟨(R (R Z1547 u78 78) u96 96),Z5821,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2573,(R Z7419 u110 110),Z2573,Z2573⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3839,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R (R Z5237 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),(R Z6874 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4290,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1186,(R (R Z5512 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u104 Z2081 104),Z7053,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u64 Z3069 64)⟩,⟨⟨Z608,(R (R (R Z4786 u32 32) u78 78) u96 96),Z608,Z608⟩,⟨Z1418,(R (R Z5636 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u111 Z2336 111),Z7238,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3415⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1573,Z6713,Z1573,Z1573⟩,⟨(R Z2635 u59 59),(R Z7457 u110 110),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,(R Z5016 u79 79),Z916,Z916⟩,⟨Z1717,Z6749,Z1717,Z1717⟩,⟨Z2697,(R Z7584 u110 110),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1110,(R (R Z5344 u32 32) u96 96),Z1110,Z1110⟩,⟨(R Z1950 u40 40),Z6915,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u117 Z2844 117)⟩,⟨⟨Z469,(R (R Z4439 u32 32) u96 96),Z469,Z469⟩,⟨(R u57 Z1245 57),(R (R Z5589 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,Z7098,Z2189,Z2189⟩,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z662,(R Z4839 u78 78),Z662,Z662⟩,⟨Z1471,Z5670,Z1471,Z1471⟩,⟨Z2368,Z7294,Z2368,Z2368⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5102 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1763,Z6782,Z1763,Z1763⟩,⟨(R u53 Z2724 53),Z7703,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1128,Z5428,Z1128,Z1128⟩,⟨(R u111 (R u104 Z2008 104) 111),(R Z6942 u110 110),(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z544 u79 79),(R (R Z4461 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1331,(R (R Z5607 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2242,(R Z7154 u110 110),Z2242,Z2242⟩,(R u64 Z3278 64)⟩,⟨⟨Z708,(R Z4890 u78 78),Z708,Z708⟩,⟨Z1509,Z5745,Z1509,Z1509⟩,⟨Z2454,Z7365,Z2454,Z2454⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3789,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),Z5211,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z6821,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),(R Z7799 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4156,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1165,Z5456,Z1165,Z1165⟩,⟨(R u104 Z2066 104),(R Z7005 u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z581 68),Z4587,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1367 u59 59),(R (R Z5624 u32 32) u96 96),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2289,Z7195,Z2289,Z2289⟩,Z3355⟩,⟨⟨(R Z779 u32 32),(R Z4964 u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1551 u78 78),Z5866,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2583,(R Z7430 u110 110),Z2583,Z2583⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z6885,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2786 117)⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨(R Z1207 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z7058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3076 u59 59)⟩,⟨⟨Z644,(R Z4812 u78 78),Z644,Z644⟩,⟨Z1423,(R (R Z5640 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2351,Z7246,Z2351,Z2351⟩,Z3425⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1597,Z6719,Z1597,Z1597⟩,⟨(R u123 Z2647 123),(R Z7470 u110 110),(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5029 u79 79),Z940,Z940⟩,⟨Z1726,Z6764,Z1726,Z1726⟩,⟨Z2706,Z7638,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z219 65),(R Z3986 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1116,(R (R Z5348 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u104 Z1962 104),Z6921,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2857⟩,⟨⟨(R Z488 u78 78),(R (R Z4444 u32 32) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1296,(R (R Z5593 u32 32) u96 96),Z1296,Z1296⟩,⟨(R (R Z2212 u47 47) u59 59),Z7119,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,Z3211⟩,⟨⟨Z666,(R Z4847 u78 78),Z666,Z666⟩,⟨Z1476,Z5691,Z1476,Z1476⟩,⟨(R u111 Z2432 111),Z7298,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5119 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1787,Z6786,Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z7723 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4080 u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,(R (R Z5434 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6962,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z4466 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5611 u32 32) u96 96),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2254,Z7173,Z2254,Z2254⟩,Z3319⟩,⟨⟨Z716,(R Z4903 u78 78),Z716,Z716⟩,⟨Z1519,Z5768,Z1519,Z1519⟩,⟨(R (R Z2476 u40 40) u47 47),(R Z7388 u110 110),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1033 53),Z5217,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6835 u110 110),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2758 53),(R Z7823 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4172,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1175,Z5483,Z1175,Z1175⟩,⟨(R u104 Z2071 104),(R Z7032 u110 110),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u68 Z589 68),Z4717,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u123 Z1377 123),(R (R Z5628 u32 32) u96 96),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2293,Z7202,Z2293,Z2293⟩,Z3373⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4970 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1565,Z6273,Z1565,Z1565⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z7440 u110 110),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3874,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R (R Z5245 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1911 117),Z6891,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z415 65),(R (R Z4422 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1215,(R (R Z5520 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2149,Z7069,Z2149,Z2149⟩,Z3098⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1435,(R (R Z5644 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2355,Z7257,Z2355,Z2355⟩,Z3455⟩,⟨⟨Z885,(R (R (R Z4989 u32 32) u79 79) u96 96),Z885,Z885⟩,⟨(R (R Z1603 u79 79) u96 96),Z6732,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2667,Z7492,Z2667,Z2667⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z4999 u79 79),Z899,Z899⟩,⟨(R u65 Z1689 65),Z6738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R Z7527 u110 110),Z2678,Z2678⟩⟩,⟨⟨Z175,Z3879,Z175,Z175⟩,⟨Z1100,Z5309,Z1100,Z1100⟩,⟨Z1924,Z6905,Z1924,Z1924⟩,(R u53 Z2820 53)⟩,⟨⟨Z446,(R (R Z4429 u32 32) u96 96),Z446,Z446⟩,⟨Z1231,Z5564,Z1231,Z1231⟩,⟨Z2161,Z7074,Z2161,Z2161⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z655,(R (R (R Z4831 u32 32) u78 78) u96 96),Z655,Z655⟩,⟨Z1444,(R (R Z5649 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2361,(R Z7268 u110 110),Z2361,Z2361⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R Z5047 u79 79),Z966,Z966⟩,⟨Z1744,Z6770,Z1744,Z1744⟩,⟨Z2714,(R Z7678 u110 110),Z2714,Z2714⟩⟩,⟨⟨Z243,(R Z4010 u78 78),Z243,Z243⟩,⟨Z1121,Z5381,Z1121,Z1121⟩,⟨Z1977,(R Z6928 u110 110),Z1977,Z1977⟩,Z2892⟩,⟨⟨Z512,(R (R Z4452 u32 32) u96 96),Z512,Z512⟩,⟨Z1310,(R (R Z5599 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u123 Z2223 123),Z7129,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u64 Z3266 64)⟩,⟨⟨Z671,(R Z4866 u78 78),Z671,Z671⟩,⟨(R (R Z1498 u89 89) u125 125),Z5700,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u111 Z2441 111),Z7323,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z6796,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z7759 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z310,(R Z4118 u79 79),Z310,Z310⟩,⟨Z1157,(R (R Z5440 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u104 Z2058 104),Z6983,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z561 4),Z4476,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,(R (R Z5617 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2268,Z7181,Z2268,Z2268⟩,Z3333⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4939 u32 32) u79 79) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1533,Z5809,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3833,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1053 117),Z5231,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R Z6852 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4262 u32 32) u96 96),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1180,(R (R Z5509 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u104 Z2078 104),Z7044,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z602,(R (R Z4750 u78 78) u79 79),Z602,Z602⟩,⟨Z1394,(R (R Z5633 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2319 u47 47),(R Z7223 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3385⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4978 u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1570,(R Z6519 u110 110),Z1570,Z1570⟩,⟨Z2613,Z7453,Z2613,Z2613⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3686,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z913,(R Z5009 u79 79),Z913,Z913⟩,⟨Z1712,(R Z6744 u110 110),Z1712,Z1712⟩,⟨Z2692,(R Z7574 u110 110),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1104,(R (R Z5340 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1947 u40 40),Z6910,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u117 Z2834 117)⟩,⟨⟨Z462,(R (R Z4434 u32 32) u96 96),Z462,Z462⟩,⟨(R u57 Z1239 57),Z5583,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7080,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u64 Z3173 64)⟩,⟨⟨Z659,(R (R (R Z4835 u32 32) u78 78) u96 96),Z659,Z659⟩,⟨Z1464,Z5661,Z1464,Z1464⟩,⟨Z2365,Z7285,Z2365,Z2365⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5054 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1760,Z6779,Z1760,Z1760⟩,⟨Z2718,Z7695,Z2718,Z2718⟩⟩,⟨⟨Z251,(R Z4056 u79 79),Z251,Z251⟩,⟨Z1125,Z5422,Z1125,Z1125⟩,⟨(R u104 Z2004 104),Z6937,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u104 Z2901 104)⟩,⟨⟨(R Z540 u79 79),(R (R Z4457 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1325,(R (R Z5604 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u111 Z2233 111),(R Z7141 u110 110),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u64 Z3272 64)⟩,⟨⟨Z677,(R Z4881 u78 78),Z677,Z677⟩,⟨Z1506,Z5723,Z1506,Z1506⟩,⟨(R u111 (R Z2451 u79 79) 111),(R Z7349 u110 110),(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z6814 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z7778 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,(R (R Z4138 u32 32) u96 96),Z330,Z330⟩,⟨Z1162,Z5451,Z1162,Z1162⟩,⟨(R u104 Z2062 104),(R Z6997 u110 110),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z574 68),Z4504,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1363 u59 59),(R (R Z5621 u32 32) u96 96),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2281,Z7191,Z2281,Z2281⟩,Z3351⟩,⟨⟨Z759,(R Z4957 u79 79),Z759,Z759⟩,⟨(R Z1548 u96 96),Z5830,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2576,Z7423,Z2576,Z2576⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3840,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),Z6876,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z377 68),Z4302,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1198,(R (R Z5513 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u104 Z2082 104),Z7055,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u64 Z3070 64)⟩,⟨⟨Z609,(R (R (R Z4800 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨(R Z1419 u32 32),(R (R Z5637 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7239,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,Z6715,Z1590,Z1590⟩,⟨(R Z2639 u59 59),Z7459,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5019 u79 79),Z917,Z917⟩,⟨Z1718,Z6754,Z1718,Z1718⟩,⟨Z2701,Z7586,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z213 65),Z3890,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,(R (R Z5345 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1951 104),Z6917,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u117 Z2845 117)⟩,⟨⟨Z476,(R (R Z4440 u32 32) u96 96),Z476,Z476⟩,⟨(R u57 Z1248 57),(R (R Z5590 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,(R Z7103 u110 110),Z2191,Z2191⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z663,(R Z4841 u78 78),Z663,Z663⟩,⟨Z1472,Z5671,Z1472,Z1472⟩,⟨(R u111 Z2428 111),Z7295,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5115 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1764,Z6783,Z1764,Z1764⟩,⟨(R u53 Z2725 53),Z7707,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨(R u104 Z2009 104),Z6944,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z545 u79 79),(R (R Z4462 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5608 u32 32) u96 96),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2243,(R Z7163 u110 110),Z2243,Z2243⟩,(R u64 Z3281 64)⟩,⟨⟨Z710,(R Z4894 u78 78),Z710,Z710⟩,⟨Z1510,Z5748,Z1510,Z1510⟩,⟨(R u64 Z2466 64),(R Z7366 u110 110),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3791,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1023,Z5213,Z1023,Z1023⟩,⟨(R u4 Z1834 4),(R Z6825 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7808 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4160,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,Z5462,Z1169,Z1169⟩,⟨(R u104 Z2067 104),Z7007,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u68 Z583 68),Z4632,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1372,(R (R Z5625 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2290,Z7197,Z2290,Z2290⟩,Z3357⟩,⟨⟨Z780,(R (R (R Z4966 u32 32) u79 79) u96 96),Z780,Z780⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6085 u110 110),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2585,Z7434,Z2585,Z2585⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z6886,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4369 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z7059,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u123 Z3086 123)⟩,⟨⟨Z645,(R (R (R Z4813 u32 32) u78 78) u96 96),Z645,Z645⟩,⟨Z1424,(R (R Z5641 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2352,Z7248,Z2352,Z2352⟩,Z3427⟩,⟨⟨Z864,(R (R (R Z4986 u32 32) u79 79) u96 96),Z864,Z864⟩,⟨(R (R Z1600 u79 79) u96 96),Z6721,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2649,(R Z7479 u110 110),Z2649,Z2649⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5032 u79 79),Z941,Z941⟩,⟨Z1729,Z6766,Z1729,Z1729⟩,⟨Z2707,(R Z7648 u110 110),Z2707,Z2707⟩⟩,⟨⟨Z225,(R (R (R Z3997 u32 32) u78 78) u96 96),Z225,Z225⟩,⟨Z1117,(R (R Z5349 u32 32) u96 96),Z1117,Z1117⟩,⟨(R u104 Z1963 104),Z6922,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2859⟩,⟨⟨Z490,(R (R Z4445 u32 32) u96 96),Z490,Z490⟩,⟨Z1299,(R (R Z5594 u32 32) u96 96),Z1299,Z1299⟩,⟨(R (R Z2215 u47 47) u59 59),Z7120,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z667,(R Z4848 u78 78),Z667,Z667⟩,⟨Z1481,Z5693,Z1481,Z1481⟩,⟨(R u111 Z2433 111),Z7300,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5120 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z6788,Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z7737 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,(R Z4088 u79 79),Z281,Z281⟩,⟨Z1146,(R (R Z5435 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u104 Z2013 104),(R Z6967 u110 110),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z4467 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1340 u122 122),(R (R Z5613 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2256,Z7176,Z2256,Z2256⟩,Z3321⟩,⟨⟨Z717,(R (R (R Z4908 u32 32) u79 79) u96 96),Z717,Z717⟩,⟨Z1520,Z5775,Z1520,Z1520⟩,⟨(R u111 (R u104 Z2485 104) 111),(R Z7393 u110 110),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),Z5219,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6837,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z7828 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4178,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,Z5486,Z1176,Z1176⟩,⟨(R u104 Z2072 104),Z7037,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u68 Z590 68),(R (R Z4736 u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1384,(R (R Z5629 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2294,Z7205,Z2294,Z2294⟩,Z3375⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4971 u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1566,Z6329,Z1566,Z1566⟩,⟨(R (R Z2608 u113 113) u122 122),Z7444,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3875,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z5246 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z6892,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z418 65),(R (R Z4423 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1218,Z5539,Z1218,Z1218⟩,⟨Z2151,Z7070,Z2151,Z2151⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1436,(R (R Z5645 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2356,Z7258,Z2356,Z2356⟩,Z3456⟩,⟨⟨Z887,(R (R (R Z4990 u32 32) u79 79) u96 96),Z887,Z887⟩,⟨(R (R Z1604 u79 79) u96 96),Z6733,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2668,Z7493,Z2668,Z2668⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,(R Z5000 u79 79),Z903,Z903⟩,⟨(R u65 Z1692 65),Z6739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,(R Z7542 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z176 1),Z3880,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1101,Z5310,Z1101,Z1101⟩,⟨Z1942,Z6906,Z1942,Z1942⟩,(R u53 Z2821 53)⟩,⟨⟨Z452,(R (R Z4430 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1232 u96 96),Z5565,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2177,Z7075,Z2177,Z2177⟩,Z3158⟩,⟨⟨Z656,(R (R (R Z4832 u32 32) u78 78) u96 96),Z656,Z656⟩,⟨(R Z1445 u96 96),(R (R Z5650 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2362,(R Z7274 u110 110),Z2362,Z2362⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5048 u79 79),Z967,Z967⟩,⟨Z1749,Z6774,Z1749,Z1749⟩,⟨Z2715,(R Z7683 u110 110),Z2715,Z2715⟩⟩,⟨⟨Z248,(R Z4026 u78 78),Z248,Z248⟩,⟨Z1122,(R (R Z5418 u32 32) u96 96),Z1122,Z1122⟩,⟨(R (R Z1998 u40 40) u47 47),Z6934,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u104 Z2895 104)⟩,⟨⟨Z514,(R (R Z4453 u32 32) u96 96),Z514,Z514⟩,⟨Z1311,(R (R Z5600 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2224,Z7132,Z2224,Z2224⟩,(R u64 Z3267 64)⟩,⟨⟨Z672,(R Z4867 u78 78),Z672,Z672⟩,⟨(R (R Z1499 u89 89) u125 125),Z5705,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u111 Z2444 111),(R Z7328 u110 110),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,(R Z6802 u110 110),Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z7761,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z323,(R Z4120 u79 79),Z323,Z323⟩,⟨Z1158,(R (R Z5441 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u104 Z2059 104),(R Z6988 u110 110),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z563 4),Z4490,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1352,(R (R Z5618 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2269,Z7183,Z2269,Z2269⟩,Z3337⟩,⟨⟨(R Z730 u47 47),(R (R (R Z4953 u32 32) u79 79) u96 96),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1535,Z5812,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7407 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3835,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z6859 u110 110),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u68 Z371 68),Z4266,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,(R (R Z5510 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u104 Z2079 104),Z7048,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z603,(R (R (R Z4755 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1398,(R (R Z5634 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2320,Z7229,Z2320,Z2320⟩,Z3412⟩,⟨⟨Z811,(R (R (R Z4979 u32 32) u79 79) u96 96),Z811,Z811⟩,⟨Z1571,Z6581,Z1571,Z1571⟩,⟨Z2623,Z7454,Z2623,Z2623⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z5012 u79 79),Z914,Z914⟩,⟨Z1713,Z6746,Z1713,Z1713⟩,⟨Z2693,Z7579,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1105,(R (R Z5341 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1948 u40 40),Z6912,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u117 Z2835 117)⟩,⟨⟨Z464,(R (R Z4436 u32 32) u96 96),Z464,Z464⟩,⟨(R u57 Z1242 57),(R (R Z5587 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z7083,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,(R u64 Z3174 64)⟩,⟨⟨Z660,(R (R (R Z4836 u32 32) u78 78) u96 96),Z660,Z660⟩,⟨Z1469,Z5664,Z1469,Z1469⟩,⟨Z2366,(R Z7288 u110 110),Z2366,Z2366⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R Z5075 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,Z6780,Z1761,Z1761⟩,⟨(R u53 Z2721 53),Z7700,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z254,(R Z4064 u79 79),Z254,Z254⟩,⟨Z1126,Z5423,Z1126,Z1126⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6939,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,(R u104 Z2904 104)⟩,⟨⟨(R Z541 u79 79),(R (R Z4458 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1326,(R (R Z5605 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u123 (R u111 Z2234 111) 123),(R Z7148 u110 110),(R u123 (R u111 Z2234 111) 123),(R u123 (R u111 Z2234 111) 123)⟩,(R u64 Z3275 64)⟩,⟨⟨Z706,(R Z4882 u78 78),Z706,Z706⟩,⟨Z1507,Z5727,Z1507,Z1507⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7353,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5209 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6819,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7787 u110 110),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z332 u79 79),Z4142,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1163,Z5452,Z1163,Z1163⟩,⟨(R u104 Z2064 104),Z7001,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z577 68),Z4512,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1364 u59 59),(R (R Z5622 u32 32) u96 96),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2282,Z7192,Z2282,Z2282⟩,Z3352⟩,⟨⟨Z760,(R Z4958 u79 79),Z760,Z760⟩,⟨(R (R Z1549 u78 78) u96 96),Z5853,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2581,Z7424,Z2581,Z2581⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),(R Z6879 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4318 u32 32) u96 96),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1203 u32 32),(R (R Z5514 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z7056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3071 64)⟩,⟨⟨Z611,(R Z4802 u78 78),Z611,Z611⟩,⟨(R Z1420 u32 32),(R (R Z5638 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2349,Z7243,Z2349,Z2349⟩,Z3418⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1592,Z6716,Z1592,Z1592⟩,⟨Z2645,Z7463,Z2645,Z2645⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5020 u79 79),Z935,Z935⟩,⟨Z1723,Z6755,Z1723,Z1723⟩,⟨Z2703,Z7600,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3922 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,(R (R Z5346 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u104 Z1954 104),Z6919,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u117 Z2847 117)⟩,⟨⟨Z482,(R (R Z4441 u32 32) u96 96),Z482,Z482⟩,⟨(R u57 Z1250 57),(R (R Z5591 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2198,Z7108,Z2198,Z2198⟩,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z664,(R Z4842 u78 78),Z664,Z664⟩,⟨Z1473,Z5680,Z1473,Z1473⟩,⟨(R u111 Z2429 111),Z7296,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5117 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1776,Z6784,Z1776,Z1776⟩,⟨(R u53 Z2728 53),(R Z7708 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z277,(R (R (R Z4071 u32 32) u79 79) u96 96),Z277,Z277⟩,⟨Z1134,(R (R Z5431 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u104 Z2010 104),Z6949,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z2918 57)⟩,⟨⟨Z546,(R (R Z4464 u32 32) u96 96),Z546,Z546⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5609 u32 32) u96 96),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2245,Z7165,Z2245,Z2245⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨Z711,(R Z4901 u78 78),Z711,Z711⟩,⟨Z1517,Z5750,Z1517,Z1517⟩,⟨(R u64 Z2470 64),Z7368,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3799,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),Z5214,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z6830,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),Z7810,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4162,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,Z5473,Z1172,Z1172⟩,⟨(R u104 Z2068 104),(R Z7018 u110 110),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u68 Z586 68),Z4672,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,(R (R Z5626 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2291,(R Z7198 u110 110),Z2291,Z2291⟩,Z3359⟩,⟨⟨(R Z783 u32 32),(R Z4967 u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1553,Z6197,Z1553,Z1553⟩,⟨Z2599,Z7435,Z2599,Z2599⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R (R Z5243 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1905 117),Z6888,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z4370 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1211,(R (R Z5518 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2136,(R Z7064 u110 110),Z2136,Z2136⟩,(R u123 Z3087 123)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4819 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1429,(R (R Z5642 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2353,Z7250,Z2353,Z2353⟩,Z3428⟩,⟨⟨Z869,(R (R (R Z4987 u32 32) u79 79) u96 96),Z869,Z869⟩,⟨(R Z1601 u96 96),Z6722,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2662 u113 113),(R Z7484 u110 110),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,(R Z5033 u79 79),Z942,Z942⟩,⟨Z1736,Z6767,Z1736,Z1736⟩,⟨Z2709,(R Z7656 u110 110),Z2709,Z2709⟩⟩,⟨⟨Z228,(R (R (R Z3998 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1118,(R (R Z5350 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u104 Z1966 104),Z6923,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u64 Z2868 64)⟩,⟨⟨(R Z491 u78 78),(R (R Z4446 u32 32) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1300,(R (R Z5595 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u111 Z2220 111),Z7123,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u123 (R u111 Z3256 111) 123)⟩,⟨⟨Z668,(R Z4855 u78 78),Z668,Z668⟩,⟨Z1487,Z5695,Z1487,Z1487⟩,⟨(R u111 Z2435 111),Z7302,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5121 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1808,(R Z6789 u110 110),Z1808,Z1808⟩,⟨(R u53 Z2735 53),Z7743,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z301,(R Z4092 u79 79),Z301,Z301⟩,⟨Z1151,(R (R Z5436 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u111 Z2018 111),Z6973,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u4 Z555 4),(R (R Z4468 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1341,(R (R Z5614 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2264,Z7177,Z2264,Z2264⟩,Z3325⟩,⟨⟨Z719,(R Z4917 u79 79),Z719,Z719⟩,⟨(R Z1521 u32 32),Z5778,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u111 Z2487 111),Z7399,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3809,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),Z5220,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),Z6839,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z7844 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4180,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,Z5488,Z1177,Z1177⟩,⟨(R u104 Z2073 104),Z7038,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u123 Z1385 123),(R (R Z5630 u32 32) u96 96),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2295,Z7208,Z2295,Z2295⟩,Z3376⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4972 u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1567,Z6513,Z1567,Z1567⟩,⟨(R Z2609 u113 113),Z7448,(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3876,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,Z5256,Z1093,Z1093⟩,⟨(R u117 Z1914 117),(R Z6897 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4424 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,Z5540,Z1221,Z1221⟩,⟨Z2154,Z7071,Z2154,Z2154⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4828 u32 32) u78 78) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1441 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2357,Z7260,Z2357,Z2357⟩,Z3458⟩,⟨⟨Z888,(R Z4992 u79 79),Z888,Z888⟩,⟨(R Z1605 u79 79),Z6735,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2669,Z7504,Z2669,Z2669⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3683,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R Z5002 u79 79),Z908,Z908⟩,⟨(R u65 Z1698 65),Z6741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z7548 u110 110),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1102,(R (R Z5314 u32 32) u96 96),Z1102,Z1102⟩,⟨(R Z1945 u40 40),Z6907,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u53 Z2822 53)⟩,⟨⟨Z459,(R (R Z4432 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1233 u96 96),Z5570,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7077,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,(R u64 Z3170 64)⟩,⟨⟨Z657,(R (R (R Z4833 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨(R Z1446 u96 96),(R (R Z5651 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2363,Z7276,Z2363,Z2363⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,(R Z5052 u79 79),Z968,Z968⟩,⟨Z1750,(R Z6775 u110 110),Z1750,Z1750⟩,⟨Z2716,Z7692,Z2716,Z2716⟩⟩,⟨⟨Z249,(R Z4038 u78 78),Z249,Z249⟩,⟨Z1123,Z5419,Z1123,Z1123⟩,⟨(R (R Z2001 u40 40) u47 47),Z6935,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u104 Z2897 104)⟩,⟨⟨Z515,(R (R Z4454 u32 32) u96 96),Z515,Z515⟩,⟨Z1313,(R (R Z5601 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u123 Z2225 123),(R Z7133 u110 110),(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R u64 Z3269 64)⟩,⟨⟨Z675,(R Z4872 u78 78),Z675,Z675⟩,⟨Z1500,Z5707,Z1500,Z1500⟩,⟨(R u111 (R Z2449 u79 79) 111),(R Z7339 u110 110),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3782,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,Z6809,Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R Z7764 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4126,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1160,(R (R Z5442 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u104 Z2060 104),Z6990,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z564 4),Z4496,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1355,(R (R Z5619 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2271,(R Z7184 u110 110),Z2271,Z2271⟩,Z3339⟩,⟨⟨(R Z731 u47 47),(R Z4954 u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1544,Z5813,Z1544,Z1544⟩,⟨Z2560,Z7414,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6865 u110 110),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u68 Z372 68),Z4274,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R (R Z5511 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u104 Z2080 104),(R Z7049 u110 110),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3052⟩,⟨⟨Z606,(R (R (R Z4771 u32 32) u78 78) u96 96),Z606,Z606⟩,⟨(R Z1415 u32 32),(R (R Z5635 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2321 u47 47),(R Z7234 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3413⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,(R Z6673 u110 110),Z1572,Z1572⟩,⟨(R Z2634 u59 59),Z7456,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5013 u79 79),Z915,Z915⟩,⟨Z1715,Z6748,Z1715,Z1715⟩,⟨Z2694,Z7580,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,(R (R Z5343 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1949,(R Z6913 u110 110),Z1949,Z1949⟩,(R u117 Z2836 117)⟩,⟨⟨Z466,(R (R Z4437 u32 32) u96 96),Z466,Z466⟩,⟨(R u57 Z1244 57),(R (R Z5588 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7085,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3183⟩,⟨⟨Z661,(R (R (R Z4837 u32 32) u78 78) u96 96),Z661,Z661⟩,⟨Z1470,Z5669,Z1470,Z1470⟩,⟨Z2367,Z7293,Z2367,Z2367⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R (R Z5089 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1762,Z6781,Z1762,Z1762⟩,⟨(R u53 Z2722 53),(R Z7701 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z270,(R Z4068 u79 79),Z270,Z270⟩,⟨Z1127,Z5424,Z1127,Z1127⟩,⟨(R u104 Z2007 104),Z6941,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R Z2907 u128 128)⟩,⟨⟨Z543,(R (R Z4460 u32 32) u96 96),Z543,Z543⟩,⟨Z1328,(R (R Z5606 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u123 Z2235 123),Z7150,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u64 Z3276 64)⟩,⟨⟨Z707,(R Z4887 u78 78),Z707,Z707⟩,⟨Z1508,Z5729,Z1508,Z1508⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z7358 u110 110),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z5210,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z6820,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z7789,Z2753,Z2753⟩⟩,⟨⟨(R Z333 u79 79),Z4150,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1164,Z5455,Z1164,Z1164⟩,⟨(R u104 Z2065 104),Z7004,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z580 68),Z4566,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1365 u59 59),(R (R Z5623 u32 32) u96 96),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨Z2284,Z7193,Z2284,Z2284⟩,Z3353⟩,⟨⟨Z762,(R Z4961 u79 79),Z762,Z762⟩,⟨(R (R Z1550 u78 78) u96 96),Z5864,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,Z7425,Z2582,Z2582⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z6884,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4324,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1205,(R (R Z5515 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z7057,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3072⟩,⟨⟨Z615,(R Z4809 u78 78),Z615,Z615⟩,⟨Z1422,(R (R Z5639 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2350,(R Z7244 u110 110),Z2350,Z2350⟩,Z3422⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1594,Z6718,Z1594,Z1594⟩,⟨Z2646,(R Z7464 u110 110),Z2646,Z2646⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R Z5026 u79 79),Z938,Z938⟩,⟨Z1724,(R Z6760 u110 110),Z1724,Z1724⟩,⟨Z2704,(R Z7601 u110 110),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1115,(R (R Z5347 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1957,Z6920,Z1957,Z1957⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z487 u78 78),(R (R Z4442 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R (R Z5592 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R Z2210 u47 47) u59 59),(R Z7114 u110 110),(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨Z665,(R Z4846 u78 78),Z665,Z665⟩,⟨Z1475,Z5685,Z1475,Z1475⟩,⟨(R u111 Z2430 111),Z7297,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5118 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z6785,Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z7714 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R (R Z5432 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6961,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z4465 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5610 u32 32) u96 96),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2248,(R Z7168 u110 110),Z2248,Z2248⟩,Z3317⟩,⟨⟨Z713,(R Z4902 u78 78),Z713,Z713⟩,⟨Z1518,Z5766,Z1518,Z1518⟩,⟨(R u64 Z2473 64),(R Z7379 u110 110),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z5215,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z6834,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z7813 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4166,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,Z5479,Z1174,Z1174⟩,⟨(R u104 Z2070 104),(R Z7027 u110 110),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u68 Z587 68),Z4682,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u123 Z1374 123),(R (R Z5627 u32 32) u96 96),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2292,Z7200,Z2292,Z2292⟩,Z3372⟩,⟨⟨(R Z784 u32 32),(R Z4968 u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1564,Z6213,Z1564,Z1564⟩,⟨Z2602,Z7439,Z2602,Z2602⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R (R Z5244 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1907 117),Z6890,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z4421 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R (R Z5519 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2147,Z7068,Z2147,Z2147⟩,(R u123 Z3088 123)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4825 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1430,(R (R Z5643 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2354,(R Z7253 u110 110),Z2354,Z2354⟩,Z3451⟩,⟨⟨Z882,(R (R (R Z4988 u32 32) u79 79) u96 96),Z882,Z882⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6727 u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2666,Z7490,Z2666,Z2666⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z5034 u79 79),Z954,Z954⟩,⟨Z1737,Z6768,Z1737,Z1737⟩,⟨Z2710,(R Z7663 u110 110),Z2710,Z2710⟩⟩,⟨⟨Z237,(R (R (R Z4000 u32 32) u78 78) u96 96),Z237,Z237⟩,⟨Z1119,(R (R Z5351 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1969,Z6925,Z1969,Z1969⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z492 u78 78),(R (R Z4449 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1302,(R (R Z5596 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u123 (R u111 Z2221 111) 123),(R Z7124 u110 110),(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,(R u111 Z3257 111)⟩,⟨⟨Z669,(R Z4860 u78 78),Z669,Z669⟩,⟨(R (R Z1495 u89 89) u125 125),Z5697,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u111 Z2438 111),(R Z7303 u110 110),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3524⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5122 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,Z6791,Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z7744 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,(R Z4104 u79 79),Z304,Z304⟩,⟨Z1153,(R (R Z5438 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u111 Z2020 111),(R Z6978 u110 110),(R u111 Z2020 111),(R u111 Z2020 111)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z557 4),Z4472,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,(R (R Z5615 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2266,Z7178,Z2266,Z2266⟩,Z3327⟩,⟨⟨Z722,(R (R (R Z4924 u32 32) u79 79) u96 96),Z722,Z722⟩,⟨(R Z1522 u32 32),Z5794,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z7400,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3823,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z6844 u110 110),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4202 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1178,Z5493,Z1178,Z1178⟩,⟨(R u104 Z2076 104),Z7042,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z595,(R (R Z4744 u78 78) u79 79),Z595,Z595⟩,⟨(R u123 Z1386 123),(R (R Z5631 u32 32) u96 96),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R Z2316 u47 47),(R Z7211 u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3378⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4975 u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1568,Z6515,Z1568,Z1568⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7449 u110 110),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3877,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1097,Z5297,Z1097,Z1097⟩,⟨(R u117 Z1917 117),Z6901,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4425 u32 32) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1229 u96 96),Z5557,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2157,Z7072,Z2157,Z2157⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z653,(R (R (R Z4829 u32 32) u78 78) u96 96),Z653,Z653⟩,⟨(R Z1442 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2358,(R Z7261 u110 110),Z2358,Z2358⟩,Z3462⟩,⟨⟨Z890,(R Z4994 u79 79),Z890,Z890⟩,⟨Z1659,Z6736,Z1659,Z1659⟩,⟨Z2671,(R Z7508 u110 110),Z2671,Z2671⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25559 ok25559)
