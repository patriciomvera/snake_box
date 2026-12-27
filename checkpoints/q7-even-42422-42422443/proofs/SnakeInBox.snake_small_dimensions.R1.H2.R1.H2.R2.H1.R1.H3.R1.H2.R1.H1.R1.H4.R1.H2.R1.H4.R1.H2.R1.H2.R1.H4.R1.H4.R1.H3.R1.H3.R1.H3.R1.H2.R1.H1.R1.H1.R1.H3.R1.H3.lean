import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s35497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522845) (lf 7674674275065304383502) (lf 155653)) (node (lf 11476983971) (lf 138552290631758) (lf 828753597209968678) (lf 11476983971)) (node (lf 103916399583387) (lf 1144014372990271540) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509769) (lf 1022420479572934678) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1812062219) (lf 3375437) (lf 7231916391796985692180) (lf 1812062219)) (node (lf 15637749925) (lf 837764092583575580) (lf 8560226102284798001212) (lf 15637749925)) (node (lf 13624713411) (lf 139654621216822) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1022421581634715708) (lf 1859779) (lf 1859779))) (node (node (lf 3422740499) (lf 3539315) (lf 8560081966206000955414) (lf 3422740499)) (node (lf 91277957943850287122169894) (lf 15033073692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107521091) (lf 139654889832524) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 7674521151578461880332) (lf 1958091) (lf 1958091))) (node (node (lf 32437539397651) (lf 139649654775854) (lf 6789149504627947126816) (lf 32437539397651)) (node (lf 93091568025196665124454420) (lf 136354475638828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436465229) (lf 139654621511770) (lf 5436465229) (lf 5436465229)) (node (lf 7986798679) (lf 8560172032700990390284) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7969930266636251168782) (lf 1204363)) (node (lf 125905692565667) (lf 1026938369496236037) (lf 7010609521500759752752) (lf 125905692565667)) (node (lf 4094074909) (lf 136351522127924) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961290) (lf 1022413883174158368) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 7305757411287486660628) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 1026916379263352860) (lf 972886377472131142) (lf 12550774955)) (node (lf 8412634141899923931268) (lf 139650459664442) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1044959921273897028) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122323) (lf 112155286536197) (lf 7010483408616565243930) (lf 46732801122323)) (node (lf 131404458745999) (lf 16913268764) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132458639373) (lf 138553499172942) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 6789122472035066576908) (lf 15906676941) (lf 15906676941))) (node (node (lf 15944730714125) (lf 1026920777309929477) (lf 7305739403486046912544) (lf 15944730714125)) (node (lf 65425170178103) (lf 1116992774823395374) (lf 65425170178103) (lf 65425170178103)) (node (lf 1008921229322190992) (lf 139654621610086) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139105000063196) (lf 7010429358823966933006) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 188423) (lf 3506485) (lf 7231817312605183361044) (lf 188423)) (node (lf 88859811120685952419553286) (lf 17047486469) (lf 882802290296651824) (lf 88859811120685952419553286)) (node (lf 105015911309487) (lf 1008908583326662710) (lf 105015911309487) (lf 105015911309487)) (node (lf 51132995575837) (lf 1022435873675477028) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 96216999387275) (lf 3277151) (lf 936830092662407188) (lf 96216999387275)) (node (lf 59926403915789) (lf 136351656099868) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044291) (lf 1117018064396517434) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274597) (lf 5460875833932270125068) (lf 7047274597) (lf 7047274597))) (node (node (lf 10256777044238889312262) (lf 16644087836) (lf 7969786158045244817434) (lf 10256777044238889312262)) (node (lf 97318457409704) (lf 1008901985585709100) (lf 97318457409704) (lf 97318457409704)) (node (lf 121509793800333) (lf 125359358771284) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 7010510422517748121612) (lf 17114718415) (lf 17114718415))) (node (node (lf 85837127663781805736280084) (lf 123157785649210) (lf 8117423164328507850784) (lf 85837127663781805736280084)) (node (lf 100617327796375) (lf 8043699246124900122670) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 1022435872064864268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 7010456380421731205134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3350935) (lf 8560009907512451268628) (lf 1187973)) (node (lf 2751782949) (lf 138553901244518) (lf 7674692312553558081592) (lf 2751782949)) (node (lf 516129) (lf 1008923976489680950) (lf 516129) (lf 516129)) (node (lf 123709890961569) (lf 855780694478536752) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436088337) (lf 3391851) (lf 7231844335302459260950) (lf 5436088337)) (node (lf 130304812884133) (lf 981896874993221660) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 138552155996236) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 6051198665889813790732) (lf 909421) (lf 909421))) (node (node (lf 5972893717) (lf 1026915281966759980) (lf 7674737332057157451802) (lf 5972893717)) (node (lf 12148170899) (lf 1135009372221947948) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 138553499238486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 828739303558807564) (lf 958563) (lf 958563))) (node (node (lf 104464343318678) (lf 1026932874152804428) (lf 7010555471708161441828) (lf 104464343318678)) (node (lf 833265998702641304) (lf 1144031964773924910) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441748167) (lf 1130500273425743892) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 7674584203072756809742) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 8117414147233648443406) (lf 286739)) (node (lf 1351717) (lf 119852807913477) (lf 7674701309857208188966) (lf 1351717)) (node (lf 9224227824150620029082) (lf 1144016572013559860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 124804636852246) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 11476770955) (lf 3490125) (lf 8117360107336654782484) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 1035922479140667420) (lf 936853182406590526) (lf 8560118009301034123428)) (node (lf 14161633475) (lf 1117004870256787514) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1022435875286089788) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 3219847) (lf 8117414151631694954518) (lf 10134659219)) (node (lf 105015240155307) (lf 17046339612) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698520779) (lf 138552290213966) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 6493947545257412608012) (lf 2056395) (lf 2056395))) (node (node (lf 10404224881745549475850) (lf 981883680853491717) (lf 6789194540624220913696) (lf 10404224881745549475850)) (node (lf 103916265447589) (lf 1144039661221216300) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 138553901973606) (lf 5436448841) (lf 5436448841)) (node (lf 16712007896) (lf 7969930265536739541004) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1597587) (lf 3457325) (lf 990869989656068110) (lf 1597587)) (node (lf 125906229469349) (lf 1035947767908483077) (lf 8117414165925346115632) (lf 125906229469349)) (node (lf 139100906021045) (lf 1117012566435643444) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510733439179) (lf 1022421579755667488) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 95117487743115) (lf 3178841) (lf 846758100114833428) (lf 95117487743115)) (node (lf 11745452171) (lf 139649654046748) (lf 990906273539784784) (lf 11745452171)) (node (lf 1630279) (lf 1135024766324490298) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1044959921408114758) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83417800140907063963435012) (lf 9060384796) (lf 720660609083113498) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 138553766739996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 1135033563759820878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129237069837) (lf 138550680002614) (lf 828750298675085344) (lf 51129237069837)) (node (lf 65424633159703) (lf 7600896323561772761134) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167571) (lf 1022398488668962828) (lf 5839167571) (lf 5839167571)) (node (lf 17114808558) (lf 666610816484802574) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1237127) (lf 3424567) (lf 693635712783958036) (lf 1237127)) (node (lf 127005338443943) (lf 1035953265466703877) (lf 8117459201921619902512) (lf 127005338443943)) (node (lf 140200551866543) (lf 1008918478931460150) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103322218701) (lf 1022418281623388198) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 113811198697611) (lf 3375461) (lf 5903651740395191353366) (lf 113811198697611)) (node (lf 90673421238057828838834188) (lf 927843783054671900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 1135033562417643578) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258153) (lf 6493893502061884063756) (lf 7047258153) (lf 7047258153))) (node (node (lf 12282159251) (lf 17046741020) (lf 6936804518712649908250) (lf 12282159251)) (node (lf 97318323159184) (lf 1144009974406823980) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707800064226900869260) (lf 17047486548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909417) (lf 7231916387398939181068) (lf 909417) (lf 909417))) (node (node (lf 10805797015) (lf 136351925198906) (lf 8560172043696106668064) (lf 10805797015)) (node (lf 855785096552431766) (lf 1144026467215704110) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974726246480931749908) (lf 1022431474152505358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326217) (lf 8117261024846317568014) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253521) (lf 3522881) (lf 7231862348601457147924) (lf 1253521)) (node (lf 3288670245) (lf 16913465349) (lf 8117423177522647384120) (lf 3288670245)) (node (lf 4094042145) (lf 1117012566569861174) (lf 4094042145) (lf 4094042145)) (node (lf 1013430876934635680) (lf 1022431476434206768) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11879456911) (lf 3539307) (lf 720658410059857942) (lf 11879456911)) (node (lf 8707655931444491223180) (lf 138552155930652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270279) (lf 1117012568046256204) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 7010429357724455305228) (lf 811083) (lf 811083))) (node (node (lf 10268893333) (lf 138550008184837) (lf 936833391197290522) (lf 10268893333)) (node (lf 12550824099) (lf 1008918478260371500) (lf 12550824099) (lf 12550824099)) (node (lf 131405666967751) (lf 1135033564296691798) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 7674692288364302270476) (lf 679987) (lf 679987))) (node (node (lf 1318945) (lf 138552156397644) (lf 8560118002699601379364) (lf 1318945)) (node (lf 1116994424628641944) (lf 1144034163797213230) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 118761685926086) (lf 855765299705135124) (lf 118761685926086) (lf 118761685926086)) (node (lf 3162391) (lf 6789194530728616263694) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 7305793436785970806798) (lf 1138821)) (node (lf 55528894308389) (lf 126452763508820) (lf 7010591507102250238000) (lf 55528894308389)) (node (lf 1548349) (lf 7896134304032744914996) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 1022418280818081818) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624270987) (lf 3490127) (lf 7010591491709087449108) (lf 13624270987)) (node (lf 3959791659) (lf 810743593928343580) (lf 8560181070686570725444) (lf 3959791659)) (node (lf 55531042021443) (lf 8486430117691059191866) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598382910851810972958756) (lf 1022424880303865918) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403111059) (lf 94560953008133) (lf 7969930271034297679894) (lf 10403111059)) (node (lf 131403519221927) (lf 139652338728988) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893197963) (lf 1135024767666667598) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 7674539165976971395084) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 136351522529332) (lf 7305703374689027883040) (lf 12550627467)) (node (lf 846777897163571364) (lf 139654621134892) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912858316945) (lf 17047716064) (lf 114912858316945) (lf 114912858316945)) (node (lf 136904768684216) (lf 972854491634925580) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 172037) (lf 3408175) (lf 6936651393026784149524) (lf 172037)) (node (lf 8412526037914533249156) (lf 139652607197189) (lf 7674701315354766327856) (lf 8412526037914533249156)) (node (lf 138551150198964) (lf 138553498959924) (lf 138551150198964) (lf 138551150198964)) (node (lf 1126020867820241050) (lf 1044959918857977888) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 8117423157731438084116) (lf 7527046280383705464964)) (node (lf 1417261) (lf 136351521865756) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 1117012566838296634) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 114355853836368) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83572884127876) (lf 15033475100) (lf 6936723453919357091866) (lf 83572884127876)) (node (lf 3288719405) (lf 139653412601884) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082829) (lf 1026938369496236116) (lf 114912724082829) (lf 114912724082829)) (node (lf 909391) (lf 8560009903114404757516) (lf 909391) (lf 909391))) (node (node (lf 51129505521685) (lf 918836583665713157) (lf 7305757417884556427296) (lf 51129505521685)) (node (lf 105015777091763) (lf 1008908582789791790) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 1022408384273760268) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7231799294908138962958) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3211577) (lf 6789122476433113088020) (lf 598033)) (node (lf 127005875298467) (lf 136354743484423) (lf 8117504237917893689392) (lf 127005875298467)) (node (lf 17114325175) (lf 1008919578443104310) (lf 17114325175) (lf 17114325175)) (node (lf 1135030266232520908) (lf 1022431475763118118) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1140973581) (lf 3539301) (lf 7231817313704694988822) (lf 1140973581)) (node (lf 103915460059301) (lf 123157785034780) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 139654889685050) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 7231763265011608305676) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7896026202252887867526) (lf 783720902222528556) (lf 8117414153830718210074) (lf 7896026202252887867526)) (node (lf 3557187619) (lf 1008906383632285740) (lf 3557187619) (lf 3557187619)) (node (lf 1695823) (lf 138553900974164) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 792710506539778060) (lf 7315726417) (lf 7315726417))) (node (node (lf 12819112087) (lf 139650460065850) (lf 8117504229121800667168) (lf 12819112087)) (node (lf 3825655849) (lf 1135020367472607278) (lf 3825655849) (lf 3825655849)) (node (lf 52232775721031) (lf 1022401787740766228) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 6789122473134578204686) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646745) (lf 3195205) (lf 6494001592850987663380) (lf 1646745)) (node (lf 7046832169) (lf 17047683205) (lf 936849883871707192) (lf 7046832169)) (node (lf 466993) (lf 136354475720758) (lf 466993) (lf 466993)) (node (lf 1013430876934635680) (lf 1022438073504071728) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14026940557) (lf 3457393) (lf 6789194535126662774806) (lf 14026940557)) (node (lf 1433647) (lf 981897974504865820) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 136354475901004) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 8117234002149041668108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805780629) (lf 139649520558124) (lf 6493992592248802672672) (lf 10805780629)) (node (lf 33538661834773) (lf 1117005968828907564) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532684431) (lf 136354476015706) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056371) (lf 8560136003903971360780) (lf 2056371) (lf 2056371))) (node (node (lf 15100813465) (lf 139651668041804) (lf 7231916401692590342182) (lf 15100813465)) (node (lf 94905178124558541550665754) (lf 139653010538542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211594469526) (lf 1022431474555158548) (lf 118211594469526) (lf 118211594469526)) (node (lf 3293463) (lf 7305703364793423233038) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 882783598598979598) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 17046339589) (lf 7969822198936891752496) (lf 88255274414891845003001860)) (node (lf 33539064504365) (lf 1144027567130001460) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454455960) (lf 124804905287706) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 1155085) (lf 3342673) (lf 8117396136133673811988) (lf 1155085)) (node (lf 3959775267) (lf 95663149137948) (lf 990899676470018116) (lf 3959775267)) (node (lf 97926681115941660810297348) (lf 123157785247802) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1062977070778040484) (lf 1022425980218163268) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 14161240211) (lf 98965106622492) (lf 6125039693076896153626) (lf 14161240211)) (node (lf 96218744414351) (lf 139652607197212) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1135026966689955918) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 8559982881516640485388) (lf 7315693645) (lf 7315693645))) (node (node (lf 18143888236565) (lf 139650057412660) (lf 792721501656055840) (lf 18143888236565)) (node (lf 846777897163456660) (lf 1135006073821233198) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123709085556881) (lf 138555109965924) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089211) (lf 6124985643284297842702) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3375413) (lf 6493947549655459119124) (lf 1220741)) (node (lf 30239724216359) (lf 125359359058020) (lf 8560145030894435418160) (lf 30239724216359)) (node (lf 4228341815) (lf 1135033562014990388) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1022424878559035428) (lf 1810525) (lf 1810525))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 8117450179329202356244) (lf 9961448974183116652550)) (node (lf 33538124898317) (lf 918834384642424860) (lf 33538124898317) (lf 33538124898317)) (node (lf 127007486189767) (lf 136354475753530) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 124809066037336) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1237015) (lf 125353386082332) (lf 7010555466210603302938) (lf 1237015)) (node (lf 3288702993) (lf 6862972516317008347180) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1035947767908483156) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 7674584201973245181964) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537050976269) (lf 102263641767994) (lf 846764697184600096) (lf 33537050976269)) (node (lf 105015777091735) (lf 1135009372356165678) (lf 105015777091735) (lf 105015777091735)) (node (lf 981902380672499858) (lf 1022418279878557708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3449251) (lf 5903651735997144842254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 3440955) (lf 7674566191972782178324) (lf 1187975)) (node (lf 8486322021408760414342) (lf 139653278638180) (lf 990888681353740336) (lf 8486322021408760414342)) (node (lf 4228325409) (lf 123157516812342) (lf 4228325409) (lf 4228325409)) (node (lf 192420910940246) (lf 846773493613166640) (lf 192420910940246) (lf 192420910940246))) (node (node (lf 2214731789) (lf 3457383) (lf 6125039690877872898070) (lf 2214731789)) (node (lf 103915728511117) (lf 138550947823644) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 1144027568740614220) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 8117206980551277395980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 94563637493765) (lf 8117423161029972967450) (lf 3825410071)) (node (lf 3959840787) (lf 1008908582655574060) (lf 3959840787) (lf 3959840787)) (node (lf 52232238784527) (lf 1117012568717344854) (lf 52232238784527) (lf 52232238784527)) (node (lf 7047094321) (lf 7305739392490930634764) (lf 7047094321) (lf 7047094321))) (node (node (lf 12819062927) (lf 963882476215304197) (lf 8560280130087163756576) (lf 12819062927)) (node (lf 136901614297257) (lf 138550142730286) (lf 136901614297257) (lf 136901614297257)) (node (lf 65426915254295) (lf 1022408384810631188) (lf 65426915254295) (lf 65426915254295)) (node (lf 3244303) (lf 7674566188674247294990) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006739467) (lf 3211591) (lf 7674593213570546450452) (lf 1006739467)) (node (lf 12416524455) (lf 17047715975) (lf 7674737350748855124028) (lf 12416524455)) (node (lf 1597507) (lf 1144039661892304950) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 1022420481854636088) (lf 811075) (lf 811075))) (node (node (lf 7674638256168252850316) (lf 3391859) (lf 7305703369191469744150) (lf 7674638256168252850316)) (node (lf 34637904994319) (lf 136353266909212) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 1117019165116121164) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 6493929530858903093260) (lf 1941707) (lf 1941707))) (node (node (lf 14563942553) (lf 138550142418949) (lf 7674584212968361459744) (lf 14563942553)) (node (lf 31339638464533) (lf 1144031964639707180) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074416656526) (lf 1144039664308224090) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 137454121795762) (lf 8560145011103226118156) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 87650737709102135901454371) (lf 1026933971449659397) (lf 8117360117232259432486) (lf 87650737709102135901454371)) (node (lf 105016045559987) (lf 138555109523502) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691760790363645214744) (lf 1130531059751780372) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277083) (lf 792711606051405838) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155659) (lf 3178785) (lf 7969822180245194080270) (lf 155659)) (node (lf 12013854883) (lf 117653516222469) (lf 8560118003799113007142) (lf 12013854883)) (node (lf 105015911276699) (lf 1008908583192444980) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930391) (lf 1022421579084578838) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 2885804043) (lf 3391821) (lf 7305703368091958116372) (lf 2885804043)) (node (lf 12416589993) (lf 927836086473162780) (lf 990895278423507004) (lf 12416589993)) (node (lf 14161584323) (lf 139654889652278) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022424880169648188) (lf 1859747) (lf 1859747))) (node (node (lf 5570224147) (lf 3252619) (lf 6936804516513626652694) (lf 5570224147)) (node (lf 91277957943850287122169870) (lf 126450682986524) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107521035) (lf 963883575726997582) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 7969669056758351577100) (lf 1958059) (lf 1958059))) (node (node (lf 50031738724379) (lf 837768490630152197) (lf 6936723457217891975200) (lf 50031738724379)) (node (lf 103916265447603) (lf 138553498894380) (lf 103916265447603) (lf 103916265447603)) (node (lf 44535523155985) (lf 139654889947226) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986798647) (lf 7674737324360576057356) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8117504219226196017166) (lf 1335435)) (node (lf 125906229436579) (lf 138552827101189) (lf 7231970450385677025328) (lf 125906229436579)) (node (lf 4094009373) (lf 139650057011252) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 1130500274231050272) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 7674692292762348781588) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 1035923578652311580) (lf 990900775981645894) (lf 11611234443)) (node (lf 1026930679425286276) (lf 1008923976758116410) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 65427989127207) (lf 1022431477910601798) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 46731190542357) (lf 112159246352412) (lf 7674566195271317061658) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 17047486492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 139653010800718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 6936696424625011425292) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537051025429) (lf 1026920779524898870) (lf 7674674284960909033504) (lf 33537051025429)) (node (lf 31339772698647) (lf 1135007173332877358) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322158224) (lf 139654890045542) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139105000063164) (lf 7231790287708884205582) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 319495) (lf 3522869) (lf 7674539170375017906196) (lf 319495)) (node (lf 100616656707747) (lf 17047486597) (lf 8560172052492199690288) (lf 100616656707747)) (node (lf 12819325111) (lf 1116994974383554614) (lf 12819325111) (lf 12819325111)) (node (lf 123709890977997) (lf 124805576376356) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 11745239183) (lf 3318163) (lf 8560226080294565445652) (lf 11745239183)) (node (lf 90671650296583557193433100) (lf 138550679355420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023109831) (lf 1135032462905999418) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274569) (lf 5534662810227242549260) (lf 7047274569) (lf 7047274569))) (node (node (lf 118207768879251) (lf 16644104220) (lf 8117360110635189665818) (lf 118207768879251)) (node (lf 797232803100295312) (lf 8412499018511429255212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306960629901) (lf 126458870415444) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 6789194529629104635916) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663781805736280076) (lf 123157785665594) (lf 8560145022098342395936) (lf 85837127663781805736280076)) (node (lf 855785096552530086) (lf 1008918478394589230) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 102762089264516544363790356) (lf 1044959917515800588) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3211529) (lf 7231817309306648477710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3375425) (lf 6493992585651732906004) (lf 1253509)) (node (lf 3288670247) (lf 139653412601861) (lf 8117414170323392626744) (lf 3288670247)) (node (lf 4094107697) (lf 1135024766056054838) (lf 4094107697) (lf 4094107697)) (node (lf 123709890896033) (lf 1022424879364341808) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5436219409) (lf 3441003) (lf 7305631311597431685142) (lf 5436219409)) (node (lf 130304812884109) (lf 123158993141788) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047159881) (lf 139651667624012) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 6493920523659648335884) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 1035922479140667397) (lf 891797394923503642) (lf 3825475609)) (node (lf 12550856883) (lf 1144016571476688940) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644899552838074382) (lf 139653010866262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 8560117989505461846028) (lf 958547) (lf 958547))) (node (node (lf 104464343318670) (lf 136353132675077) (lf 7674638258362913259556) (lf 104464343318670)) (node (lf 1116994424628740264) (lf 1008926174976098350) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 119311441748119) (lf 1022418280415428628) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227925) (lf 6494001589552452780046) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 7305766415188206534670) (lf 548883)) (node (lf 55528894275619) (lf 15033491540) (lf 8117504232420335550502) (lf 55528894275619)) (node (lf 9224227824150619963546) (lf 918833285667848244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 1044959918186889238) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 13624254603) (lf 3539277) (lf 792714904586289172) (lf 13624254603)) (node (lf 1400875) (lf 136350984929308) (lf 7674737355146901635140) (lf 1400875)) (node (lf 8338874188302428700867) (lf 1135019268766269498) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328208785445) (lf 1022438074309378108) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10403094675) (lf 3416479) (lf 7674701301061115166742) (lf 10403094675)) (node (lf 97318524510351) (lf 123159664312348) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 139651801841742) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 6789095450437302304780) (lf 2056363) (lf 2056363))) (node (node (lf 10404368996933625331722) (lf 123157382996020) (lf 6936768493214165762080) (lf 10404368996933625331722)) (node (lf 103916265447573) (lf 1117019162968637484) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448785) (lf 139653413601382) (lf 5436448785) (lf 5436448785)) (node (lf 16712007864) (lf 8117504218126684389388) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 1597603) (lf 3506477) (lf 5903633724897170210836) (lf 1597603)) (node (lf 125906229502117) (lf 136354072313861) (lf 846773493277622320) (lf 125906229502117)) (node (lf 139100906021037) (lf 1144034164199866420) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733439131) (lf 1022424878290599968) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 112711552835723) (lf 3211609) (lf 8560136008302017871892) (lf 112711552835723)) (node (lf 12550758563) (lf 837768490630152220) (lf 8560280156475442823248) (lf 12550758563)) (node (lf 47834057990211) (lf 1144031965579231290) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563297027211302) (lf 1022435876628267088) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 83418980732527781374738436) (lf 117656804573212) (lf 8560009910810986151962) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 139653278367772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 139654621413454) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 7969714092754625363980) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 51131384569883) (lf 138550680018998) (lf 8560118000500578123808) (lf 51131384569883)) (node (lf 93696104730989123407855654) (lf 837765193840148526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603027) (lf 1022401787203895308) (lf 6107603027) (lf 6107603027)) (node (lf 140204511707326) (lf 5903633721598635327502) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1368199) (lf 3473719) (lf 8559982885914686996500) (lf 1368199)) (node (lf 127005875314855) (lf 1035953267547095140) (lf 891809489551409200) (lf 127005875314855)) (node (lf 17114325179) (lf 1117004869988352054) (lf 17114325179) (lf 17114325179)) (node (lf 1135030266232520908) (lf 1022420480646676518) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 13892968591) (lf 3424613) (lf 6051225692985136201750) (lf 13892968591)) (node (lf 90673421238059478307602444) (lf 102260219002908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466157489772093574) (lf 1144040761672384570) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 6789041407241773760524) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429642899) (lf 17045880839) (lf 7969822186842263846938) (lf 14429642899)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 136354743484500) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 7305703363693911605260) (lf 7449944145) (lf 7449944145))) (node (node (lf 10805797007) (lf 138550947823621) (lf 7674737335355692335136) (lf 10805797007)) (node (lf 855784546461073558) (lf 1008919577906233390) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400518164) (lf 124804099981326) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178765) (lf 693632414249074702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384593) (lf 3547567) (lf 7305649324896429572116) (lf 1384593)) (node (lf 3825541157) (lf 16913465477) (lf 7674728341350577111096) (lf 3825541157)) (node (lf 499761) (lf 1135026965079343158) (lf 499761) (lf 499761)) (node (lf 123709823844512) (lf 936845487771353136) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 14026940559) (lf 3285391) (lf 8560009908611962896406) (lf 14026940559)) (node (lf 8707709976289488486540) (lf 139651667558428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 1135026966555738188) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 7231790286609372577804) (lf 811051) (lf 811051))) (node (node (lf 10805780631) (lf 138550008913964) (lf 8560226083593100328986) (lf 10805780631)) (node (lf 12550824083) (lf 8486421102795223040044) (lf 12550824083) (lf 12550824083)) (node (lf 114912858267791) (lf 139654621478998) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 7969840193544191967244) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830105) (lf 139651667558405) (lf 7010609514903689986084) (lf 2214830105)) (node (lf 1116994424494424216) (lf 1035951071275302958) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 118761685926038) (lf 1022421578950361108) (lf 118761685926038) (lf 118761685926038)) (node (lf 3211543) (lf 6936768483318561112078) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 7674728318260832927758) (lf 1204357)) (node (lf 55528894341157) (lf 16643686405) (lf 7231952435987167510576) (lf 55528894341157)) (node (lf 4094124085) (lf 1008919578308886580) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 1022420479841370138) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 11476885643) (lf 3178833) (lf 7305739396888977145876) (lf 11476885643)) (node (lf 3020251147) (lf 837765192095219740) (lf 8117504248913009967172) (lf 3020251147)) (node (lf 55531042086981) (lf 1117005969768431674) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 990896378270679102) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013723795) (lf 94567060045852) (lf 8117504223624242528278) (lf 12013723795)) (node (lf 105015240155279) (lf 123159932780572) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698504387) (lf 1144031966921408590) (lf 14698504387) (lf 14698504387)) (node (lf 893029) (lf 7969687071156861091852) (lf 893029) (lf 893029))) (node (node (lf 14698111115) (lf 138550545121285) (lf 7674638256163890004000) (lf 14698111115)) (node (lf 846777897163571348) (lf 139654889570348) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123709085573321) (lf 1117019166726733924) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 990868890144440332) (lf 1007707) (lf 1007707)))) (node (node (node (lf 303109) (lf 3440943) (lf 7969669061156398088212) (lf 303109)) (node (lf 8412526040113556504708) (lf 139652607549530) (lf 7969849220534656024624) (lf 8412526040113556504708)) (node (lf 138551150198956) (lf 139653010587700) (lf 138551150198956) (lf 138551150198956)) (node (lf 1126020867820175514) (lf 1022413883442593828) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 918828891447050372) (lf 3391835) (lf 855765299369590804) (lf 918828891447050372)) (node (lf 26941055131661) (lf 138550545121308) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821732469624815622) (lf 1135026965347778618) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 124808529166416) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 810731505810817156) (lf 15033491484) (lf 7010510430214329516058) (lf 810731505810817156)) (node (lf 3288719405) (lf 16913465372) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849541) (lf 136353803845716) (lf 121509793849541) (lf 121509793849541)) (node (lf 909359) (lf 6493992581253686394892) (lf 909359) (lf 909359))) (node (node (lf 33537319477261) (lf 918836587625283642) (lf 7674692299359418548256) (lf 33537319477261)) (node (lf 101717107957927) (lf 8412553062806469427246) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 792710506875322380) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 7305586271203111387150) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598041) (lf 3277113) (lf 6936696429023057936404) (lf 598041)) (node (lf 127005875364007) (lf 138553766739973) (lf 936845485825196080) (lf 127005875364007)) (node (lf 17114325167) (lf 1117005969499996214) (lf 17114325167) (lf 17114325167)) (node (lf 138553297944780) (lf 1044959919260631078) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 2214731791) (lf 3359079) (lf 7674539171474529533974) (lf 2214731791)) (node (lf 103915460059277) (lf 1026922976333217820) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416071) (lf 7896134317226884448332) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899561) (lf 7305550241306580729868) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253401) (lf 810742494416699397) (lf 846761398649716762) (lf 1253401)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 44535523139599) (lf 139653412601940) (lf 44535523139599) (lf 44535523139599)) (node (lf 893009) (lf 8560081960708442816524) (lf 893009) (lf 893009))) (node (node (lf 12819112079) (lf 139650460082234) (lf 936836689732173856) (lf 12819112079)) (node (lf 3825655833) (lf 1144027566727348270) (lf 3825655833) (lf 3825655833)) (node (lf 65427317923927) (lf 720657310883774484) (lf 65427317923927) (lf 65427317923927)) (node (lf 3326221) (lf 6936696425724523053070) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646761) (lf 3227973) (lf 6789149498030877360148) (lf 1646761)) (node (lf 7046897705) (lf 17047715845) (lf 7231979464182001549372) (lf 7046897705)) (node (lf 466977) (lf 138553498976310) (lf 466977) (lf 466977)) (node (lf 1859683) (lf 1130524464560963632) (lf 1859683) (lf 1859683))) (node (node (lf 11879587985) (lf 3482023) (lf 6936768487716607623190) (lf 11879587985)) (node (lf 26941189349391) (lf 123159127375900) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564335817) (lf 138553499156556) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 666609716973174796) (lf 1958125) (lf 1958125))) (node (node (lf 12416393365) (lf 123156980342830) (lf 6789140497428692369440) (lf 12416393365)) (node (lf 29140480991253) (lf 1144027566593130540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071971074416656582) (lf 138553499271258) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859795) (lf 7674701295563557027852) (lf 1859795) (lf 1859795))) (node (node (lf 15100813457) (lf 113255335444485) (lf 7305703377987562766374) (lf 15100813457)) (node (lf 94905178124558541550600218) (lf 1135032462100693038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1022435872601735188) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7674638246268285353998) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 7969885230639977381902) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 17046741076) (lf 8117396151526836600880) (lf 88255274414894044227608580)) (node (lf 33539064504349) (lf 963869282075836468) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 1044959918455324698) (lf 1794139) (lf 1794139))) (node (node (lf 24740957921293) (lf 3375445) (lf 828743701605318676) (lf 24740957921293)) (node (lf 3959775243) (lf 963865983540641820) (lf 7969930297422576746566) (lf 3959775243)) (node (lf 125907840311491) (lf 1035930175722389562) (lf 125907840311491) (lf 125907840311491)) (node (lf 8707908163813707907236) (lf 1022431477776384068) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7748434236364146507923) (lf 100064618266652) (lf 6493974574551758274586) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 125359358771228) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132727140421) (lf 1144034165944696910) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 6051252709085342334988) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143888236557) (lf 139650057429044) (lf 8560081971703559094304) (lf 18143888236557)) (node (lf 1499191) (lf 1144013273075974190) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 139654621593700) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056411) (lf 6493920524759159963662) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1351813) (lf 3391797) (lf 6789095454835348815892) (lf 1351813)) (node (lf 56628540153895) (lf 126458870415365) (lf 7305793455477668479024) (lf 56628540153895)) (node (lf 4228341807) (lf 1144040761269731380) (lf 4228341807) (lf 4228341807)) (node (lf 51133398294605) (lf 1022425978070679588) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 8560172037099036901396) (lf 9961593089371192508422)) (node (lf 26941055082509) (lf 927841584031383580) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 138553499009082) (lf 127008023060679) (lf 127008023060679)) (node (lf 1044962122311188646) (lf 1044959922616074328) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10256632912558071889926) (lf 126450682527749) (lf 7231916395095520575514) (lf 10256632912558071889926)) (node (lf 97318524526761) (lf 7527055302971760164908) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306960662733) (lf 136354072313940) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 6494001588452941152268) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129237020685) (lf 963872583899070522) (lf 8560136014899087638560) (lf 51129237020685)) (node (lf 101717107859607) (lf 1144016571610906670) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 1022420478901846028) (lf 46734814781461) (lf 46734814781461)) (node (lf 3514795) (lf 6125012664882062114830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3473723) (lf 7969714097152671875092) (lf 1253511)) (node (lf 8486322024707362447494) (lf 139653278654564) (lf 8560280138883256778800) (lf 8486322024707362447494)) (node (lf 516153) (lf 136351656345654) (lf 516153) (lf 516153)) (node (lf 192420910940238) (lf 1022420481317765168) (lf 192420910940238) (lf 192420910940238))) (node (node (lf 3288473613) (lf 3506535) (lf 6493974572352735019030) (lf 3288473613)) (node (lf 130304812916909) (lf 139650459451420) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286981) (lf 963882476215369804) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 639588119208902668) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5972893719) (lf 981879282806915077) (lf 7305793443383040573466) (lf 5972893719)) (node (lf 12282405043) (lf 8412553061706957799468) (lf 12282405043) (lf 12282405043)) (node (lf 52232104534031) (lf 1135026967226826838) (lf 52232104534031) (lf 52232104534031)) (node (lf 663601) (lf 7674674273965792755724) (lf 663601) (lf 663601))) (node (node (lf 12819030159) (lf 981896874993221637) (lf 1044923081460269088) (lf 12819030159)) (node (lf 136901614297241) (lf 139649654358062) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232641372183) (lf 792714904921833492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 720654012013346830) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1812045835) (lf 3227975) (lf 6789194534027151147028) (lf 1812045835)) (node (lf 15637749927) (lf 783720896249823260) (lf 8117459208518689669180) (lf 15637749927)) (node (lf 4765294659) (lf 1135033562149208118) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1022421581366280248) (lf 811043) (lf 811043))) (node (node (lf 1543675923) (lf 3424627) (lf 7674638250666331865110) (lf 1543675923)) (node (lf 25841409253391) (lf 138552290164764) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 1135033563625603148) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 6936651388628737638412) (lf 1941675) (lf 1941675))) (node (node (lf 14564139161) (lf 138550143131694) (lf 738678306127511584) (lf 14564139161)) (node (lf 33538661720085) (lf 1117012565898772524) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071971074416623758) (lf 1117019166055645274) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564565) (lf 7674728317161321299980) (lf 7852564565) (lf 7852564565))) (node (node (lf 11208532131) (lf 1026933973664432206) (lf 8560081975002093977638) (lf 11208532131)) (node (lf 105016045559979) (lf 139654621151278) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549287205854937112) (lf 1022413882503069718) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3375389) (lf 8560081961807954444302) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286731) (lf 3211553) (lf 828740403070435342) (lf 286731)) (node (lf 12013887651) (lf 117656670355540) (lf 7674692302657953431590) (lf 12013887651)) (node (lf 105015911211163) (lf 1116994974249336884) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509721) (lf 1022424877619511318) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9597722763) (lf 3440973) (lf 7674638249566820237332) (lf 9597722763)) (node (lf 15637815465) (lf 963864884028997660) (lf 7674737351848366751806) (lf 15637815465)) (node (lf 13624729795) (lf 1008918479199895610) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1022425979681292348) (lf 1876069) (lf 1876069))) (node (node (lf 3422773267) (lf 3449251) (lf 7674674279463350894614) (lf 3422773267)) (node (lf 91277957943850287122137102) (lf 16643686428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893214411) (lf 123159127425102) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 8559964867118130970636) (lf 1859787) (lf 1859787))) (node (node (lf 50031738707987) (lf 918833285130780677) (lf 7305658338692754096160) (lf 50031738707987)) (node (lf 101716973740197) (lf 139653010522156) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 139653279383652) (lf 5436465225) (lf 5436465225)) (node (lf 7986667575) (lf 7969885229540465754124) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3391789) (lf 8560226076996030562318) (lf 1597579)) (node (lf 99517413531813) (lf 138552827502678) (lf 7305757426680649449520) (lf 99517413531813)) (node (lf 33538661785629) (lf 1117010367412355124) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584816600607743361050) (lf 1022418281220735008) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 7969840197942238478356) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 136351119163420) (lf 8117540284307098763344) (lf 11745452195)) (node (lf 1026932878448541828) (lf 8486466146488078221370) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801155093) (lf 113258757996572) (lf 7969714100451206758426) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 1035953265466703900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 1144039663502917710) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484301) (lf 7010483400919983849484) (lf 16980484301) (lf 16980484301))) (node (node (lf 51129237069845) (lf 136351656747062) (lf 7969822190140798730272) (lf 51129237069845)) (node (lf 34638307581975) (lf 1144014372587618350) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229187940496) (lf 17047716088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104999932092) (lf 7674512145478718750734) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 581639) (lf 3359031) (lf 7969687075554907602964) (lf 581639)) (node (lf 127004935774371) (lf 17047486471) (lf 7674737344151785357360) (lf 127004935774371)) (node (lf 140200551866551) (lf 1135009372893036598) (lf 140200551866551) (lf 140200551866551)) (node (lf 139103322218715) (lf 1044959919126413348) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 13892722831) (lf 3342687) (lf 990873288190951444) (lf 13892722831)) (node (lf 90673421238059478307651620) (lf 139650190983196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7896134315035445444742) (lf 1144039662160740410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274537) (lf 5903597691702104670220) (lf 7047274537) (lf 7047274537))) (node (node (lf 12282175639) (lf 16912523292) (lf 792718203121172506) (lf 12282175639)) (node (lf 97318457409680) (lf 1116988376642601004) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898132676) (lf 16644833364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 6936768482219049484300) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663780156267462668) (lf 1026922978682372154) (lf 7305793446681575456800) (lf 85837127663780156267462668)) (node (lf 855785096552530070) (lf 1117004869451481134) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 102762974726248130400632852) (lf 1022418280012775438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227913) (lf 7305604285601620901902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3408193) (lf 6789140490831622602772) (lf 1384581)) (node (lf 3825541159) (lf 139653412855910) (lf 8560136028093227171896) (lf 3825541159)) (node (lf 4094107681) (lf 1144031965310795830) (lf 4094107681) (lf 4094107681)) (node (lf 123709622460577) (lf 1022425978875985968) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731956877) (lf 3457387) (lf 7674566193072293806102) (lf 9731956877)) (node (lf 6936768500368374268044) (lf 1035940071326973980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 1117010369022967884) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 6789068428839538032652) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 136350984929285) (lf 7969930273233320935450) (lf 5972959257)) (node (lf 12282388643) (lf 7600977387255553949740) (lf 12282388643) (lf 12282388643)) (node (lf 114912858300615) (lf 1117018066275565654) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 7010609501709550452748) (lf 958515) (lf 958515))) (node (node (lf 104464343285902) (lf 136353133142092) (lf 8117360116132747804708) (lf 104464343285902)) (node (lf 1116994424628740248) (lf 1117012566032990254) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 119311441649815) (lf 846758100450377748) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 6789149494732342476814) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548899) (lf 3359011) (lf 7674701296663068655630) (lf 548899)) (node (lf 29140078370853) (lf 125351037140997) (lf 1044926379995152422) (lf 29140078370853)) (node (lf 9224218816401005428890) (lf 1008918478797242420) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 1022405086678351898) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 10403045515) (lf 3440975) (lf 8560081965106489327636) (lf 10403045515)) (node (lf 3154485291) (lf 138550008184860) (lf 8117459212916736180292) (lf 3154485291)) (node (lf 1613893) (lf 1144026468021010490) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1130524465366270012) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3383707) (lf 7674728322658879438870) (lf 12013707411)) (node (lf 105015240155303) (lf 136353803845660) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893198019) (lf 1008923978100293710) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 6936669403027247153164) (lf 1663147) (lf 1663147))) (node (node (lf 12550627475) (lf 1026919677798285317) (lf 7010555469509138186272) (lf 12550627475)) (node (lf 101716973625493) (lf 1135033561478119468) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396576851988690042896) (lf 16913465568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16711876792) (lf 936825694615896076) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 6493929535256949604372) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 136354072666202) (lf 8560136023695180660784) (lf 6641602578041397330052)) (node (lf 139100905971885) (lf 1035951071677956148) (lf 139100905971885) (lf 139100905971885)) (node (lf 121510733373595) (lf 1022431475360464928) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 774698310208405636) (lf 3277145) (lf 7305766418486741418004) (lf 774698310208405636)) (node (lf 12550758539) (lf 918833285130780700) (lf 1044949469739335760) (lf 12550758539)) (node (lf 56630687948871) (lf 1008926175781404730) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 1022438075651555408) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980840614172431630340) (lf 119852807454725) (lf 6493992588950267789338) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 136354877718556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 139654889848910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 8117288045344570212364) (lf 1957999) (lf 1957999))) (node (node (lf 18143888187405) (lf 139650191630390) (lf 7010609512704666730528) (lf 18143888187405)) (node (lf 93696104730989123407855638) (lf 7896044228741662457902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 1022405085738827788) (lf 6107619411) (lf 6107619411)) (node (lf 17114808510) (lf 6493929531958414721038) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1630343) (lf 3522871) (lf 6051252713483388846100) (lf 1630343)) (node (lf 100617059360931) (lf 136354743484421) (lf 8560181059691454447664) (lf 100617059360931)) (node (lf 12819292335) (lf 1135019268497834038) (lf 12819292335) (lf 12819292335)) (node (lf 123160135155916) (lf 1022421580158320678) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 7600842263877932630150) (lf 3457381) (lf 6493947550754970746902) (lf 7600842263877932630150)) (node (lf 103915728511147) (lf 963872580610506780) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489704943750) (lf 138555109621818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 6936615359831718608908) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 118209782145171) (lf 17046757404) (lf 8117396139432208695322) (lf 118209782145171)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 139653278367828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909393) (lf 7674638245168773726220) (lf 909393) (lf 909393))) (node (node (lf 12819112091) (lf 138550948438074) (lf 891800693458386976) (lf 12819112091)) (node (lf 1515577) (lf 8486430111093989425198) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1044959917650018318) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 6051252710184853962766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3359043) (lf 7674584206371291693076) (lf 1646737)) (node (lf 7046766629) (lf 16913465479) (lf 7674737348549831868472) (lf 7046766629)) (node (lf 499745) (lf 1144034164334084150) (lf 499745) (lf 499745)) (node (lf 123709823778976) (lf 1022435874480783408) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 10805715085) (lf 3375473) (lf 6493992586751244533782) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 113255335444508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 1144034165810479180) (lf 14027399365) (lf 14027399365)) (node (lf 1007659) (lf 7674512144379207122956) (lf 1007659) (lf 1007659))) (node (node (lf 12416393367) (lf 139649519812613) (lf 990876586725834778) (lf 12416393367)) (node (lf 6863008549520194945170) (lf 1144026467081486380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405666967695) (lf 139654889914454) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056419) (lf 8117414146134136815628) (lf 2056419) (lf 2056419))) (node (node (lf 2214830097) (lf 139651668025420) (lf 6789194543922755797030) (lf 2214830097)) (node (lf 1531963) (lf 136354475655214) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 1022424877485293588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227927) (lf 7010555459613533536270) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 7969876223440722624526) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 16644087892) (lf 7305739412282139934768) (lf 88253503491431971867082756)) (node (lf 4094124077) (lf 8412643138097551884340) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962432152) (lf 1022421579353014298) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 13624369291) (lf 3211601) (lf 7674674278363839266836) (lf 13624369291)) (node (lf 3959808043) (lf 918829986595848220) (lf 936856480941473860) (lf 3959808043)) (node (lf 97926090784102505085681668) (lf 1135020368277913658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 124807321206846) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161207443) (lf 98959536390149) (lf 8560226081394077073430) (lf 14161207443)) (node (lf 131404458762415) (lf 136354072313884) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698504331) (lf 1008926177123582030) (lf 14698504331) (lf 14698504331)) (node (lf 893005) (lf 8117261023746805940236) (lf 893005) (lf 893005))) (node (node (lf 14698373275) (lf 138550545784884) (lf 7969786161343779700768) (lf 14698373275)) (node (lf 828761849185206420) (lf 6862999539014284247086) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573265) (lf 1135033565236215908) (lf 123709085573265) (lf 123709085573265)) (node (lf 1007675) (lf 8560280119092047478796) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3457327) (lf 8559964871516177481748) (lf 565253)) (node (lf 8412526040113757855876) (lf 139652607565914) (lf 8117423173124600873008) (lf 8412526040113757855876)) (node (lf 138551150149804) (lf 1117018063993864244) (lf 138551150149804) (lf 138551150149804)) (node (lf 9224362949183415074970) (lf 1022418281489170468) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 918828891648401540) (lf 3440987) (lf 8560145015501272629268) (lf 918828891648401540)) (node (lf 33538124898341) (lf 139650056749084) (lf 33538124898341) (lf 33538124898341)) (node (lf 98531217821735768226848774) (lf 1144034164602519610) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999238) (lf 114357464449104) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 98966046916740) (lf 125351036682245) (lf 6789194537325686030362) (lf 98966046916740)) (node (lf 401455) (lf 17047683100) (lf 401455) (lf 401455)) (node (lf 121509793849485) (lf 139652338729044) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 6789140486433576091660) (lf 7449927759) (lf 7449927759))) (node (node (lf 51129505521677) (lf 927843786880041018) (lf 7969840204539308245024) (lf 51129505521677)) (node (lf 101717107957911) (lf 8486340039101441851438) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7674521152677973508110) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598057) (lf 3359035) (lf 7010483405318030360596) (lf 598057)) (node (lf 6715398561535624495238) (lf 138553767010404) (lf 8560226095687728234544) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 1135020368009478198) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 138553499295948) (lf 828759095103651888) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 3288473615) (lf 3408231) (lf 8559982887014198624278) (lf 3288473615)) (node (lf 103915728511141) (lf 1035930175722176540) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286983) (lf 1008919579919499340) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129425608) (lf 7674485122781442850828) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1677910037) (lf 837764092583575557) (lf 8560136011600552755226) (lf 1677910037)) (node (lf 3691405331) (lf 1116992774689177644) (lf 3691405331) (lf 3691405331)) (node (lf 52232238784583) (lf 17047683156) (lf 52232238784583) (lf 52232238784583)) (node (lf 860241) (lf 6936804511016068513804) (lf 860241) (lf 860241))) (node (node (lf 10403111055) (lf 112155823800325) (lf 8560226086891635212320) (lf 10403111055)) (node (lf 11511025036863824265240) (lf 981880382318870574) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232775720983) (lf 1022405086275698708) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 7010483402019495477262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379454317793767374980) (lf 3342661) (lf 6936723450620822208532) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 17047715973) (lf 7674701321951836094524) (lf 11342766245)) (node (lf 401441) (lf 139653010604086) (lf 401441) (lf 401441)) (node (lf 827491) (lf 1044959919931719728) (lf 827491) (lf 827491))) (node (node (lf 14027071633) (lf 3506545) (lf 7010555464011580047382) (lf 14027071633)) (node (lf 34637904994343) (lf 1026933971449659420) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638077641) (lf 139653010784332) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 8559955859918876213260) (lf 1941731) (lf 1941731))) (node (node (lf 14563877013) (lf 1026916381478387758) (lf 6936714450018637217824) (lf 14563877013)) (node (lf 33538930286629) (lf 123156845723692) (lf 33538930286629) (lf 33538930286629)) (node (lf 936862535504150670) (lf 139653010899034) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859763) (lf 7969849200743446724620) (lf 1859763) (lf 1859763))) (node (node (lf 123156108083344) (lf 113258623828046) (lf 7674638259462424887334) (lf 123156108083344)) (node (lf 94905178115550791936065562) (lf 1144039661355434030) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603593) (lf 124804502634516) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 7969786151448175050766) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 8117459183229922230286) (lf 1335431)) (node (lf 99517145063587) (lf 17046757460) (lf 828759094768107568) (lf 99517145063587)) (node (lf 33539064438813) (lf 123157382594612) (lf 33539064438813) (lf 33539064438813)) (node (lf 52233044189211) (lf 1022407286104293408) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 42334217707533) (lf 3424597) (lf 7010609506107596963860) (lf 42334217707533)) (node (lf 11745468587) (lf 981880382318559260) (lf 8117504250012521594950) (lf 11745468587)) (node (lf 125907840344261) (lf 136351924781114) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044961022799544484) (lf 1022435875822960708) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1220629) (lf 102258473926661) (lf 6789122479731647971354) (lf 1220629)) (node (lf 131404458746023) (lf 126458870415388) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388872717) (lf 1035951073422786638) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 6125039685380314759180) (lf 7315497005) (lf 7315497005))) (node (node (lf 33537319477275) (lf 981884780365135877) (lf 6936804522011184791584) (lf 33537319477275)) (node (lf 31339772796967) (lf 6863008546213539004462) (lf 31339772796967) (lf 31339772796967)) (node (lf 8265082710607389065360) (lf 139654890029156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056379) (lf 6789068429939049660430) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3424565) (lf 6936669407425293664276) (lf 1613957)) (node (lf 56628540203047) (lf 126458870669414) (lf 7674728336952530599984) (lf 56628540203047)) (node (lf 4228309039) (lf 139654621200436) (lf 4228309039) (lf 4228309039)) (node (lf 51133398294557) (lf 1130512369127571492) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 81605370723237347941498886) (lf 3162463) (lf 891794096388620308) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 100061195714588) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211393151171) (lf 139653010636858) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071983720075411622) (lf 1044959922884509788) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10256777027746147745798) (lf 126452897726492) (lf 7305703371390492999706) (lf 10256777027746147745798)) (node (lf 97318524526737) (lf 7600842279266732589100) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510062301325) (lf 138553095569492) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 6789149493632830849036) (lf 16040911055) (lf 16040911055))) (node (node (lf 51131384569877) (lf 981886979388424197) (lf 7305766425083811184672) (lf 51131384569877)) (node (lf 105015642841255) (lf 918829987132964910) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 1022424876948422668) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 6493947546356924235790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3506491) (lf 8117288049742616723476) (lf 1384583)) (node (lf 8486322024707295297670) (lf 138553900974085) (lf 1044931877553291312) (lf 8486322024707295297670)) (node (lf 4228259873) (lf 138550679601206) (lf 4228259873) (lf 4228259873)) (node (lf 192420910907470) (lf 855780692867924016) (lf 192420910907470) (lf 192420910907470))) (node (node (lf 5435957261) (lf 3539303) (lf 6789122477532624715798) (lf 5435957261)) (node (lf 130304007577741) (lf 112155823800348) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 123158993207372) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129196200) (lf 5682263784414951669772) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2214797333) (lf 123156846125100) (lf 882790195668746266) (lf 2214797333)) (node (lf 12550840499) (lf 8486340038001930223660) (lf 12550840499) (lf 12550840499)) (node (lf 52232104501263) (lf 1144034166481567830) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577299093589848621104) (lf 7969822179145682452492) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 855771900466610318) (lf 123158993608780) (lf 6789194542823244169252) (lf 855771900466610318)) (node (lf 136901614280873) (lf 1008923975952810030) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511432038939215151174) (lf 1022413882368851988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 8560009904213916385294) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2885787659) (lf 3260743) (lf 6936768486617095995412) (lf 2885787659)) (node (lf 11879653541) (lf 810742494416699420) (lf 8117504244514963456060) (lf 11879653541)) (node (lf 97322144410151951708749891) (lf 1144040761403949110) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195))) (node (node (lf 1812111379) (lf 3473779) (lf 8117360108436166410262) (lf 1812111379)) (node (lf 34637770711055) (lf 139651801792540) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107537483) (lf 1144040762880344140) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 7231799293808627335180) (lf 1958115) (lf 1958115))) (node (node (lf 7969822190145161576596) (lf 138550143148078) (lf 8560027928508030550048) (lf 7969822190145161576596)) (node (lf 93091568025198314593337380) (lf 1144034163662995500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071970524325265550) (lf 1135033564565127258) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852564533) (lf 8117450174931155845132) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476967587) (lf 138552290164741) (lf 6936804525309719674918) (lf 11476967587)) (node (lf 105016045559963) (lf 139654889586734) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549287205854838808) (lf 792716006044074006) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3440925) (lf 6936804512115580141582) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548875) (lf 3244321) (lf 7674692289463813898254) (lf 548875)) (node (lf 8338730055520019054755) (lf 117653516222471) (lf 8117414160427787976742) (lf 8338730055520019054755)) (node (lf 9224227824150620029098) (lf 1135009372758818868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 1022425977131155478) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 10403029131) (lf 3457357) (lf 7969786154746709934100) (lf 10403029131)) (node (lf 15637881001) (lf 1026915279751708700) (lf 891817186132803646) (lf 15637881001)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 1022431477239513148) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 7674692293861860409366) (lf 82814444134824463330082835)) (node (lf 91277957943849737030778894) (lf 16912121884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980291) (lf 1026933971449708622) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 5903651734897633214476) (lf 1859755) (lf 1859755))) (node (node (lf 50031738707979) (lf 98961684070405) (lf 7674593220167616217120) (lf 50031738707979)) (node (lf 103915996995749) (lf 8486529189186280128556) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465169) (lf 136354878718054) (lf 5436465169) (lf 5436465169)) (node (lf 136904835801273) (lf 891789698342109196) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335443) (lf 3440941) (lf 972855591146553358) (lf 1335443)) (node (lf 125905692598437) (lf 1026940568519524357) (lf 7674692308155511570480) (lf 125905692598437)) (node (lf 103916399665325) (lf 1144031965176578100) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825607806998102042) (lf 1022420480244023328) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81000834017453136398098436) (lf 3473751) (lf 8117414150532183326740) (lf 81000834017453136398098436)) (node (lf 12550791339) (lf 138550142418972) (lf 972891875030270032) (lf 12550791339)) (node (lf 1026932878649892996) (lf 1117010367815008314) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 124807858077766) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46732801187861) (lf 5637373957) (lf 8117288053041151606810) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 136354743484444) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 1117019165250338894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 7231844329804901122060) (lf 16980484269) (lf 16980484269))) (node (node (lf 33537051025421) (lf 138550679355397) (lf 8117396142730743578656) (lf 33537051025421)) (node (lf 65425170161703) (lf 7527109347266800336942) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 666609717308719116) (lf 1728595) (lf 1728595)) (node (lf 1139548160517701820) (lf 8117234003248553295886) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1171591) (lf 3408183) (lf 8117261028144852451348) (lf 1171591)) (node (lf 100617059377319) (lf 17047486599) (lf 7969885249331675054128) (lf 100617059377319)) (node (lf 12819325103) (lf 1144016572147777590) (lf 12819325103) (lf 12819325103)) (node (lf 139103053766861) (lf 1022413883576811558) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 13892706443) (lf 3514795) (lf 8560280123490093989908) (lf 13892706443)) (node (lf 90673421238059478307651596) (lf 918836583665713180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486430125394151096454) (lf 1117019163908161594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258185) (lf 6124958620587021942796) (lf 7047258185) (lf 7047258185))) (node (node (lf 14429659287) (lf 16912539676) (lf 8560081968405024210970) (lf 14429659287)) (node (lf 97318457376912) (lf 1135002775152082988) (lf 97318457376912) (lf 97318457376912)) (node (lf 8117504253868195217548) (lf 16913268820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712428351662) (lf 7010555458514021908492) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 85837127663781805736230924) (lf 136351924568069) (lf 7674728328156437577760) (lf 85837127663781805736230924)) (node (lf 828762948696850582) (lf 1135019267960963118) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 102762974708232082422267924) (lf 1022425976594284558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260681) (lf 7674539167076483022862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3440961) (lf 6936714443421567451156) (lf 1646725)) (node (lf 7046766631) (lf 139653412872294) (lf 7674701319752812838968) (lf 7046766631)) (node (lf 499769) (lf 1008926175512969270) (lf 499769) (lf 499769)) (node (lf 123709823844560) (lf 936845486160740400) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10805715087) (lf 3506539) (lf 7969714098252183502870) (lf 10805715087)) (node (lf 8707709976289488486564) (lf 136353132675100) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399367) (lf 1144031966787190860) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 6936642381429482881036) (lf 909355) (lf 909355))) (node (node (lf 5973155865) (lf 136350985658412) (lf 8117504225823265783834) (lf 5973155865)) (node (lf 12282388627) (lf 7896125292435443646508) (lf 12282388627) (lf 12282388627)) (node (lf 114912858300559) (lf 1144039664039788630) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 7231970430594467725324) (lf 811059) (lf 811059))) (node (node (lf 104463940632718) (lf 138552155930629) (lf 8560081973902582349860) (lf 104463940632718)) (node (lf 9150418326558640242840) (lf 1135026964542472238) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 118211661586583) (lf 1022420479438716948) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 7305658328797149446158) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424547) (lf 855762000834707470) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 126450682986501) (lf 6936804530807277813808) (lf 55528357437477)) (node (lf 9224227823600260169882) (lf 1144026467618357300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 1022408385213284378) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 11476787339) (lf 3457359) (lf 6936804515414115024916) (lf 11476787339)) (node (lf 3020251171) (lf 139649519812636) (lf 891820484667686980) (lf 3020251171)) (node (lf 46734412128323) (lf 1008919578711539770) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280612) (lf 1044959920737026108) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 16912539653) (lf 8117450180428713984022) (lf 14161191059)) (node (lf 97318524477583) (lf 138552827101212) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698537163) (lf 8412679181188222074958) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023323630321834) (lf 7010456379322219577356) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698111123) (lf 1035926877187244037) (lf 7231916398394055458848) (lf 14698111123)) (node (lf 103915996881045) (lf 1144040760732860460) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573325) (lf 17047683296) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904768684216) (lf 8560226075896518934540) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 106501) (lf 3359023) (lf 6789077440436839301140) (lf 106501)) (node (lf 8412490009117514285188) (lf 138553095569413) (lf 7305766433879904206896) (lf 8412490009117514285188)) (node (lf 103916332548268) (lf 136354475704372) (lf 103916332548268) (lf 103916332548268)) (node (lf 1126020867820241098) (lf 1022435873407041568) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 918813498284261508) (lf 3342681) (lf 7674701299961603538964) (lf 918813498284261508)) (node (lf 6862972516324592599178) (lf 123157382332444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98530627489893313900199942) (lf 8486484160886587736122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 1130524466708447312) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 810731505810817156) (lf 119855827861532) (lf 6789149501329412243482) (lf 810731505810817156)) (node (lf 1450033) (lf 138553900974108) (lf 1450033) (lf 1450033)) (node (lf 121510062301387) (lf 981902372551442516) (lf 121510062301387) (lf 121510062301387)) (node (lf 909415) (lf 720652912501719052) (lf 909415) (lf 909415))) (node (node (lf 33537319477269) (lf 139650191646774) (lf 7231970441589584003104) (lf 33537319477269)) (node (lf 93696104730988573316399126) (lf 8043618181331607306286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698602707) (lf 1022407284762116108) (lf 14698602707) (lf 14698602707)) (node (lf 140204511707326) (lf 6936651389728249266190) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 204817) (lf 3178809) (lf 6493974571253223391252) (lf 204817)) (node (lf 127005338427555) (lf 136354743754852) (lf 7969930285327948841008) (lf 127005338427555)) (node (lf 140200551833775) (lf 1144026467752575030) (lf 140200551833775) (lf 140200551833775)) (node (lf 138553499295962) (lf 1022424878693253158) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 1187857) (lf 3506533) (lf 6936669408524805292054) (lf 1187857)) (node (lf 97318390292621) (lf 981886979388424220) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 139654621249594) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 7010402336126691033100) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14429905047) (lf 783720902088310828) (lf 7674692296060883664922) (lf 14429905047)) (node (lf 3959857203) (lf 1144013272941756460) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898083468) (lf 136354877718612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 8117360102938608271372) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805764239) (lf 138550948454458) (lf 8560181050895361425440) (lf 10805764239)) (node (lf 3825655861) (lf 1117005968963125294) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 1022399588717477908) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244301) (lf 6493974567954688507918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384601) (lf 3490115) (lf 8117306064141126238228) (lf 1384601)) (node (lf 3825606697) (lf 17047683077) (lf 8117504242315940200504) (lf 3825606697)) (node (lf 3825606689) (lf 1035951071812173878) (lf 3825606689) (lf 3825606689)) (node (lf 123709555343520) (lf 990888681689284656) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 11879456909) (lf 3441009) (lf 7305658333195195957270) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 963883575726948380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564270277) (lf 1035951073288568908) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 7969660049559096819724) (lf 614443) (lf 614443))) (node (node (lf 14563877015) (lf 139649520541740) (lf 6125057710773940551712) (lf 14563877015)) (node (lf 1482805) (lf 1008919577772015660) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 1035951074228093018) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056403) (lf 846753702068322316) (lf 2056403) (lf 2056403))) (node (node (lf 1297054836503805968) (lf 139651667558407) (lf 7010555472807673069606) (lf 1297054836503805968)) (node (lf 94905178124558541550665770) (lf 138553498910766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 118761685827734) (lf 1022425976996937748) (lf 118761685827734) (lf 118761685827734)) (node (lf 3277079) (lf 7231916388498450808846) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 8117450176030667472910) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 16912121861) (lf 7674674293757002055728) (lf 88255274378863047984037892)) (node (lf 4094124061) (lf 1117005969365778484) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843141784) (lf 1022435873004388378) (lf 9150593986187843141784) (lf 9150593986187843141784))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7969822183543728963604) (lf 7453250302387237781643)) (node (lf 3154468875) (lf 927837185984806940) (lf 8560226106682844512324) (lf 3154468875)) (node (lf 97926681079912863791333380) (lf 1144027567532654650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070778040516) (lf 1044959920871243838) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 12013756563) (lf 98964972404764) (lf 6051252716781923729434) (lf 12013756563)) (node (lf 131403519221903) (lf 138553095569436) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043708269824413548682) (lf 1117012568180473934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892973) (lf 693631314737446924) (lf 892973) (lf 892973))) (node (node (lf 981886983751221386) (lf 139650056749061) (lf 8117360113933724549152) (lf 981886983751221386)) (node (lf 846776247694688404) (lf 1008905284254859310) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085556937) (lf 1144040764490956900) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072827) (lf 5903624714399380570126) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155205) (lf 3522863) (lf 5903651739295679725588) (lf 1155205)) (node (lf 1368103) (lf 125359359041636) (lf 855780692532379696) (lf 1368103)) (node (lf 1564735) (lf 1144039661758087220) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 1022420480512458788) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 1171471) (lf 3473755) (lf 7305793440084505690132) (lf 1171471)) (node (lf 24741897609229) (lf 837769590141796380) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393167559) (lf 1035951072080609338) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166999206) (lf 1044959922079203408) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 98966248267908) (lf 125353251864604) (lf 6936768489915630878746) (lf 98966248267908)) (node (lf 401453) (lf 17047715868) (lf 401453) (lf 401453)) (node (lf 121510062301381) (lf 123159932780628) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 7231862344203410636812) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384602653) (lf 102260219002885) (lf 8117414157129253093408) (lf 51131384602653)) (node (lf 105015777091751) (lf 1116994973846683694) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 792710508485935116) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 7969669057857863204878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869320014184452) (lf 3391803) (lf 7305631310497920057364) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 139653278367749) (lf 972874282844225584) (lf 8486285992611741450374)) (node (lf 4228325425) (lf 981884780365381686) (lf 4228325425) (lf 4228325425)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5435957263) (lf 3424615) (lf 6051252714582900473878) (lf 5435957263)) (node (lf 97318390243469) (lf 136351924568092) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 1117005970976391244) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129425576) (lf 7969633027961332547596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2214797335) (lf 918828887084204037) (lf 7674701303260138422298) (lf 2214797335)) (node (lf 3959840803) (lf 1144014372453400620) (lf 3959840803) (lf 3959840803)) (node (lf 44535523106831) (lf 17047715924) (lf 44535523106831) (lf 44535523106831)) (node (lf 860209) (lf 7231952416195958210572) (lf 860209) (lf 860209))) (node (node (lf 12819062935) (lf 112159112200268) (lf 990879885260718112) (lf 12819062935)) (node (lf 136901614297269) (lf 123156979941422) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106488855) (lf 1022407285298987028) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7305631307199385174030) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3162439) (lf 7010510426915794632724) (lf 1138699)) (node (lf 11879653543) (lf 17047715847) (lf 7674728343549600366652) (lf 11879653543)) (node (lf 11806195463340117327904) (lf 1135032462637563958) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 843875) (lf 1130531061630828592) (lf 843875) (lf 843875))) (node (node (lf 14027202705) (lf 3359091) (lf 7231916392896497319958) (lf 14027202705)) (node (lf 26941189316623) (lf 1035941170838618140) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 1144039663368699980) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 5903633720499123699724) (lf 2056429) (lf 2056429))) (node (node (lf 12416458905) (lf 136351119876142) (lf 7305649331493499338784) (lf 12416458905)) (node (lf 33538930286613) (lf 139649520140332) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 1117018066544001114) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1728691) (lf 8117423153333391573004) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 963883575726948357) (lf 7969786164642314584102) (lf 2617548835)) (node (lf 94905178124557991190806554) (lf 1135033561612337198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549287205854937160) (lf 1044959918052671508) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3244315) (lf 8117360104038119899150) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 8560181040999756775438) (lf 1597575)) (node (lf 99517413499043) (lf 981902372551442437) (lf 8560118009296671146032) (lf 99517413499043)) (node (lf 4094074925) (lf 1026919677798547508) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 1022408385615937568) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 42334217805837) (lf 3473749) (lf 7231970434992514236436) (lf 42334217805837)) (node (lf 11611234467) (lf 123156979630108) (lf 8560226107782356140102) (lf 11611234467)) (node (lf 918844288368394372) (lf 138550948036666) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1062975421309026468) (lf 124807723860036) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 46731190509587) (lf 102263641554972) (lf 6936696432321592819738) (lf 46731190509587)) (node (lf 131403384938639) (lf 16644833308) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132727140365) (lf 136354475917390) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 6493974566855176880140) (lf 16980484325) (lf 16980484325))) (node (node (lf 51129505521691) (lf 123157517213750) (lf 7231952427191074488352) (lf 51129505521691)) (node (lf 34638441930775) (lf 1008906383766503470) (lf 34638441930775) (lf 34638441930775)) (node (lf 941365585509941392) (lf 138555109982310) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104127525053) (lf 6936642382528994508814) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 122887) (lf 3473717) (lf 7010456383720266088468) (lf 122887)) (node (lf 88858040197222780681601030) (lf 16913268741) (lf 8117450194722365145136) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 139654889635892) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398229021) (lf 1022431475628900388) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 9731956875) (lf 3244383) (lf 8117504222524730900500) (lf 9731956875)) (node (lf 33538124849165) (lf 123157516566556) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007486173379) (lf 8486529196882861523002) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 127558583386206) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 16643227653) (lf 7674638252865355120666) (lf 84023517546404981246148614)) (node (lf 797232803100295312) (lf 8043564137036567134252) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306960629957) (lf 139652607197268) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 6936723446222775697420) (lf 16040911023) (lf 16040911023))) (node (node (lf 51131384569869) (lf 981886982408585274) (lf 7674701306558673305632) (lf 51131384569869)) (node (lf 105015642841239) (lf 7896125293534955274286) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995510293) (lf 1022431474018287628) (lf 51132995510293) (lf 51132995510293)) (node (lf 3383707) (lf 6936669404126758780942) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3522875) (lf 720657310548230164) (lf 1646727)) (node (lf 1384489) (lf 138553901228134) (lf 7010609525898806263864) (lf 1384489)) (node (lf 516145) (lf 139650191228982) (lf 516145) (lf 516145)) (node (lf 123709890961617) (lf 1022421580829409328) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288604689) (lf 3359083) (lf 6936696430122569564182) (lf 3288604689)) (node (lf 103915460010125) (lf 963882476215304220) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973352521) (lf 136353132740684) (lf 5973352521) (lf 5973352521)) (node (lf 1117020815994978472) (lf 5903624713299868942348) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3825410069) (lf 1026915279751708677) (lf 8560172040397571784730) (lf 3825410069)) (node (lf 12148170915) (lf 1116994973712465964) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465414) (lf 1035951073959657558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007733) (lf 8117396131735627300876) (lf 1007733) (lf 1007733))) (node (node (lf 87971266216078) (lf 1026932871938015237) (lf 6936768495413189017636) (lf 87971266216078)) (node (lf 136901614280857) (lf 1135024765519183918) (lf 136901614280857) (lf 136901614280857)) (node (lf 103367511432038389123694614) (lf 792714906532446228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3424531) (lf 7305649321597894688782) (lf 3424531) (lf 3424531)))) (node (node (node (lf 5033271307) (lf 3342663) (lf 7010555462912068419604) (lf 5033271307)) (node (lf 12416524453) (lf 819749693805658140) (lf 936852082894962748) (lf 12416524453)) (node (lf 13356277955) (lf 138555109589046) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1044959920468590648) (lf 1892579) (lf 1892579))) (node (node (lf 1812127763) (lf 3506547) (lf 792716004097916950) (lf 1812127763)) (node (lf 91276186993368266130636814) (lf 117653516222492) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107553867) (lf 139654621397068) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 7305586270103599759372) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 139649654759470) (lf 6494001599448057430048) (lf 1269787)) (node (lf 93091568025198314593337364) (lf 1035951071141085228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1144040763819868250) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 882782499087351820) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013838499) (lf 138552290615374) (lf 7969822193439333613606) (lf 12013838499)) (node (lf 103916399648923) (lf 1008906384169156660) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549287205720621080) (lf 1022418280549646358) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3490077) (lf 7305739393590442262542) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p35497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a2a12c1a11c19508e01c803b25b14d4e88d904f03423c7a960c29526a5470e14a92c0a25f44bc8398199230142d6166870e911f23cc4474f79a16a3de40d691c2a843507c79181a1223d507e0cc81ad1e194fde2de93f6a83b17843bc54138426504aa0dc36d0ef150663309338a82f4ed4a0748cd919a23cc41f5415852210549a954138efa19d438d8331051a107c34782c52823232c4828826a81f0d341e783aaa81b20d442d52eda5da1daaa05c039007650261ad9408905f2434417540987ae0e529fad3f500ad501e0308065067d50163018788a80723cc46647c592061f1402b480b913207bc430880aa7a3015c9e88214a80305b403a53ff8bca07929ecd3d927ae1e329fec8a90fd3241c3f453fb8c1a01d29ebc17727ad23e648588f90ed54f8e0f793e30fd94fde9fb812b27f322ac3f0c9090fc14fde26d85fea7eb4f743e153f3808e01342be53f181f604f29f7cd230cae358a99bcd7319e618ec6a347cda66e1f329f6c4c90af94fae21d8bfca7d310e46414849920a21229f3c77d11f7241447d876a9077242c41d53e590061f5648387d4a7c7240c40353e191b2216a9efc43f1905225644a93dd92121f329edc14f078d4f660bc93d781e601d29eac4f30f114f4e0bd878a94731f3448487ea946f28dc51c8074a7a3204c3e153cf90ae211a9e6c38926794f2e2ff87c780ae1f1c45653c9808e0cb29e3c03f005e01e406880b904324f163ec88159206205252dca5914b601d29e1c0eb00e94f060bd8074a77f1dbc30185eaa77b0fcc42f8626a77716bc24384c490bf217c43588ba8f571e6439d87aa914b24144524891918e22429dcc0f700e94bde3ca81830c7e4bda9dbc86b10bd4ed642588d991e623629d9c33106050afe33a88c911021a4c15f852ca6a71e5421c9352a76303dc2d293af80e60d229d6c79d0f454d6e33b935aa7571c143b98634a75312b435353a7833e06c481f53a585060faa9d1c5050a894e862788074a73f1e743d247f5920e1fd29cec7c700ad4e6e0a280748f7f1efc41148e591ca1bc29ccc6450f494dfe3ce877706d20dac9bf8636a72f16d4016539586c64d9a9aac0cb0af111263ce844926a922c648688b0a6ab1d0c3d746138f3a0d8c9aa460f8f3a0d8c2218408868b183c038861286830d140358340a72730f49c8c79d08961eb29b2c79d26c94e3e0a783caa71b1444286802c8d5719dc355538b8cfe1cf426186bca71314149b853878f3a1ea2227c44f0f554e1613d82750d314e0e33f868304ad237e3df88df0de12386378830111c2242c41848b99112231c41547bb8f7622e2459c90b11654e0628a937f8a2600b29bec50b0a0e00b29bdc0950912046401653798d821aa29bbc6810d0600b2443c8f3110d4b3e32492cea6eb1c5c2c084fb013e14a29b9c18d032200b29b8c72926354dbe2d5863b0c414db633e871f0d314dae06582a7088e0ca29b4c2a706514d9e0a783c4a6cb065495c48378eee17c23dec7bd106d4d8e23183aaa6c320cc46bc90511ad4d7e14a8300a6bb0a34199830087cb0f94378535b895a1aaa9acc0ef068d4d5e37888b711e623929aac443080d4d4e1a983eea6a30a541a983f6a69f16a42ee534d8b5e4d2e0a785f0a693188429488b1121a22029a3c75b0eaa49729a2c295066a0c0241ac8f310694d0e12a873f04b14d0602582550e7e4bfa3e3c8eb0f8d4cfe23f84c6a67b00ec13a81fb04614cee1dc83e0a67303cc0fa40ad806e0b6405653379212201299ac5af0c610436087810d0ef14cce1ae8406a6630d6c1e2532f89ce15a42cf532d8eee17a2995d32b231209cc8cd532b84de09c48d55329807205cc03a532783f608ba992c04d090a141426253238cfa1a0425051c5a38a134c26891c6a38b472c26c91c4a6431c8436c531fa63e473c26891c8a63f135c26e91c4a63b13942738544a6371e74150870ea6331cf498bc5050e1d4c4614e9310a62b012c13c8074825f042c0975313821605cc09753118e7e0c9a987c04d09d601d28eac7570eb64752986c2d906914c2e3cc8778a6130b7c9805307872e0f82982c38907c14c0e98080af0e520b9a980c0370159204e4848812a5ff09d402581fb04b14bf618692fb809609dc12d4877920e21da97cc59700e94bde1fa87690c494bd610984250f714bce3cb871f0f454bc627a8074a5df1efc42a88f707de1bac3b552ed91f6241442c52eb821204d2963c79b258d1ee632084930ef6027c33a869311961ee4961c827110a4b0c377852aa5d301a430852e791121bc43dd88e6a5cb1d142be52e3831e064c01652bb8b5e1e6c95d86370a26131a970c90d10a916860ea83ca8b37166c03685a0a5bf053c0f352dd89f614a2959d2b30c6d49d625e802ca4e749cc7b2851d24e94b0e38e92c2a57f19d43be871b257d4b6e0a785eaa5b30d741cb52d783c20c4c0ef52d58cfa1a5a969c7ed12061f62968c797259f1c943d348698f7a21a2966c4ef0f114b2e24d802ca5931e6c2d792c78a1e18ba962c79b2575215e4858856a587027c16452c1869e0fba95fc2130d254af627886dc91271f544838892a577143c95cc5af0c6d0f9648588e087c70f9403783e2a56f0d8c1b48258a56b108c04f81c2a56716d42db802ca56319fc39f82530d794abe034806f06911b5e14a829116891b5636a80730dad) (ReplayFast.packedGroup 6 0x229445a548782e604caa42c2a7080d520e32292c8a6931c649a4536f8c764dbc47154818b1e51fe324866ca8fb08ac1c8413f827e1fa43da547b8c121e32a3cc7250f4151de37c87a0a8eb163c2828572a8e71d0ca3354718d1a51be2e0946d9142233aa35c64d0f41512e39286470f41510e44788b6a83f1c943d153f18da61e2a9f6c6430c5d4f5e3809466a77b0a1436c53a98b564e6627f8620a6df170444e88b4a6a316bc317534989261a3299dc2850db9223644688a50bb94c3614688ca8aeb1c042ba530588fe1322981c3e511a94bde3a09466a5771ec43da48e389fa238a959c79527790afe38d82bea3871e4c9a44f158cfa512a486c05b2885242e00c93ec921313f497b49078f364aca482c03726051a5e33e869692071e049d449018f364e6247fc04d25751ee638e87b8889f1e6422748fd83623c5247bc1af283d23ce3ca91c291e301049f848eb85064f5a474c16d2675239e399935c91cb10fc9a848e38f264dba469c27f2609231e077930c87e71e541f9468d8cea1a32094c03102511a9e33b86a6842f00cc10b42198066086210ac0330429125e01a8496892b00d424a4499806a1262052c02f0149028601780a0814700bc05140a7805e029a09fc041027d04f6020813c828301040a0413b808204ea096c031025902e601f80b8817b00fc05e40bb807e02ea11fc043047d086e019821a8483010c120412b806204aa258c045096112ce02284b2895f011425744b5808a12d2354c6770d51209648588249107242c441480f921a203a3e4c90d0f911f0e48687c291472434469487d921a228a422c90d1089003e475800e903f23ac40f481791d6205a3e8c8eb0fa11f6e47587da90f723ac43e47b392061eca439c90310e52076481881c8fdb240c3f647e392061f8a435c90310f52136435884c908721ac421482d90d620b2400c86b100111f6463847c9143231c4504889918e22223ffc8c70ffd232e47988e4918b23cc47841f9920a07e2083c905020d20f6482883c913b241444e48c3920a232a430c861118921d64308874915f2184457489990c2226243fc86110fd208646188209033230c40c4871921221c23d8c9070f6122f648388bc9037241c40d476b92021daa437c8ff0ed521b647e876a901f23dc3b546f191d21bc2406c8e70de11f7e47186f088fb21bc23e47c990da11f20fcc80f03f11f0e40681f8820f1f7c08340578f92015a3e0c7c300ad1ed63e08056801f1ed400747b78f6e003a3d9c7b3001d4de6397867726f10fbe3ca83ee87ef1e541fb43f18f2a0fc21fac79507e9189e3c986268c431e4c31046238f26188a312c7930c491a3e33a868e8d2319d434846938cea1a4a97ac71d25e951660269458a8771a04a1d53bb809a4eea9a0c27526814d0e0259342815b03bc05653858cfa4e1299fc04d267d4dae3a2936aa59f1e5c96752b98f364ae299ac79b26694cce3ce9332a64f09d4993531380724c4a097c039025d51a6043930884ab012c12a42578096095a12cc04b04b10976025825c8993013426444cd809a1332263c04d098d131602684c48997013426547ad8f321eb23d7c7990f5d096e025825a845f00ec11752b780964ada319c79b0c6518c63cd8630881f1e7420746378f3618da317c79b0c5d18d63cd8634a5a3191c96847a58f2e1e92059c037016502be01b80ae840f1a0c103448b8d02122a09ac039026904c601c8130819b011c06646bd8cfe1af2975c03925d505460248150816300dc05840b5806e02d2099c039026504de01c81368d3319f434c469d8cfa1a7235dc67f0d751ae633f86b88d6f19fc35b46b58cfe1ad2116c03b045908d601d8234846300ec1184233807608ca250c03d0941127e01e849e894b00f425244a3807a128a253c03d094d101e3ce840688131e74204440b8f3a102a206c79d08191a6e33e869a8d3f19f434f47a78f2e1e9a3d1c7970f451e863cb87a0a7571e6c9d5538380964e0a991c03d26451ea637b86f30f511ec63d8800ea8cf1e643d4409181221c3aa32c335066e2d1aa31c33517f151862648681090e1de2a2fc707055a0aac3bc945d8b6216cc01653f782c200d49fb545ba8b64674238918aa8b711cc23a920ea8b3121426354578cfa1a643c5827f286d5156202870ea8a71c6c10982c4a8a30d8c221938ea89f1e4c6c15441a882513602685eea8971a0c383823105d151262399196a88f11c423a91a8a37b074c33743db87b646f234bd2cd0d2d511623984751e86066c89a5443828e1824a2153ed804a14449f654418bde51042f554438bde17ac2739441890e131a7bbcf77216206b48e0543f8a22031c04b543d82f207d2a1dc4e909de122a9fdc60b27f533aea198ae919c218f46754f15833206b478a543982de05b43c654378f121e2c0bd83e0a513183433752878c1217ba8dec3d900e9415e82b81b1036a3bca82bd0c5035a3e4a7cbd0591f2e155c82b50c19e4a41540dd91c0a15b3e848578557215942f68608fa90aae42f2807d00f2512155c9434fd5a37a3f542ab91bea86b012402583ca9f733ee476281a11f2d3f2e7e58fa903423b6aa19d4330c8218fc69e5433960e18ec58b543187b605141e2542f9f9e11c47e848558cee1cdc3c1823d0d511efe3df8854a85b178c3c6542ba6c20c02a14c3cd0f15509e41f882991e6)) (q (ReplayFast.packedGroup 6 0x180c3c6474d8e2a1044a968a7b066e0b2c28e875c8d1b52bc54a8715056a1e8ca578a952c0e191454e84fd153216ac31c87970fbe1a3455082bf0c4222dc443874c857f0afc54d860324462aa2a49c1f32925582630187890f1a0a1c2f592db28720f82a67d4cd093e11fc2f452238f121b2c368878d050e19f497b87ad288250e41dc88e911a60e0ca67869e857f195c15f468d8ebe1a34360960915451f7e27e88cf11121d362918581057f2a5c97b8aa88573500c45b42b5953252bc54a871f1542124c3938a7b2c0e1e7c3888645153a13f43c986390ebe4b341a0867524460ae4349868d056a1d243aa88df057d0ae646788c31112148c295874d05721f7a911d2230eae1d6cb06c68d0a46582e44488ceac13532c55452cd894e13c496656078f421bcca338aa8ac0b0a0411a560389e2129a3afc75f15421dec54c475f954e1d7c54a94af153d1d7e553871f153e1c5497987a115321044322877f153a2a4427e8429085a2a4c53d829115521d7c39694668ebf1d943b0875f1196216ca8083eeac031b2c3c755ff879a17cc3c655fd8f3257ee1ad877891eb222447a55f985220fbaafbc1fb04a94e8e2c793a2abeb0d7496c839102e604c2af9c6c10d1957c61eb9330a9fb1c8ca7e55078f3a541aa53c6cf294e1af2af7c45102a157b62cd85a501d615f20a1c0270042050caaf55d9821a5762af5c379042957a60a895e7822a044c3bc55b98a0a1d14adc55e590fe1f72af1c5bd01f604b2af0c6f30e0215222a7c6bd0db1151e2a786f90a8d577e2a185350e1d202e070880b0b1957761af836507c1576e1b482ab081957660b88130abaf1c8c34c43e782da09e41dd83e6a62f128c24f8721262d57563f4813aaba700bc06e87b4aba31ab42b884c6ab9f1bec386854aab9b13d42d2559b871a04ca990c4f72b3515ee27586b126424c5c26345758aea15ea43ac43b087a311a3e9c49510ea1f4aae5c4f509e601cc03895c98f120fa2ae3c0f70b49571607885a2aa6f01bca9b40098276002411f559181025644ab455c382ee07d2ae0c347050656fe1428790ab7b07343d655bb8de61c042a555b98e525432adbc1790c2d56d6039806b0b4556ce3608496ab6303cc1a3806f03e956be076943cab5b03dc2d195ab80e60d1aad4c35b078520de0a78837271d569e39f82530d6d569639387a6ab4715ac0664117822e021c1ff8196ab43045c3bc412b81f604aaacfc1ff0461567609480030141566e3c386dcab331ac436c55978b9a1842acac10b02610ed61da8778ab271a5425155918fae0292ac7c7db1181563604380ae8fcf20643f3558b88fe4c1436584a2ab1301e405d80a30faf4f743eb558780d2167aaa4c1292a9204f2ac2c47f0be102f603c80bcab0703fc0c5813d0fda1fda3e5c07b0142062c3fa87caab03022407880aeaaff143c31b5275a8ba557c2f4814b24e9551e9c69546aafb09fc117557b869a0f3c1be53a1807a4e82abcc695094d55de0658454aaeb16bc2f555738b721de2ab8c5ad0b5234f2ab7c417156955b63c98d80aad703540699192aad3020405d556781c2035c7e75565806200d40199068aac716b42d48d3eaac30ee40b683e8aabf51742f5555d8eee17aaaadc29506054c162729304aab307dc10a55578826107c2108a80867f0c4c074833eaaab1afc3c8551d8f3a5472aa9c175026d54d61b19534aaa30dac206554f81da02d2aa6c73d04a21af2aa5c1292a931f843f555478e7a1c3aaa2c42906ba1e8c37d840caa871dfc1e7834d2a83049c1bf54f7869a53daa9fc3791e4154f6136939caa4b0d8c22295252a4d542e38c950aaa771f443f25539869e104c1f8553780d20d1aa9ac441054e103aa99c4fd0a5554c609385c8aa5f22c43fd552d8e4e10ac3d1552b84a60f2a1d6c3cf069a0eb2a94c3d72a2d549e22287aeaa4b1c0c2075523852a4acaa90c41108ed547e39387a2aa3b0d8c3bc551b8e7a130c35a551984261df4347551786b60e4aa76d4ed0f45113e3a1844eaa2b0d9412b551387ae1e32a88c35b07ae0e42a87c29d0651543614e870eaa17124c349550984560e5aa83c35d28be4ccaa82c3ff0ef1540e28294d18e7a5342a80c4370f5953fe042802ca9fb08ac34c54fb847a0c02a7cc783047a21549dad3b5075553de33b878311f54c3639c930ca9eb14fc38754f386a60fc2a78c0ed0a9153be13c825aa9db1bcc3d754eb80d21692a74c35d07250b86170870ea9cf08aca72c7230d3d538e39084a2a9c30d3c1fa54df882a537614883f2a9b71d1438754d986ba1de2a6bc2a1266553560bb8074a7db14249f654d38b1e190c33654d1898615caa67c779299b120c24f54cb8e76519aa64c77f11f5531e4358896a98b1e2435a85f309521772a61c6bf0f115306011836ca97f1b2ca5ec6b50d761bcc39f94b7a70a52dc12a54bb8e7e1ad2a5cc1ff045952de0fd8698a96b11fc26254b38926170429194b1910e227aa56c6cd295a1e22a57c64928f152b639d84e909ee1ad2a55c60b0d9a1e22060c2a901820ca2a54c27b04a9529e1018254a94b125443a8056a9471c7c3d054a189d2527e27587888d2f1b4434b549d854e0cb2a4dc71f25a94dbe249936ea9331e2ca4bc4f70f195256a478788a927165433754918afe157aa47c2870db1523611586d8a9170a0c1f054898bba) (q (ReplayFast.packedGroup 6 0xf8cb2196690cfa1a04a5784a52cae0f9c5778a072cda3aec7058ea101f64fda503c1ad140e56346e08c151b85281e0cc81ad140e305470d4c1b80d601a41f54c158cfa1a042528e7d08ea16f46de82d91cc52bbe33e8681094a37dc6eb8ded0d121184b1f84511bd50f9e2168c252d0e0f8c39396432cd252bcb2b86fd0e0e05b41f383b907d601ac14182e9064a02bc043808515de30540cc84611bd530562308e1495df59b415a8e531cea0bdc6e64a079d7637cc70b81992cd917e6038807307d5160e393964319ca10b461281771aca595c37e867d0d0252bc252966928ce30542fc8a070b063acc74d8df11d4616f42e88d34940f19fc34084c900e652841f545f98ee6582496d83e28b0719f434084a52aca1bf4a3387050ee615cc2f48aef0bf230446f78e3b02c2160c2ea8e07039e371c2ac8d0a8b07281c2c14c118aaa174468145f98cfa1a0425295651bea3a9c7218161008a160c2eb8e09039e372c2ab8d0a8b07137c66d8c1b1a62340c10885830bf12bbe6088aef1d3e16f46fa4aef8aaa17445774c119bde16f474c4aef8cfa30446698aef2cea343a60ac6fd28ce30d43c496691be619f434084a51d3a3ae475586fd0e0a19fca4784eb0ae63a942aa8af519b2124c6854af5982a341c0938af4986b3aacb4387551d753096b218727186a3094672c6610f41309667287272c8630d46b28eab1bc610ac21687a1295e19146124d658cc61e82672cde3186a590c215842d0dfa19f434087270f4252bc32284a52c8e519c6128df31d3a11c473682d905aa3704720851d06f2303a612d64719ca07340e48d65184a116c7014d6588b63a52672c6fd28ce591c33e8681094a1e3470c8c2508b6355467281d11b9e16f47024ce59bd616f47484c258f1a1dcc09c85eb0baa19f434084a5161a34cc6b28c252cea339270cce9f1bea38642de8b051a76060c64e564782e204dab1fc67d1b3539f633e867f1c23352c3608d4e9bc730d4b2187270f421984331878d1cfa5a0c3aa8e7e9aef1744b1f4c35986a38942168d772c8e0b646dc819b035a38446f1964f821604d26bbc67d0cfe35dc36a94992ce135de73f878b2cd933060cd9678986b5a24b3b9643085610b433e86830d021c9c3d094af0f1619142528c35026e04d4037810b046211cc33e8e1d1c5638343448cc1164e060c6bb4c358cfa1a04252964d08e60b5470e8e2b2c9e1a2461a5689acee11cc718567981b201ec05087cd8f9a07bab3bd671293213c427b8071085a59e409b84731baa593cb3b8c20ad0f19f433f82870db601c41f556578cfa1a0cb2b5685a5c220e2b41c67d0cfe1b52b40c157027959fe3b985eaacfb03142bc567b87ea1bbc31256798cfa1a0c1408230a8e31c642499470acef38ac2de8e2eaceb049c2498decace719f434084a29e2b018403580f101ee3c52b38c67d0cfe523c9de964ca82f0d4c21c8855052a235442b83ee92331e0c21e8855047a505a48bc917123201d2b37c1271aa959b633e867f2cd72c9c3608b2cacd305cc09b453989da03c429c85a4accf19f433f8d4d0d82354ab32c67d0cfe017c02e86d8acc73adc3ad8e74acbb05ec03a82832cb9598611e8e4cacbf50f43c6565d84fe0ba2b2dc313068d4f5627a93d4acb3064c0c79376acaf09fc11856558a7a594e07885a4aca319f433f948eac9f389470e83791ba95936b238e2508e23882b23c47308ea395ab21c42b0dfa590ca338cbcac871bf4b2194671645590eb21817f03061c143b996470c6e35d2b21c6fd28ce590ab25c28707c1590e39396430f41592633e867f00e201bc36c5643885a30ccb2184110eea18e4b2696491c1a592ca9c84370872593c63a80e7286207d2b24cc33069e5922b26c42d18660d3c208964d2c9359242309538ac9319f46c28c330efa216441e964908e60dfab26c639085a30ccb2184112c9a07340e5964f2c9654e2b27c6fd0eea10e421d8c7517e250c499c950eac9b18e42168c330822592ca9c845b1c4a4c4cb248dd4ac9721743ff81c12c93049c6a456478dfa519ab22c8bb276e0fc2b21c6fd28ce363ab20c0f70b451f1e3a087ae8bf31f1c2fc563f89be155425794c70b1958f637986fb065158ee101836cac734cf4b1296378e464b52b1ac16f0bca0542b19c16f0bca58c6274861494a31a24528562f88fe128ab16c50f0af158ae2f38778ac5320143f08128ac4f1ac43c4562583f608b2b11c3690556101aa54c6bd29521ad2b10c69f05024b52b0fc72905d9587607780f70a9153c607a94f0ac37012402381e6ac3306545549614ac2f14243218632ac2b0654b09840e95531ddc55456138e1a0aac1568906ac2303cca1e560f89265832b03c027046156de21487a2920719dc48153878e824e1a9bfd5b700da50f298cd193237e115c8d14aa98c6e14549bf4aa78b5e17a2552d365032a1c342074aa38cfe4c62550c50925712a760ca957e9537095c1e14a99953e0ad45534a95829e17ba549c33705892a4608c85b88ebf0d8c203474d83e21814337468d91be208a15fc8cb10d90ad655287970ebe52bc54a8a992c0e18e43228a9d0f2616ac27e82b50f461044346848d09262a8415f92d50d3e188435f86cb041222dc45a87bb0e2a2a8c41488c5107a19dc39788cb0e9a2a4c1488a7b085a2a441a7886f06fa1e041e68a9b0fbf) (ReplayFast.packedGroup 6 0x5b8627596e08c2f05e430b56c18a165b02748c27f1d215a6e13d969a9d3f13bc74f459d8cca1672aacc2612ab13c5637a8f149b7f066c6df559b82e6566aae8c4eb2ba156a61eb95a892071cd448140bd81a202f2ab5c0d72ad5559e071956691e3055447848e58f2a2392463c283118d38ae0428e2aabef09d4afb570b82e25652b17c4e52c5d30560728c14ae1313bcb3954b589ca52d29a0c1fb26814cfe272933ea64f00ec99357078e8a032c19656dd86c25b72370c71716ea351c370952d193133760d6908e8dc3352438a8cdd1a8e2c04b8386471a6e060c20b86e52e120fcc42d88350dc21b943d694cb28e6350c5eb8335060208f42288c58ae1310ec21c8bd7089e3162b83c7131a82528c6a3570590be0fd2b81c4f70c314f0614193c0ae0309f416b83488bf70a1436f45f782e64d2a029c5f700a617eab7fc0f101694f3e20993ceadfb01040ad87c49be701cc0368348812303a40668df301215bee35884c6adf31be42bc56f78c0617baabcc4f12af1394e07796c29127034403c85591ca6224c2c656f58e061c342be56f381ea07d2b78c0f10a7a5632b73c6652dcd5a9e0ba96a702615bbe00f849eaddb1bcc38182e6add703dc1a456e98902127ab73c0f5287937be1428deeadcb0254049870eadc703d42d256e18d5a15a426356df86f2381ab6ec35f00595b6e356870ea79f0d3c70d968506fd0ebe1a983af279e0fbaa6cc79d29b15b661af836127195b5e27d8522adab17bca1685e8ada71a0433f87730bd20cae27384c686470cac3818322ada31ccc18156cf8cee1cbc46f56cd9b4a368c6418bfd1b3a5b2e36595a6ad931bec3d356bdad7a1512a71d4e30a955b1e1b19484abe71c4caf9463582e204c4aca810f0c695b1607696c3810e4c02b0ac7772c295b0605596bf8546025a950d027254e155c95056bd8e524c042a356bb8426477ab5cc1cd0c655ade590863d1a8d04ae0aa812a915b4e7445685fca64b15d49829689264a1cf42bc56b5893e5a242408572abab1f143ec80ba909f0f54aea884ead67131472d84c8ad5f01e4b5756b180de01ac0fa56af81a2028ab56c49f0946085e3908698801b003410b567988f659e2b55c5552cf15aa60fb823ead4f006c009817509e601d2b52c4e900e938ee0408e3a8f9b1f3405156a3900a07bab50d39d101207ba6a5c0f11a954fd60d0807b01ba4fd4b43569f82f65892b4ec66102f21862177c4f72d390b9617286fb05dd568608c95a0ad3b05e470e569b8d620962b14d62903dd5a660bd83e8ad2f0684b41569589e2128ab49c22d2c6e08c2b48c541015d5a3e0bd878709ee1852b46c0ed015d5a2e0769300ad1311fc272849eab1f13bc308465b81ae156430e80bb2b1e196ab43c0dd0a3a028ab41c07b014559e626984aea7c7055c9f1813cacef0a1c03a567584f20f82b36c6f90af95976068851d0ab25622570c07901a202ea56fc0852cb9202e26c851d035a2b84405865715bd597607280aeacb7176c25743b187621de2b21c281261d589614383ea8c2f13cc3328616ac13021c482559d8216382aac9c013003601d29eac1ff06d94f46008801900e94d2e0868130a5e30e143bc52e989a615542c64cdba7ba336a75dc0691d7301b430c4eb380d201ac1d8838307c1167627980f50b393a9e47c88d50d553a9600180a2826704340994e9f8a82127a74cc04508f6529274ad2af053a54da748c385046139f62ca93fa9cb71cf435b40898112022c3874e538ab202ea721c4f12b25390613a96249c77155c05d4e2f85ee02e2058c06b00e602c4012849e9c5b0b6c1a04e2b81ca4c0270ec03701da01d22b3c5670ada1c3a24ac4d108f612bc24a887110f1386e209843b11e53866228845304a9385e21695a49c2b120c25245718ade15c4387430b86160c5c38742cb81fa0de409442c385861b941654e1380da01ac251802b0461382e0ba81309c1301b49744e0784c207dc10c4e05850e09fc34c4df58a76167a6f9c08f061603326f7c0f725e137ae18782570046033247bc8f71dba067477343e78e4e0f9c3d14de385ce0bb407780ae9baf375c72d846f1cf1375e23284691cad373e2498ea09b970f5cb2b4dc9808e016419683469b8f147406e80a69b8300ec01b82ec9b7f03640b4c07b014104260b48109026135de23d8d76982316f46084d4b8a7a02ba698c035006638e2687c1f727a1341e68381af033a3742683cde70332384a681c7c50f821f3c66dc7e12b39334e01880351bd930d6074965a984b006402c80ae982b02140664af582f613a430c45838fde04f21f3cc2507ce05ec2c1842d2c861bf438287730e0e19fc34087270f4252bc32f955315ea0f8c2fc8c1b07d6185402e80652cba02bc0428579098e4d2a57ac78715de2bd471887551c592bd634087870cfa129457a8ea10eaa3a6a57ac7872cae2bd472287551c7d2bd637e87050d0219fc301860b099215cc3c394670cfa305461a8eb71d461a243ab8af51cd2157416c82831b9236fc02380e9035a24dc9fd4c358eaa598c75482d90aaa370c28e8cd8982b3afc3aa8eb295df37dc3aa8df087cf160c612964307ce1e2433e867f0cde4f54a474a079196216c1fa43e7885a3094b2196690cfa1a04a5784a50b06595cb4383e71c3a38bc7188e2b1baa1a242de8d4a87cf10b46128c1b2d0e)))) (q (q (ReplayFast.packedGroup 6 0xcc4bd55867811202cabdbc54b2f6e1532c32d38130c71c143bc586188865862c2fc4e3115961760ca9616b0b70a8421a57adaf5a0fd29c0c35f270161660c18624b0af1cf435a5855adba1de2c29c6eb0ece0fbac28c6032ae9102e207840b06ba10d2c27d235243561363448496b0972d5c1e78b4eb0930684796584789265b5ac22c1271331610e3a2857889b7136c456577d8b1e5df2c20c2a7088e102ac1fcb890d822e3ac1ec4472e7160ee39c88cab073060cbdf57e3a5c222c42d581832fc5569e35f95a6b06f012c02686bc903f1c34174423f847e207c3f758358412081ac19c07304ad60c625486aaaf7f16acbdf5809887a60ba91ad809246960be11e88e6912b22542c6582d83f6095a9f2c0bb27ca07ba3e6c07b01b2066c3e6445788ae11bc8e0582b81fa04a2aa5d54b027558a607e815d2c5160a601880350b911a6e390869ab04f0cdc91458258ef63672c11c1c5070220f43fe57cb8cee5f2ac10c4590381208608681348f6f20843db571f86ca5c7ac0fc50f0c65506e014802b283560764508840b0370aa4152802cb0331604b6b58178a1e4d52a36d46d0d2560563ca8353282a1e149765813849a56a2c08c4930ef619d427e863b0e2a500c44388cb2692603e3a58522b01b060cc03580b889a54aac04c459232d601e21d829507e5601646c8902b007030c07c5801882e0a44bd58417013e537c22e81c2afff10e4a7957fd8292077abfdc4931b394e6e0f181e101864e6ab05d60b2fe15fde20b843b052a5fdabfcc5c110df228443757f783065f74bfac85f07e55fce2d78778afe318eca9957ef8c0a05f2bf6c02b09365cdabf5c36700595fa60bf83f4afcf4f7405257e59166215cbf1c6250dde0fcabf0c7450a1e1c3aab7c4132add5f7e0438196afbb060cbc6509fa35e06b484f567b91624b84b3d57db804204c2becc46308de46ea7abcf5b0a363d5abebd5a1032d5f5603897d380de1b7abe8d07d2ef63b9aa97d78d2a5e0712b82d7052f195f3e16381c30ffe20aabe6c279064545360cc914c87ef0fdcbc657cb8f0223ea9b0c30126c21aa2be4c8190f6d5f1e35f94fca72f585c9f68193031e4e5ab8cc35f2e315f1639d86b687ef1e5445a88bb11f64edc37583f6af8713bc24f578d8c765e32be0c5ab0c7a5efe27f8624af4f18ec27e97a6ae330a7cb8c57978a0a5e5abdec2a5049e081abddc03b006e0b92bd9c69f2f661a62546c417082a2a32bdcc4832f655ede2cb84a2af6b539ca7e97b389e2127abd8c58f2f5f14142a557ad8ece232abbfc63b2efd5eae04f871d058d5ea62ac9236af4f4d5cbc657a5a0fe44e40d08f46af47429c7b681ad236d5e8638e88caaf3f06e40dd91b6af3b05ccaca579b85420d74213840ca9af109ca6b579989fe189abcbc58f0af15e56b098aa908195e4e20787030f5d5e46844978fa28606847a7577f8ef6124cbbf978d8b565e22bc5c1af03663bd2bc4c4fd0c495e1e04480aeaf0b06bc0d98ee4af070a141a35781901e2322bbfc2b90d255df62829354aef703bc05a57798de61c042a2577789021292bb6c4ef09454e8e39293a28f73108c3dc56c9ad921032bb4c42308422d3a860d7692eda06c486057758d961ada965c72125aa4b2c34c56c7844600b2220c4412d8d5dce22397229133015c44c858caee3190404f8f4eaedf1b2ca5f869d8d321a74272847f0e42127a860d76d034a446a7bbcf77218206c40da8ee8aedb40e40cf904eaed71afc1048698aed3465c844819922855d1e19b9746aecf42648a681a11ebd5d9661e83cf19015d8e02684c100595aee20f96baaec309e412b575f8e0218dabaec0f12d855d6e9938325065a09f4b9d57598d82368ababcffb0aba4932baac73d2a3a5d243875753850a0d22ba8c73f049e081cb0286b6ae9f5d243bc574d8c8218f4676574b8092011c0f25749891216e2ba3c33516915d16b1086dd25a95d0e9c28256ae831c5c163573f804a16e295ed3850d324af434f573d8e460b5434c869f09e24ceab9dc0e906915ce606581e2a597088c96557378d3e5884116573591b21aaab99c3630886103a9aac74526a95cc61538447081d5cbe27e86f111964edc45b8908ae5b216c42e88290ffe0b1c23a81c2ae57021c059557d86ba5cac08592d92afa0e4ab95c35d2bea08bc037827f02620e4ab94c29506a608f4b93c3ab060220d44255725994210e462f5723854e4ccaa15c737066a50aab90c0c50ae95c7e152824d040d4e063bb8361270218da318c6310c6616dc28a802cae3b0944103571b8b6a144c3175719843e081a97cc59925f150ae11e942b2bc5281e14a87370f2a281ab8bc41f2e2b0cc41469452ae27084c1488a92ae2316bc96d475f85421d7ab87d2b12b4e5c3627584c4abf316bc9f6468d86660a3434682c6abd7008c14f8de2abc71b0442a5547869e1064afc4ea78cee3a9a2bdc27b0af5518633f95469d33134474c484f82b2213a6e4c05d1b91517e3ce945ea7c70134a3051c389fa470a32dc0ff27c50206040865a9c5f0204717559181a256420a1c06302854c861439320a6df1dec9b742cb82be0b2a71dc0d71c7537d627a8df49bd703a46f5558981a25622ac5c15b2bc51f2613595ea8cf713c4ac546798cf21f220fcc67b03f11f0e33d87c288fb19e423e570181de5c02b7dc4eb2df5) (ReplayFast.packedGroup 6 0xa54c1d56798b56124c31d85c8ac174fb4ac68636a98f124cb05950a902f205c42948a7827208dc45385dea5d359e4a6392e8b00b1b04481567781ee167aa9dd805116d366627582810dbd332e2848636999312f42f84cc78e621ccc5e94cbf8d82366265bc8e30572542a657c573194b13a42644c9b81e60d22648d53b0255321e27a9676976b18fccae4b5d8a1e647256acccb196e51cc5da873319922b5464d995f195e331c6528335295e4bdc3d08c87192218e438a93990b0222dc44388c530321d74246849332352b5664d8ad519921c7c65f8725190e124ccaf8caf0c761c9c5ae8711198e329404f9533110222c49cc99571921657e65b8cc93252332acaec71d013e470acadc0cb26aa4b942c984c8b1a308041e34837829e1d14065844d10220794c688837049a091ccac955f152a17ac04984b70eee0ca447583c4b2b305e403a84e9271f13cc2ba4837889a20dc9c79707097a0aa4bf558d181961d1407a80f331a1646ec8d8cbeb2af4bdc6654cc7998e332acaac4b70ae9654e2d98196998f51cc65b99531992331ca3386f31936321c97b8c910b022ed419a87990c061e8c3c68789244632fca479603092613d4ad5923cb2a752bc66459518046009c0cb4d0f84c2343a004c7ed103a0022ca7c079017165363bc95a10c56065aca5c5e30ef1652616c8e52b28f13f438e809f0a521364a99594582e204baca1cf2103764142ca0d3490926582a961c09f0e3a4b0aaa0c4212a814c0e9818854b27f02ccb9582ad0819003e00787f90311536e15394daa73316b432b9398b27b01c40fa55338c7e54cac9dc8c510b564e620b8415151d64de9b68e410d6d64d62259618b2671e5cafd5931884661a2c26c4dd30995e7e0d6979eafdb1c84bf657e18f365f82717c0d51c5d050e02d8142b1e31e6cc78592f8cfa5362a85c77b2a1554363cb950cb0db1c1cc3653498ef64d22b8ec3652e39546638d95189d2307fc748592da61e01d40238574b25701ac36f5057a0ae475c82f81bb1e5d0eae1a983ab258164a632299278f521e826adcd5b0c7a2c3a472c8e517f9649659b863d1b05561e0389586b24757dc34e452ba96214aac90c5ab0b523572c6fc8d931bd647e38f9874b23b032c97252e789f64b9ac8dc6bf2935552607d9548b2330a541f759178bde139ca205915882e2cdac89ca8f31822ad2c88cb7d318230aac81c4173205643e20b84131565128623f84a0b21b031407c57c98b0e157a703c0332f92381ac85cadf0af16426380854cabd7087caf559078f2a0a4438b88cab1e71e5cc79590588aa078ac80c74532014b7604f871d25b9640e0c194f2b203032c19358ff83065e2631f9788b1fb0a54b8258fb898617c2c1cc63d307151dea3b8632aff317cc33745e98cea124cbfc44c18b5e1e6cc7884c10bd163e62129868b17f62fca3358f7852a107404f833307de1efcba058f58b024252c79c7452a1963c633f97f2b1df4b8447958ed824e106c1bf58eb8d7e1aea994c283265157d61ae8397021657d2c74c4bd0915638601e80370a9952f696a9689297913061af938109824b8a1d5c23d10b221241d558b5b16a2e12b9ac127101e6382453d735114d639e2d7863731ce4cd29f0c8e527c22152c73c5090ca963960b68150b1c70a54c6758e190720dfabd0c79505225e82c53c509314d5e8627d97a0b1bf5f1c42a42c1832a2aa455242b7856e0b04465533388524ccc37d95b6aa0f10a4a8358ddadca065abd6c41d05221c5cbd658dba64e0f1ac6cc71306665464a089452919b084ca8c88cd0701635ea2e85ecad0b0d3c148821307ea5a141c05067842610948334b698e2e1c545b458d5916a1882c69c0cb0e8a63469aa870d0651633e39c84fb11bd60ee27f983ab19b032c0f258cb8e060baac64c7772fd6144c31b58c78a124d42c5ec713119537ae13b8dea940f13fc33b8a06981b62f460658c5824e2c8abf5c3652fd5630e0ea8574b1831c9c21687a2b17f1c0495c58bd8b02304ac5dc19526695b1ec3a96c6b1730e1c3bc58b789da15caa7dc28d066253ea9ebd3d726a11da63b485c8b16b33d46c28b2325ea30cac59c5af0f3617ac0eb9865b0ca4ae2c58c79b0b5e57eac57c03b00720e5ac56c7a90f4552a6261873d29514b7e393864d0f4d238633b8737047a2382408c44d25bd0d5e0658322842b0d641ab87b110220852c51d8a3197562ae20b8cbab1530654b98588f8f2a215cc4758a78c8e4d42c52c1e503c2023406658a3882630c25c1cc31083e2e0ac50c07901a20292c4fc4ef0c31627627585eeb13730540ef581b8bd617bc3b787730b6616c4026981ab13310545c155ab80da56aac4bc4510f59625622287acb1271c94adb585bb0b6103ac48c44b032a5e4ac47d85311f1606ec0d870eb11b14142a4588b89da129ac44c4510f5d621e19b833516816216299870eb10710ac3af554b81f60554aa55881adca5f5ac3fc1b91e0d61f6bb194a8b0f711449b34eb9a87a05e475c57d3ae0613dcbe946b58e761ad2a86c72707ce5432c3cc4ef094d4b9e97396d6b0ef1c7c34f43f78b560fdac3ac03d00761a7ab63d6c72f654dbe2d5936eac530664b14587383f60ba2c38c8870a4561be33b873509fe232a0a6c14d0b66046ac36c36308865ccc0c89435031a4ddac35c04d28ba58ac08d5869851a)) (q (ReplayFast.packedGroup 6 0x3642552caa528a2110c9ca827913720d8ca1889bb312a2e12552d6fb2a565144221814f2be239049ca827913720d8ca1889bb312a61b4a1a8aa50b9a1e746c8813328be5474b9985b10b660644016824d04a20d04ba396f9006608346c2936d0e3e528c34f93210c9a14dc9d080cf148a53448169087210a137c0ad88acadf754aca288443029e57c4720939504f226e41b1943113766254c3694350f3a084ca2f951d2e6616c42d98191005a09341a097472df304cca689062aa575144221814f2be24e5413c89b906c650c44dd989518655346c628c32a6df5cc4bc982568813616c20449cf8056094426349bf8de65be24ddc14f2dee180c96d85b10f124c3ca4996fa937326fc220947328a2110c9ca82791372018c1f5842914e926e64df94731292110c0a795f1139e26fc220841106c654aca3989bb02fe005c0338aa514865bdc263977d133229d450d974d13da620c093952f013e26e24e7c9bf28e6110c1b18aa5146526fe2219395002a514413c82570f5626fc53849c9868e0ba24e2c72313871b2c34c49bf88864e54030814f002a514413c8257137e0054a288443272a09e412b8061029e271435889c2938b5144221939504f2053c030801504ae270c3c38a949387546cc5249bfab865bdc30196269377018400a945108864e5413c8363029e5cc4207825703c21c34ae181e100c200440f380cd0986534433285ee9373110c3d6896e936b5fac3bc46b98d7227224d9c05b00be185235cc9cf13860164026801f008e017c2f98603295e59b44dc89bb1366127c4da859f331e1ae44df88e326de22dc4e288d929361afc365890315a91ae632286b8b31f195c4e99929137d59b62ba865f0f424a8e379966ca0534aa48148557254566362c78574b31716bcc21597f8e8214142be59758d962b5235cc9b9009a012c00f805d00be512ca5187a11366127c4e286f30926153c2c086b9251612b456a596d8e7660dac91c4e909e615cac32d35530ca6472242c73f04a61214a864631ae364b8c31856438076590ac70c4e92c6a179401484c4b1933b4c76b96351d854ece14693b2b17b17542e24f6789263d9ac48c645032a51dac21c049009a17c2bccc6410926655abafc4a52c5e163cbd88e2b0ae952debba87230d9652dab9ac6cb32455c362f88601098d2aa655494c8ad4b0654c4887772ebd4f960d6807927c955062ac9588aa13139c997859f0aca1c3a9b1c04d2d49213639c835308721e1411e935b11aa237442b87bd109a4b049b1935eaa031c3437d98e0a9bb16bc287996c9c371074a6e46e79836570a182ce1b0f7e5c5a17fc3050dce0bfaa21c21f32e9363e39b99889b0f139c2cf4d718f2616ac3bf973499e31dfcaa04cb986ca1de2617c3c303ae0f1a5f6c4ff2732510c2b14b81835a3d925b4c5ad2f312c7e28298428de354041f7444fb2d263c495c851531910fbe6c7947317da1ccca848cb9052a36341f78d710f2a113c6178e1b276e512ca658cf11b0e1c5433b970d0de1113e227947317da1ccc6c68b1f07de35c4a848cb90f2a512cc608cf116d22e04c7b809f0ece5c34346444f9b1a2c7ca848cb9083a106c227586589ce1322c31c6bf12054d6e3c0935ab0ab02dc2b154e18f361c1428a9854a9931e6cc3186369a8b1e6c2d7986487571e0c1d543ef87de363a68fc5ab299131c633f84c30e7a63ec3bc86bd029e579cb1d480d8a22031c2be46e38836060ca70452d8cea62f21f7c3ef0f76542465c8d45163e060cbe08d1e8a4b14b4371852486031ccc42a823d0eae0c021f7cd8d07de363a227c44f185d0fbe42e950919720fbc6178e1b28e62fb2227d8c117010fbe227885d2a1232e4c608b81052210541f7444faa1232e42278417163d113ea848cb9089e0d4c638997f1b1d113ea848cb906a631c46c7885d089e2fb414a83f31b1a542465c835318e2113c5f68733052a0d3c61787670f2a63045c08717101a5c3467894790c8e2c7c0c18d70ae1b13ec68fd2f71a3d121635e86b7090a5c32cc4c43f258208f4a068300b30f57dc12a827907216616140822eaf270da4155840eaa1354242248d8eaa13363ca76844b2a120d74bc95509a9da30bca84952507c55426a7695092a4a31c2a84c44b2a122e045f683312a020f3c1a09210a9db363c2258d8d1b1e53b46a29509170236346c78337163e54042148c2f2c9e1124093834120fd4d6e39a935aaa0354046c759838a26122acc0c77f024e0e02aa8c1352c9e5542a84d50908563632a84cb1f330230bc3ce8d45024e660c3ba88212a11660ecc08c2f163e351409382a1081a593ca84cb1f330230bc15084210c2631c41f183cf211d51f6213979b06ba5424bce947cb30363046c657f38f365fca1f7c3ef32fe10e4638597f889e10ec5f644898912120ca78597d83c202340f2597bb22a3342cbcc03b00720e52cbbc5912cf965d61118d99a64e1af46cc86b6b2471cec35a99230d6d343e0218d0eaebf5d7c3d74405880a584acb9c7370d4d4c3633a930cb1c71e54c7159718de615cacb7c5090c861512cb6c73d098663ec0ea857ca13f427c7b3596bab4e4d22cb4d711269a13a447f596789ce19bacb2c09f3281658e20b9806b2c30b2406d82c4b2bf142497192b8a61b1c6c986595d81de5632cabc09f1ef915be386856f0659646e24992e6b077) (q (ReplayFast.packedGroup 6 0x19f437a867f02e636146c88d8b07ce1e8c3608349170a231cb0e8dc31646027c67a41738eea101c11d8dcf0f12182c3b6867f0c064f8c0bd8aef0d060a0c12c867d02e61d542dd8e511c7e3a8c74d86a50d12365a2ddc67d0dea19fc07b865f14b61e84bac417384761e245778407050650dc0b987050ee61bd47228e8f118e0e2c6fb85bb0cbe1e8475e854d0c5e50cc68045bb9b863a843c4860315de1c14339867d0dea152475b851d189e340467b8ce319ce56dcc1f868b0b76605464644078476101c3c48dcf0de1101e2e7823b19a61bd43ad8407066e66443d0865f1709334e33e86f51cea3a646c2963f0eaa1e246ce8e690cbe1e822e7c23b0cfa0f9c6d287890b9e39d474c8d9c8b9f0f9c11d840788ea1d6c3ab8d911d6e1994718417384762bbc38387750dea10443d18173072e0f8ca1b828305ce173c203840d039a11ac2368e208bdb06342f6417382e6017401c86f508221e8c383877532f6103408585ed83224dda2e7c4111b9505ce57784110eea05cc1f086f50f461c1ccbd95f5081908ee38387750dea173c3d1823b0bda5e7474145eda84a1e1c33e867f291e52842e7823b1d123a1437a87a30ee604242f68e010bae35b211dd4250dea173c3d1828715de59241f0836f0cfa19fca4784f5099e5994c6c93a10f0e1a0c35f8775260e08bc6ab82090dea1e8c577867d0cfe36746d18c830e261dec3c1868f1192230c45188ef26f208ec66997011c661d6c6f84cd38cfe368c397867d1b3a1c4c53b82b119a61c1438386f505d615241978d010eba124c6dd858b1d3a37b46de81610372340a2e7c28715de59241f0836f0cfa19fca4784f5099e5994c6c93a1284a1e1c34182590e0a1bd41c583890b9e0d2446382b107ce15246ab8d311b5e3402698c67d1b3a34042498e9d1d36334c33e8d9d1a02162c2498e4f1bda058468745cfacca63641439649274250942e78aef07c20e2c1c4867d0cfe523ca5084f50f0e37c43ad8e6d1c6635346ab8d3107ce52bc05a4df19d563a6c6f88e690b7a63141f38d569c67664c73645cf8cfa19fca4784f5099e290cc6c82872c924c3c52393a12ce22bbc63a8d851b1629145209497284a1e1c34182590dfa1c1c33986f507c2599ccc28b8506920cdc1938e631cca391c7348e331cda074c345823b1c4236440b280e12b6e22b465e85cf302959c657794970cfe1a0c14382590dfa1c1c192832d01d20d24b33c3e71b21598607995c2a6e72bbc38387750d061a044bf8ba5130210e45dd9373081d525eb308aef0d7e115457786f50cfe525cadb8d90acc319fc5778683050e09646c58bf118ea10f4b3054979866362c5f8891918e9509633f867d050e2bbc36d807107d13a1e07793d1260138de71b8dd1835a066c6e84e398cfa1a0cb384daf9c7e36bc28e8e389d071034cbd4dbb9b763a0c28e8e869e2b09ec12b4e37a84a37526e5c67d172630fc66884151b9638da74cce330d12398a6f3c10907293776bac8d9c9b9736741098b928d531e043544db58502590c27b854e95df525c33f867d15de1b54b2483d7291e13d42788dcb0e0a1bd409b8db51aae30fc4dd8b371be237b4210875b0926379c6ee8d01118e15226dad4970cfe19f457786d507ae523c03386f507ce1e8cc36842e9a631d6c6988e651c66398c6ee8db5307e05842de80dd0a3a083c74c4dcb95de525c33e867f291e13c436a83d731b20a1c3c396490cfa367433e8d4d07ce2e241a483371cda398c09b85bd1bb92bbeb7c94970cfa1bd4ccb83d907ae372c3c48f15186e36746a687a10cbe554c595812715dd3c563c497090e0a1bd4b338e451d423c541588337042639d461183492c3a124c6074f158f125c2475087050dea60fc53c8a751aae2e4c9fd84931e2a6654680583f87ce52bc5bb849316d9599e33f86c12cce30ec6d183e7295e60fc67e92f51661665eb7c8dcfb0b619f43408da51b3652bc6aa84a51b9e33faccad61d2cc5664e6ee85bd1cc5664675b8e69066e60fab7cd4970cfe19f4b7c86d51b960f5cc6c82871b0a30cc6c883e7170a0d2419b82131c655be6a4b867d0cfe36146c586c11b221bc41f383d71b962e1461982131c89525e3ba867d0cfe5be436a94970f19663e0e8964cb1b319f433f94d180da534240bc3d5102e5562b7cd6f90f16616c73f98d70682116c2268e96b0b719fcc2d58d79cfe11c473a58c5866e2ddac1fc67d0cfe60fac2dd63f0d823682c22c78b1b495be63c596f8adf734d468586571a7d5be61f38da49baf375c7138e2508c63882b38c27d045d525e27b9671292e0f0c0e883c6acdf0d3c3be82910426514ca13837caa571e3427b93bca92f19f433f86d504f6525aa76c4f70db1525ea4b86d8a9a301ac36c545189e6168a9cad84512914dbe14698d8a6432cd4b378c3c937730fc59b81271aad26e622189bb28a24e5413c814f13720fac9b7932129da05ec0bb874d29a207942b585ee937326ec22187ad13720d8ca1a95071b490ab615681912e654c864dc8363088650d49ca9451029e05ec9b78191031a4c82a68c07102f651029e1c4f327854dbe221939502e605ec4dc945104f20d8ca1a814f081e4dbc0a682ad26430944bb198d6954b209441849bbb12a26e4221939506c650c4a28827913763524a288443272a09e44dc8363286226ecc4a8aa53106) (ReplayFast.packedGroup 6 0x647c4d44e3f86b665e23ebc07901a21f5cca74e398cea237c41194529c6b1deca384e33898e17c2718c1272fa138a639098749c43053c2f594410eee602a70fc493257d370614e87271b81383e0688db1329d380e02580490eee0f2a44ad6af0aae225243fc47b00ae21fcacb84ae801b1a24006984c8fcf03ac3f34deb84f613acacc44a189ca12821b5c18d06d65cc23f3c4e70f9315ac2cf430f861e15c46f586b301210b2e3e487e70595380697b94cb099537fe3cb879d086137ee2bf86669bef1c64b074ccb8caa332c3274df19be24a542ab928e9be315742ac928a9bdb5adc6b94d31806e1a0c3408d3080a3013c0288ded027908fe23d84ae827708fc09d4ded8fde21ec2574de789a64e726ecc4d72739375e0cd96829b9f0a1c9d04dcd95fe2c0c2568aec9b97016c0fa4dc58f121bc26e1c7552cc536f60aa95489b771bf438285789b73176cac145c98b5217226d8d2d311e136be66a863f1a291f5e3eb80a09a63011ca7f4d03ab6a1b62669d7db26012bbe37a87a094cf4f740b449af84ee0c3c9c149ad85d210ba4c0c7192c190c4e07e83128edb06b40f746a581a2653a339c6fd28ce05ca1cec2d906810c4e0ae812882e70e74189843d02e60c4c21b937282e705cc189843715de1bf4383867319a60c92339ca6702e70e74189817308721db20b9c3e7062610dc0b987750cfa1a0c99982330ce61a946d785ce8edb0c4c22d839d062610dc0b98aef0dfa1c1c21e846108be2eec7128e5713020cb472481cf074a37fa339c39d062610f433946a58e0e1dd41898437081e0e740b986a50eda25c44b785ec8d4b19f452c85ce873b1a945338313086e1bf43838aef0d4a26041ce8ba5065a19f463c81730eea0f9c5ab8e39135e38d41098461180238941ca8ac51c5605c44d68db8935f116c18949ad813e4ce4a578c4e8d4b0c4c21b817315de1bf4383839d174a0c94352878b30b6635a1cecaef135a26bc18984370e0e1dd443a85ed081d0c4e6818aef06260e7463a4d0395de0c4c641439d8dea1e841ce86bf15de19f41898c7907ce2d5c38d8645295e31b46278c5f32ca2b121cecaef062605cc3c58c8086270e741898a6782e6369433e867f2a561e2a4c0c67f0d0609dc12c45cf9a62012c37e8707088e4f24698439d862605cc57786fd0e0e0e742e789811a06299a2e7c3130b9d36becbc89989a6317b43ba97309a072bbc669c6a502e661125fac3fd0861260637e8707064a1a9474b4673969219f45fa81730d0608cc3b68b9a873b0e745fe83138ce62bbc1f3898108520c4c22a97470682397a189c31302e62bbc6698d030d4a1e2a681c1730dfa1c1c533832499a70f9c0b98cd30f150c4e339898108520f9c1ce86fd0e0a19f433f86d530b63a5c5fd8d9b199e2e446d0871b282a1e0c397833710b639d446c88c506261a9c3ae8dcd0952155c2bf85771a55299e5338326930326046818d3107ce19f45c4867f171e05cc37a86c11cfe1b543d0964d0f1a19845c24d3187ce19f45c4867f171e05cc3608cd31cfd340e4c083e702e60cdc72b8cd302e639fc3c5985a99a76364ba9498182e626041e78c3d0dea1e843c6847108e6397c7148179283126061ce8cd3079e2602669c67314cb0f9c21746a58cfe1a0c13d82588ce719cc3528e809303111c5cd46a58d4a38040b98e7903a211cc71346a58d4a05cc73c8aef0eea19fc34183a31c96096497f827b07221e2c61e46a582e60f3c73c46738ce61a941f39769156a107c54746a5987e108459b467395de19fc0b9877507224bfc1ce86fd0e0e19f4341867300be01740238981045e0c9c1f393bd308919ce3ba8707073a19cc2068aef0cfe05cc1c892ff0dfa1a945dd8cd107ce38e46eb832703a60c92339c6730d4b64e41f399148ce705cc3ba99790ce617b45dd467382e61dd4cbc839302164ddc0468aef0cfe0e4497f86fd0e0e0c9c1968e3907ce111c668439d95de19fc34182f104ba19cc22a8e4d047a1a941ce8e81082a368c1f38b8e873b19fc3418aef05e2097433984551c9a08f40b98e7b079e30ec35282950cfa365c1d18e03073a1dd4208991910b620a46d183e7171e0cc438d82c50412379a339c67f0ce608f453283e71b451db61e782131c6919ce33f868315de0bc412e81731c920f3c3ba87070ce610343b68b31166a2ad439b8427151e4d7441988d710aa1afc3c5476d8cfe1a0c57782f104ba19cc70781731c921dd4383840d0eda299416c979b1b625d940d08dd92aa61e32532c76d05e20d02339c67f0d062bbc178825d02e619cc7248e4d07fa073472584651c3d19ce1788aef0cfe19cc11e8a650bd91db61788aef0cfe1db4339823d14ca17b40b987070eea103c6698e570746663c6fd4cd38eea1c1c207867f047a05cc17b8331171e5e6c61d83cf1b8a299e0e9964c8edb19fc3418aef05e20974723867f0d062bbc178825d02e611c472446a595aa08f45dd468b8f061cdc21f9728847701c403983e082e705ccb39817315de08ec038807309de5722339c9af14ce08f44c0417384761bf438287750eda19f433f868302e6595c1c4838d04fe08bc1f38da51b221e2430586031aae4f8c2e78ea11d1e37dc75485bf1d7a197c3308eb71c623afc2b981af0aaa2bf22e7c67d0cfe37722ddc2832dd5101e1c5966882e7101c141823b0e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x54541e2499f80224abc6f7499981961d14223949c932b00443a284c30d7a6474406824f271a51740a585f09317585c56f497f81b2375a4bdc4d909c24a424b7c031005e3b7a4b5c1752695258627d87310abd0b1638b828d06660b12466cd4d04261df438d834f052210644b09519119a232446892e1105a0fd416481a11611258620c8d4d04261c6c35f8961107e20a4b894961869e35343be837d285235524a7c0110c06501441b814f313a38824a4c0250052065a4a2c42707211b6e07595a2854755649e28e2e81571ca415180ab05d11a6e0088777308663a401645cb806654f22e1c15b0279032615480c9012d019e2c08c8e80cb172c3b185c280c7004403a93c1050a1e2a01ec01101ee37bc9e0878a8077468c7e88557234100e639f96cb2eea3904bb74037b206217cbc4401782c217542fe93fd11e1005600880492801004e2f2963500521322008c0110026266401c8037007629d44bd801713d2005401e92d9084e25ac4a2871d051a0cc404f99311b6636dc41198cf270e27fa01ec013139a005401b803b007a104420a82e512d500f60098a75139a00f44d48065133225ec49b806280cb004c4cc833512f500f60088013281629aa00ac011007a0194a73801480cb2664a034061851a1074bd587bf2581005e7148015802626644bd8335002629ac4cc806100ca0d1c0098011281629d452a806500ce005436c873b0026519c53a4015802626a40328999002a09544bd8a752f8a297c360823d23f500460098999002a019436d89490022005c35f897b13d21a6c4a78a5512d61b041828a5f139a5f14c4a8254802f005c00886db002627a44a7896b282638a452a494f9332018403283470026399421897ba86873fec91c82fd23f500464a78011002627fa008c011002f004c4cc897a8023004c4b0896b00c2266403289610686019c4a785190b3e252400880cd002e532c263858112de0cc492989738aba49124b7c03700763b547f082bb1fe525864a494670de625fa4aec70d0a91253e97b8949802629d2498c37922e11b6e009899487df16b43124063a996297a009c99900c201941a3803b07de1b6c4cc833700c65aec4a4801312e61e8c37987250f5e277421b898b315e39241a589c131ee24c2031c013323e018c030806500ce28da36dc01307de00dc01d82e512b90fbe1f780130db610a44e043ef9292532c1f7991f00ca019c36c43ab88720eaa1f7c999002625cc36d894912c2004c51e86db085a25bc20883ef28161ccc4a780133312267a4a7c999129d2696af0864c929f0cdc19a894e934706b40cc8f0892c3266400a80650f565f1412a83b71c7d0fbe4a480130f5a10dc1f746db92c21e7c4a486db085e519c4bfc99900c200dc01d80650e0627224bbc7a10e4e10ba4b0c7a10f52252249bc2951b1d1b6e032806312fe0fac4a48999002a1b6ca938363088a1cec54d46db8026018c03081f5133210aca03806512fe0facc8f8037007600f403389770db626944c88937231245cc790919f05761a244b0493780ca018c4bf83eb133210aca03801300c207d4033991f12ee1b6c4d2899108ea00e401b803b007a41ec7a1921323ba06b43448936932346ac23a921e92ff2524a65897f1292647c03280671322111436c943693231eb44a4497f929226640308037007601944bf84510f5e0d1c3798703135925fe0329437323e019c36c8977a99625224b7c999052a0a444a749498026290a4a0c23d26b51b7e6f8901320321554808401392821b7ca57991f00c2005c03280670026286c4eb92f7299627d42cf8a11098e1b642c086c1280a4a7c2568a0480272504a57899900c20194009897f13da25244bb896f06860ccc7254977802625dc3228a33318254b49ca89d092ef2664009897f128252bc4f6806100ca1e84393896f06860ccc725894880271b7cc8f8013002e0194033992929961b64a0285b90f161e5ca3387ad0de61bf43d1897587621de44b3c383286d2506a57991f1332018c030801500ca019c52d897513c24bdc4fd859f0b02625ca65825513460d1c525823d066a47d236fc6df323e293a36fc99912ee29c4c948a2d1282647c01c803d00ca019c36f8713142a1dec31e8967318226440938e7f13ca124c27e96792176227c3aa98709cff1c9c4cc8061006e00ec03286492a0227224b3c94114e264a45168a150c7a0194033991f0dbe2664030803b007a0d0c4b383331c9627943248e7f247e1a248f24e4b806e00f47254e818f265cba73fc039006e3d4c84681bb24b538e638d8e389cf741fc7a381ad231939e62498f489ceb147c91e4e6d8c5a065a34dc03b007a1a6a732c99900c200dc01d80650e520a844e44e63869a395a4b0c96b323e258272fc32926860c8a09fc041027d395e33a93e69ca30de488b4e4fa0b63cac0d091249c9b45cc1bd919c934b26441e789a4933351cc4cc4dc1ac8a188a52cd05d3092449a4ccca1b1c9a29d49ca899912de3704393842b13a228cc3d08645148527464e88949323e296401c8013002200f430d8183032e41042498e4e9333286c4a4991f14b2266497a8e4f93da52bc5214425884a060cb424e4d9436018401b803d00ca29d4c8f98c114b225bc4a48349066e290ca5789ed1c97124c04f8f489c9310a4a114e479dce414c0cd903c9c8b058c84b49a39346) (ReplayFast.packedGroup 6 0x56dc4d84769805e00cc01a871d0ed238a4bf8888b105a1ee4208890e8f7300bc01992f3126a0cdc21182c28ed300cc3b492f30f4a191451387b912591da60178033082224ec3b4950b11a220b448747698ed21e84a5187a914ad1da62088033006a00c431c8645125a26f49618429113a20f44c4877f0ed20e0249dc4110e3a0ac4017803307da0a441648827104620ac46192e11112542ca0a893b294619142179513133924ee51389a10c8a149ca89893a92d300bc0198035006227544938a090e3a54cc4458801105a071c23a82c28b8f180c2e38a03295e275438e802f006600d419b8969141a528c97986450822249c50482c3117254ca4b4c6911192228c50c980525ee27ca2e3c6030be652bc0198035006225a43bd871b0d26233c44488a10b8e01942d385a90b5618e44ec8a1f258e149c4fb496992d2180c2f98a2114ae52bc4ef992925ee289c4fc8581111925a62f9802f006600d401894a325e618e42088065113e20a4487c337058521f653489790c06182c3068a2912d2180c5118a170be61d946fd888510fa29244fe487d8eca180c5118781142e182c30685f3121e00d42a884ad0a4e132c4f38729131e263444f889b2806236443e8a5d12064d3c52986bf0cae1a645178221251d263e50b867300661dec3bf8a53132653f4115898f1c7a4d2a6fdc5a9006a00c4461889d11ae29742e38a530efe29244c989fd30c653f2514ca230eca19cc01882b1066e29244fe84cb095a28a453983410f324d2c841497992f229a2348c7130d21298e320802f006a54cca58939694bb1decaf94a49a5ee29ca51dc6391bf528a6a398a728a4f00bc01a84fb0e2a1604293497992f21e224d3c1f103e601d24bcc6bf12f2269cc4b8a729397053ca2049798eca29cc9c894730f1a272c4bc83cd06a610fca7c4a0f88220b0a4c7c033006a00c48358695216d263601a80310be6180c2e385a91445258e1a78962927726344fc834f2fd2607a348c033006a1b04348476594c61d945148a5d325228ea3b2c765141e18f449d47658eca24ea4b1c5ab0efe60a4c0e83808ecb1d944c7842312c5263e52e8765318210844c747fb8ffa16ac44e98288ecb29749c68a0f0ef6292438f876315aa1dfcadb898e8ec71d943b1802f0062060c0e2967b0ff54e360178031271a07143fe889d141e4e5e2d59828a71b4e3453153958702509c164538d83064e4456a53838746552a9c0c25b04ba01cc01584c6911b1e0425687350cae13fc2d6888d0abd004600893c28b9f00442e745ed802217b26a2c0111a894df600894e0a6c700449b149b5802226d2554c0111551113e008844e8c630044318537b8022657a202c011080920de0088836a6f30044cac5377802264b29b9c01130f9130600884c0a6bb0044bca531d80225faa971c01125c50b0600882c0a62f0044a835315802262ca987c01132694c1e008986aa5f30044c0d52d980226182969c01130d94b2e0089762a5230044965528f80224e5a93ac0112c3148d6008939aa447004497c521380224e028e6c0112db1467e00896dc9cfb004473e51258022585288bc0112c2537be0088deea1770044b2c506780225182820c01124e93f86008955e9f070044a2e4f2b8022517a75fc01126f50f6e00883da9d7b00449fd4eb780224f62475c01111d53aae008938c9d5300449be4ea380224dda483c011120d3a8600893149d3b0044987402d802200b203ac01100e939d674e8e7524a2147491f4e758a4239d274ecf4f1e9a146c7a44bbf977e0cc45b34e9b89a221fa28bc0950a2d3a663019851154e075c0e8996711fd3a5e12d94ef04f61e4247cc6750efa0d3447c4e8f83e24a2212bc7430e76095a502c01109e64ee210ac03304291a36399868c935f0114502430f935e0c3a006c26d001910963be842497db195c5f64d0f8066343a744c719308d3a163c9983a9537010c54d4e838ede25aa4b0c58112c139fe3ce94da9ccb1064b374dc38afe370a65cc6831971392e28299769c931decb3c456f8e8a15ba71fc719328138a638c94c69c0f18fcca34a5b8efe296a52ac41914a937c638c977e9437055450d423f89a208fa189c199062525161ae894481931444064401389d2004a6f3c2612d51375e07695c29b93112cb524db78b6263a26c7c649274505361b3814c901705744054d1f8f32488a643c4232e5917a63bd85e8842b0d3c10a4c1f8f2a5eb2346c7170d192a6e0fb8e0695270a94ba84a758f265e9a538c63f2a5d29aeb39931694bf1cc4be44a5b869e63b252ac77d2d09293e38b8a92949718f4bf14a438f26604222bc457246928f621e942a946f012c6e44a338872640a516c7153031286e07d8128942b1a54508c4832d2928160708de68b07055407d85db13ae160a4ffcc3d26422e4459a90671b3527eea89954508525674a9446eb8dde1bac3c985ab1a3e63522bbc6f30df215da4fad1d31fb627b62ab91cc8cd34fb4b0b85092bf252d49dd84e709d24c742a386690e525b1215cc8e305724d22165c1f7059527a6219843507fe0e524f2c0d30fc25a8a4f0c9e11f1213547c149e189a6137c7c249dd8022321a4ebc7db10f602ec00384ae93a31a242de8c1e871b09fc1c696072b35273623c849e93931994ada48e7851a0ccc4738aa52f55270600887890f1a0a1ca6a49a98792)) (q (ReplayFast.packedGroup 6 0x532c379870329a24cfc3d1869515952b3681f92b90c992b2656492d4959717c41748777072a10ba564c1770d3e0e24563d8972c952ade3ec8ae0952f2c94572934916052a0e57b8855152d27de97b8a828ee31dc43ba877725e20e1c55b98c125e627da55bcab716691efe1488415282a1efc5274ab7870e62b22f4c35d15a20d7456d8ad706ba4bdc5648ad9295e2b1c2c09929159e0d6c55b8acd15a62b2c3c9834b0c7616ac2f4878329962b52566c35d15b24bcc1c1878d101a17cc3018ad5111a2b329dcc6d509d64cfcba253a38de61a7a9cdc78b0da21b4c03a41dd82a207729cbc197330600b29c6c5ad29124e629b8c6030cdd39fe2e78e7ea69f1dfca9852c98cfe57ea961cea926e1470621592cea37319ac33391ad82ee03d44ee516b8e7e5432008c047002145660688582926b13bc74889350ef112c623d886b10e656cc258514789a6596a85bc1fd045942c607f84df0b85059e0b0816502ce4142456c2cd05b615c2000c041115a00042e1506f8d2a3a445088778a0d703dc27a859ea0d303ecb40503f82f2184255cc7370cee20d4c179907157213ec55d4f378cfa1a7cb9b802703fe55ca787c581176938f6507866c9acf359c97a8ce69bf7084ca2994112a15379e322947699e32c74a578ae4979b40fc89081ad1e1d17a63bd86750bd2203c2f988c929864d225c4d1c1216206648ac4a5d804629725c3c20304b12e060cf819921892dbe5e48b6d181e4dbc67b4b6b869e0d4c6004b678746213a5b2caf7152e0eac55d4b5b866624da5a9d72126ed2d0e0d0819b20a92a1e0748074944f56845134a6994d23e4c77981a51e2d29a6534916d03764122534c1a103524312531d61b03ce0784073807494bb00841b64a578c8a19aa529c09f0e2e0a4427e97dd03061d3e45b88bb110e20a49db85292f561d3c60f4a4d8c7a28ba524c04b04f601d2517c34f0b56060cb3d87fe89431284c5b84a690df16a443785c8931326243c64a2b83fe08ca514d5a10ef2289ea60819694471e94510d41f0c99287e39987310e5e2f3250bc4c3096e5252509c1b90366417a507c5950b2601d2506c6f90de64fca504c77b0efe30da4c4c5ef13b21e24261948e92c7258c79291ad037241524b1c989035e258a501c581179527f6571858115e527e63bd868e93ef0d7ccc2878a93e716045b749e79ede42a40d691b880cf019c64249e393c61d6c3ab916a93c744fc3aa914693bf1d5c92948cd98462ddc4668ca093b7648c4d849d9b13a1e224eac035006600bc79b49c7997a31d421f8bf0937b1b2cc9b49b796ca2dac4818b6693634fbc6ba49a1a7a2564c0cb499d80e601bc3084993988e0d346044425824e10924c7c35d08525b224c6d34d029e37ac1e44989970242724c3d5a9264e5022117c35f045d2616102870e92db25b45c449838b5e4c2a4bcc3d70f1525b6a658b8728e62d0c4b6897927222d6a4bcc335126e625c5a945138a264df24b6d39116b6105c543496980d20f824b2c6c12a31258e82a81b31dd1257e0dc8f2092b7095413c827b0f152566249946f2a15255e09386ab813e29c21d7c3af0bb61aaa038c07129d5255614082870729254ea738d84927f6194226870d1d560934b8347b78f6e078a49dc34f1cad21f6129887c926b120c25145c382b617f49fe85c2925b537496247d3ad0e14743e949278522641c42d83f2924319f43bc413b99e2049cc104009916e22ec9db8c1e800b098c00487d90172000c002813a923b05d4ac749158a1e4b24b78990a9223105c960490f83c255dc0ef487d8e7a1af425f80cb089a0cb415482a5263a00b40a4980a905713f431f8620901b1b2c3c547ff913620e43bf812714b657fc2e243718cea0dec1b897810d251feebfa97be8447088cba147b984ea60b23dbc0c500e91da6cbe931c8ecb1cf4c1b938b098609440a7880d1f0617c23b1c0430f6e379a2e3c02f006600d4018906f1dc21504834452781e2167a292c27f07c1071e3b2887d038e284c3b2887d038e149451585c712ca00bc019876313c618ec7148a4d25e654b420885268ec74b3c208842b127e271c348c63d0d2114ae01780350c7613f438a852b272d171e2928a2b005e00cc01a83370e2e171c4f18e292fe2293444592f3105a283a2e3c02f006600d432492cf2946104452682c328222972293c93f0d22271a292d92914dd071e29385c7295e00bc01981c70e4e1c7c4ab895f1c52256cc94896c838f52bc3d087a30c72191420881c712ae24444ad869112aa10a43b18952838f1e8c20887a10c8a18e4a57802f006600d401898c12a5a1da44ed8989125a26f43bf834f070220fc42088870ffe228429281c700ca15fc0f497f88ed3104401980310ed224744b189148ed3104434889b113061d8e3bf871514c51a46017803103061d8c3fd81c48b8f149c01780330062256439398c12a5a1e843d18987136e18e43228411069e249c50481830ec6608a293c5c70a4e108c49345278b8e1da43dc802f00660cdc16188271056230c44486910a4d1ee62e394af294618e432289688a4f149c4fc92f714ad1da6a5789d48b8f171ca57802f006600d43b48337121e0b0c3dc882713b6230c3228a5d2946277a487d4af084624823dcd4af005e00cc01a82c3104e230c44e8a5d13be1c7ca518639272e24843bf8763130a) (q (ReplayFast.packedGroup 6 0x25426ecc0451bb13b4608881509d870bd417c8f989d831d6c7c74e2788fe00b2712c75b21853836393968d05d137560bc958e95571e6c3cb864e8e0f38347128dd50e0e0e4c713840d06ee068c5558a7d07ce643a748c4d927e938ee2ab8e3b2bca08fa723c26b04de4792700ce011c8e09c413192029c8f38048f68267243d3806132827304de47ea6bbc3b931c934360b7936280a311ec02848f795ee06cc47b4c1380565cda608c75721a929f6aab8aab082a29f25dfc1a3034e3b7a57bd4211c8d2b9624580593172467c34f809729a21c0c15494a6800b0bdc0024acb8f160f1ca6881fb0d3d160e2ae8582959311cc77249e195a22c0454f8b1315e60a543fd49d588e611d483d48179e3a3b7c77b8f211e3605541d1826506f2205a3f2cc5115a60f3c60947d3a056435c86e96df21b113568288471209d0a8e0ab8155209d08e6704943c825b3bfc2ab8ec2802f0004a57947328ce56c43cb86fd2bb21cec97b941f08221c943d095bd0f5a625c0e9844b03a20a8c26a878d047238041e68dd72b8614dc06789e1002e04b476b8f031f223e149d18eee825b04b456985590aae3e1a00bcf011f123bb400b8f8c89ab0004a5794670e021c94a1e87e529e10a8e3d6800128ce026415196e70fca5782151c7d301320004a5787ad03a251cc0e9989728ce56c43cb86fd2bb21cec39287a12b7a507c28c878d0f12408474882391d2e05dcae1964b0a6e033c1b782a309aa5a5c0d087cf0fc660ac50d8161222113568b2916922c23f1c86984d515011f4e04c8001295e1eb40e8844b25ee51cc0e9989728ce56c43cb86fd2bb21ceca0f84112b7a14642bf95e1267e1f943c683cd13aa2b4c2ac85550fa527562f789d515922b2c569cd1d191e2f2c1d58c50959715fc2ab90bd0342458a564cb0b15e62b446788a7b953e213455f49d5825a409a3f2c797000252bca3386fd2bb250f47048ad315951f4e3ad8ff0825b17cc2f787d3025a3f147d985d58baa42c23e9c75b1ff104b62e885551a1900063cb812d000245643c6878915ca2bdc0bb828725ee51cca3387ad2996380437986fd0f4607449a585ef03a6625c0e683e111a60dbcc608383150a1a7c36c84cf0fca1f4c80a90111f863e8c7d890190ba206846de47d38bde14743e98ff51f6e406c81385db177d1f4e28e80dd0fa635dc7f88fb30baa2efa3e9cfcb0fa63ea23f2ced11d823b4c76d8c111dad1f4e9fb85bd0006002c3e944459d923e6c0d08fbc8003649c00093c32b7a1114a4c91bc888b00049e193c884731e343c4828702ee07d4a33806d0de61cec36c8ac90f4500063c68789050e05dc57b8ae524da0ac4096879728e6519c3d694cb0de61bf470087a303a241e4222836f07ae0e2c1c19013150a073453d869f291e133c3ad800121fe43dc77c902d219a0684b2e400193aa035c11c90632106421c838815b0bae0984000423981ae00fc0aa80fb254e286c15a954b0fca4e7411c91f727ee47c2936c12d0f2e49b409c927127861e343c48ae515ee05dc14394670f5a532c37986fd1c021e8c9a585ef312e4e440e683e131820e0c4fb8a850eb64a9c9e053c38cc2649a938d47328ce1bcc39d87a32b624f0c6eb95c327921e2493894d0a793519c37987a12b8601b438095bd15994f0ea3386f30f421c04ade878d29322b329e0d08321023b8c81c85570a3a5642953c0d7254e3d2c7a893bb89a64e8e2aa8582a54f068489d9145227a1364540529b9e8641ec0d09134a4db4a6cc93926d2b86597a936c12d0f2e1984a3387ad29961e343c48ae515ee380437e8177039a17dc1439897272207441f085ef318227dc3ad926ca537649c07980ed00d201b40f995bd28ce625c37987010f462b343c688d314f549c6564869514f549b677c902d034243328ded4670e022b32648cc91014144367ad900124e249b4935910d212904b6096915982f2649c33095bd28ce1c040fa806d159904b609690218f1240843658e018f1213ac97b87ad1c020744a2050218f1213ac3c694cb291d04b657b812d315a3a463c68789050e05dc1c483e120423a4499e915911d21eb28acc451079540863c6878920421e7c34a8ac8a21b134454050798f1a0e240bb8789050e11143d650218f42528c3d287270712581257bc78d02ee1e24aa798973182592a096cae50f121e343cb812d15ee01b4b289013076e0ecc3d587af150a4e8ca685013a8e6519c39d8e969f4b16fc29081bb15b92bde3c6878902ee2924a569473312e3a5a572c0f3158f51ccae04a898e4e0d22096ca7b025a0dbc3c68177158e1e2253dc78d02ee1e243cb95bd28ce1bcc381873b0f460ba40fa8a7b29a2592c56483830dfa2a16bdc8778825b1e343c4828702ee1e5ca3387ad29961bcc38186fd03a21e8c6b282e9080e11141c18779237a0734bdc869f0db2133c1518a7f025a4a6c7c49021254e4444540c55d22b129fe91e928b0dbe4434809929501aa160a151d079210a41b47768fa520860aec151412d82c216f42ff88ab0fc2562c09680fd21a511161f08445085d29eea899525085d27dea398a8513ee2a2453f8a81109a29ea569d2f728e605dcade84ef207e1eb4a1e94672996625c0e981d100d6016407686f30e061c0499f83e129de1e8c04b85f107060e24567c2071f052b2e07980ed25ee1e2c0e8844b28ce) (ReplayFast.packedGroup 6 0x53d2933d70928b9474e2a380250a16538a6dcd12323a6472c6dc90e488c719540df89fd08c5116698c926708b12576194963d12b9025e2858096a7e70d74c9f51dd83be47740f1431b94920c6c07c50c7a5fe2e1c1ca4f95a7e6431c0d68f94a8bf108c5b053e7a7ce4006a2f81b503623b8a6e8cdd120013bd66d6946f2095268e77a89a303363b8aa37c1ad1e313dc68aa90ab03423dc24b9c9731fe551860cc81ad1e213946728911ca8bf3d3c0d69088a8bb1bd43828544a8671bd4382854c845f0e4c1178398a8570ff42195127809246f40c9931c82371dd43b9811a9a0f068c89347078eea341c3835429834a448a8eec16f2bdd0dde8ef837b06ee477293fd00724fe49e488385832145486e90d938323f1509e02f805b0c2144361d18004a20b44348825425861a0d1aa11c743068e3b9a781c0411e051f5e4bd87d72d41508627796e880df01cc037541b9b9218c4a0d843106be0e52a0dcdc90c62087c218541980da01a430a46dd89ee1b74037c06f0c2949a6ad595370c29480e315864ea12b13bc24196ac9eb742540d68f5a912f3d340d690848b1b4e743e287ef112e16347db81ad0bb546f60b78ed088bb1174934425783f6095a165c2cb01b6205a53fc5bf14fd4586a288548a16b0b6c85a4ef1a2c246f48ee826d243d2efe90191d095ef23f4823819b1de123de47b8af7177e61fc81b4ef5934640e271bcf0b035a40ea6e8d78b1ee206b48554dad8332066c77a4dab8de61c0c37e98b905d136a671b8dad1ba236a40cc8daaa8230a14543540b9e5206ec8e84b258d8e1b0c59244659dda06d485f446388ca118a9f3d19727ce413a932d0c9229f494c8428ff31e9a491454090faa23309dc5c3506dab420ff4c6e4f39a0da45e40d68f3888d344649328469243d3cb6b5e80ae9e47428c0cc914e9dcf1bccc6541bf9dce3c8c7968edf037e4172773cee7036606bc0db8ef09dcf5e8c0d881b51dcd3cb60de979f1e593c8e791979f20a5501e22581e4a00346ec83081b91e61279680089e4a803418479881a122554ff627484ca85c30b4417053fb83423ca29fbc3cf18a5499e237845d24cd4fd6394854aa7e706c40da8ef4a7df03e49e853e783763c7a9ecc1bb1e61365e33a86771b2d07f60fe82329f330cdc7cc51dfa3be483c1bc907c945728ac9ea8920903f1be440f528b89ae2a02904d21d226a3fa4040921a8faf137426b928a85e702e417b82f924110ace15982f30fad4976bab925c87830f04101825c9c9b3934826905106ea414a8fdd1fb20b10b2e88d904f231245c4165917e9263413c4989188a793474c7ec855d239549c6842921706f2478a65fccbf1b3d47ee8d1837922f13f9e8fd9058911b2f445ef8bf7111a2f9a021c045008600fc7f34eeb85aa0d0201ac031006a00bc7755019a03249c29e0d29f09a24a5a9d1d1a304d645e2781c0451e0527964f2902b02b241426c9c6d5237a364c90f9161a37a458286cc0430082436280cc0df203149c680c80e301b63ca28f8c031006600bc7705181a3263c7c8cc95411f9d0ef610183bd06d90e962ba84e923e10e7e1cf83a523013a8e93684c684df09bc13191808237046c751526d8d02506a76bc0e5010a3b5a901d1970eb247628fdd1872346448c165917888cb11949308469242d47de36e86d5050261da231d1932346118c8d951f18e8215e48f4c5750a1a13224bdc0e103de201c40487c5135e25ea877c04121dd479606f80e124a93f2e06f8fcaa2b3456482c517386160d027c7cf8f1f9540060ae900084d309a413791729f1f038c7c751bd84e209a4137916523d1458eb49802b03f65aca864d163219145d68ba924309a249328bac4dd09ae48ea8b4c0cf0b4a40628b0d16522c128ae51582330d061de28b2c25f2c7238028b1c4d909c2490a8b0c26b04e6479a8acd04f0eb24182232c46508de489a88cd7d908ca48b2877c045008643ba888c04b04ee01d278dd53f1e353936726837706f245d2873d0f70a3a43ea722c1671c8927960af815d02aa4372189c9e5062540be81790849b271b243628d92950f011c54350d7819e034c0238074a1ab012c03a50c9a4aa137491e50b19dda1d5477a50799e521d547985069a19244649c1911ca0670e8c1ea502fa42e43ec9c191f481a3034406e8ff2a04f1d5488050219fe61d547fd501b9ea61d547a645db9df23d447a585db20d1406680c80d901c23d3280ccf1f01ba464a7d9ceab25c93b567d98fcf01a23c7a069c0d31daa037406b8ec49dab3ca40688fd881a7036407080d31da9087610e839488b3485c22c9230a02b44ac3aa91229bb349546ec9244a02741643aa9060a003058c0ab902e9feb40e484490851f3602048454fcbaad6559c7f94fc7a3261d548cd4fc5a11a1d548424fc384fa0a0c1ca4fb7a1163e6c2ae90829f6703640698ec89f6341ec83f8459209d0bf683882fd1f352cfe19b8335167d3ea61af8361233e4b2c2454fa38dee1c242a54f99866a2d1259ec337066a2cf2648d0951eb64004648910488d711aca2d4f918e7e60da769c15d1da5280e5018bc29f1f03547ec4f898dba65b403a44e5809a139403a42bd9e020af48834f8781f201d27c2c2bb014d3c0e01f8fb29db7035406d8ec49daf51cc0664c9180f23242769c16102aa439a0b2c15702ca40ca4a8c337066a)))) (q (q (ReplayFast.packedGroup 6 0x1c0438186f307e6069c330865f0bb61e8c47b86530c6e1ddc2068dc721a31834a3993fa9b8f519c379870305d63306a65989713ee29f4a2d83370f0e555a2edc3f3034e1984306947327f60fcc0d386610cbe40643a1947324f60ad4a6581c70c1a519c37e87030de64bdc9fe8799312e4e44af4842f05620ba446993410f1655e42ed94a1066a54ba2edd0ef13ca3dc40f78803100a21dc3f493dd0bb633040508dc7014e001c8ad90d122ba16048a345db8eb6176a7b8d40d1d223dc2a06c75b209d3a463ad917f23123c7c748918ea4f70fcc0d386610c1a51cc93d93fb9e9e03a493f52ab88e638de71b819b03323b9293fd4670dfa1e64c4b95e903bd49ee1f981a70cbe198459e52798c1a522c16a8f4f0f161a7ca684b3d9dda23ce3ad91f2834f0fcc30594670e021c0c37994cb25ee4ff4a3987ad0c661e8467588f3034e23dc336859f01ee03ac175844b14fa4024941927b2452157459e51dfa55647520d3d2f70b3a23cca3386f30f421c043198ceb07e61c0ca3994cb312e4e440f981a71b723d3e306860b285136e617589f727a6609a0d3d1d50eaa1d6c0d397831e9d23cea3386f30f421d0e3d6844b08610fcea3387010de638243a187a30caa18cc1f94743a5ee166c4ce8e0928ce1c047e286550e86005c3cc86fd23be1de432685b70c361044a659473143e4ff43d68437312e112c8ee9437016e076c066878700ee279447989fd2a6236e2479c59b11e63bb6776904328c2448a776d27928c2066c7765279a7f64162479c067181a280c3ad88f324ef5034aad4fc59c12519c38086f30c661e84a1e8fc4a3bf3824a3387010de61ddc31b864d0f42477c1f9d43d07e5477ea3386f30e021ddc31b864d0f421eb41fc843092f7100c3cc8451144d225e93c927f09a249da328c89723250fce328897a8603019c50191df07e6216c41a88d918e60c046c455678d3e1b627e2cfc51641477e033829514050dd61ba91dea7eb4fd4812555faab23f1a80ad01521f5556676081ad1c4942ae00d87872155555e913954b8eaa1d6c916554992425db292dc4752191312692d95151ce92f0eb24878a96b72f0c6428cef16b63122aa0c78b25e2541aa9fd58d05be5394a68553d93fa1d6c9f34dab8e061bcc1748dab27a954cea50953188ea54be239921681c7037407180d71d913ec67d881ad1e8e116c7a14e699cd24622a95c19106d200b2a1dd43b0c2142aead090ab1b85549e1f395a0aa4b33cc50154ad92ea1e2a9e0c78b0ef205ecaee51bf80d60f828a1d143237d25ee0df8b208faf25ecb5087d7278147ee498875b23f506f60de81b7034a447a9fac75b2041356e23989908a97151c39294a30a96141c2514aff9ab62bfa9e9ca8d15b14e0e1008254a6a73c7cac48fcea4a324c485851e78e520b4c38751e3a3ce1d548f151f393464d4a1bbc64f06ed430e7e389e321860664a5650b1a1b646248bf9383209d42262dc89209ee31d6c88d4edd8a8e573c39493f505d21e842838e4306ef37b4834437586ee41ec1ba906291fb23f452c819f036a3b7276dc0df1db53c3685f875b211106e60dd81bd1e19069e7b881a7209606e478c41a78346069c8584b839706516a8cbc729053e0ba27e5c6f332113e3e7e58f8e9697555c2118b4aa227494488980d520453f8e7f1855723e5225627793d30c21192e3aa875b2486493444a8ffa800340fc00084f70c96465aa8ac4752941541e3c583b1286d5406236846723110ef61de836d040a0c9aa7fc0ef26b20174031542980c601741a352ab8eb63d3a8b3d0c10eb650a48b3511594fa516a889d11324a142ae0778062a0f3009465250278eb6409a80dc19d033242aa760d01b0eae3b0280ac7572229404e83c90150342404a8e8c75b25553f1699b8a589d5b3ab48e84e259f8a1d5c71254f5815e0b8c04454c787161e2a92dc75b1ce9465e99b9069a4b641a2679c59b066a39d46794ead8eb6465a738c96b0dea1e8499b8e710eb63ab256ec5bf0a362b72a50cfc723261e1ca635429a94250a482c48958a3a2252a75c2d92ef5496e3ad925aa9c713cc2d2474386920d1c3a1950c92cf1de44b3878aa9c30cd4b68467d8cfe19f4a768dc2a9bb11d4a6354a1a942459aa6dd1d120b23ca47d291c6a9ab406c7e28fa52479531e23891a2a04b3fcc3ab90249d23099474854c18c9a166c8608e7515c5525623a9250a5575254501525b8eaa496a834d2510eae4aaa728ce5120d13f9e074806293e73f9c79449b793e626daa4ec435086664bca6c835d0cfe5272a56cfc50eb23892a53c3db263a1e2c52483c695ef203497f4a5995ee29628b3d167217e06648e854a18362067c821549d9b86255436c50c393c63f1ca3781990eae430aa4bd271205d52563aa8342a9131b3c03a4e6988b646326e1d6631b861d5c7345471881610caa37d13f210a06648c9545d88c211cc90851d5a17e3e2c0d091669f8f47547e341b7836206dc0cf903c870f0e1ca5c45db8bb63b8a8bcc6b1078d450e7b981ad215d06ce8a1945d1dc606cc83e5143a3163c7c0dc904e9fcf3f9c15d917894d7151cae7850509de29ac23f85729e9f3d3c91481a7228549beb61930100424772905d08500623762889d11324de482c811815982b24432a2ec1ad035e3d1290dd089243643f2189d13f210a0c4c7f95319ae12) (ReplayFast.packedGroup 6 0x375428c841106de1c0c37994cb28e6287c9fe84370f320ac4c608427136e0cbc77595372812184497e8f4f2e32434402c80cf0b3203a40bf95a1251e56ec0cb89490c7201dcbb696ad0d0a371c35f87870696086c2f483f110b623644628753025a4f243ae84730dca32443fd8b16825b086c4f290ef23e2160c0f7880527ba1f840528585025a5a8450d8ee504d63b823a9ca831575086e3a98f3915023f649d193c91e522b849e2821a8ea727942c1847307aa204c2698d0f24023cf44498fe48b0727948f88583102e02943e78753134631ac6228c7b18aa281c5d149a3a1de0f444d184d30f8921463cc816f144d0c0e3ad90b085131044089836f28ce1bf497b94cb28e6287c9fe87ad086e1e64144832f1dd656aca9b8341281259dc3088a4f0562630497e8f4f00d6033c0f980e91e3a4344329862b02fe1de4a56834b1d661afc9de8685060621442f483f110b6231454b875d0e2a2ba254bc47316ca1604574485193ca2144540c4731eb5214623983d51026134c6878f3d035a41ca409d065035a3cd21eacf59035a424a181c3032792468c872918707463152181c81723e2160c42889e521de0c0c1ea89a309a61f04409821b0fa641348bd8a811f99268e8c283a321c52146135826522dd160e86e84d323410c0e428885310264e7410d84d322ed0a2608994670dfa1c0c37987ad086e51cc97b94cb0f324e444d1860b0c1a26dc21980170f4264a477b8a4f060625240bf81d92b42625cbe180f90b72065c3bc98b9004600649e883832736097414486bf0b060ad44fb85e929be216ca018ab9152d160ea6592f727fa160c5adc75b2a29160e80c8583164b11cc4ea81ad1e85160e8e28cf286071eb4a3386fd0226268c3068a4f2722532c37987030c1626dc219801725ee1e8477b901908220dbc2c18302949f1e64513d5e72bdd0c0e3c5801728ce51cc59e82b5060650241ad83c70502095a181d2f7299651cc50f87ad086e49fc05b89f7051a0ccc181883110ae20945278209072a0d2cc8c85e8936f0ba41c4822504561b643c549a3a722104408994670dfa1bcca6592f728e61eb43cc899d0b36268c0bf81d7144e1e84c60946b0c5652b43bc95fd31721afc3c3834b04b626dc4fe89f7066e525a4dbce09287a4bdc2cd87ad086e51cca6589b714fb545432849b780ce280c1f8885b11b226dcc7b8b5a944f268c704943d133a4e4408994670e061bcca6584330caa29fc17484f72919268ea1381131f8a193490994c90b6a16dcbe18e09287a4bdc2cd901902260dbc3d691dd03b6160ca6592f727fa51cc4ce989704b643bc01a8e09287a166c089836f034e27f44bdd515205d160e3c38fc713c658a471241a793ca3bb47b8875b1345044e08987ad25ee519c0d38fcb0e061bcca3983410b06587c13e83471c26114488647439a5213fc6be4583834e4bdca338fcb09de044ca3995370c2252bc3a141159c861e2a089d2f728ce069c7e587010de651cc3d68799022607649c881150a6e25ec0758633312e0334012802114ba4224bdb4115a722069ca3381130e061bcc08a82eb25ee37543d681d911ee3302089d4670e061bcc08a82eb034e1eb497b8fcb0226375476a8a270a6e06fc9c88a7d28ce1bcca6592f727fa625c4fb945b066e1e1c83e90f3244a48b47f5922b28ae2c942c14a27a722069ca3395bb25ee3f2c6ea8b830c861eb408994670dfa1e64c4b81df12925db45138dc69707519c38186f3022a0bac0d3941f25ee3f2c2778dd50c2205ec5c14115a5ee519c0d38fcb022a1eb422591471c1252bc21851478f5a4bdca39844b28ce1bcc0669897004a5db488680ab085d3f2e38086f31f96152432f897a822b4bdca3381a71baa1bcc3d68113022a14dc3d08bf503bd3b6e19a8a989dab3b6c76a510d8d2a515a4bdce0928a104563d68113034e519cadd897b2219044e3cc816f2bde00a408a81132a9125eea3386fd0f5a1e641fe8431289625ec4a48dc72ed9443697b9467034e077c6eac7010de6408c7048dd522c1408e33086652b75100e27794cd24da5f0a0d3d023034e100ca3995ab2a6e443430850dda35246847e890dd20a22a04790510da996625c3d694732a6e522c1a0844b28ce1bf438186f30f3244343d1878b325249e44bd8a84a21b2fd432982ed031e064c9ea994ca0471eb40d3840328e64bdc0e68f1dab5654dcb3b866d0c213bde32f859a9d8b3c847628ef7221a3c72201c7ad034e519c37e87030de6532c3cc902309ee56848a384030f460ff421782e905021b641108dc708a20db28add4dd0ca1371ead08921329a18acb9f4403a28e408c6e387ad034e519c37e87030de651cc3cc8402a22b5404a2d44038f0e2fd432982eb0c561de4201911528ca06ca8a3d4670de61e8481187871b8e069c38187ad17ea0bac0df844b222933ce8cc91911f9e413c2c190da94ff1eb40eb94cb25ee4ff4a39859b112a07647e390692a4a33cc92d8e2514fe2f5a811c1a728ce1c0c37987ad20461e8c3c583fd02f610bc174845111a5408e6e387ad034e519c38186f317ea0bac81186550cbe3f1caac93911981408ea3387030de61eb40d38bf505d6371c97b81bf1642182c306866d0b3e01acc4b939107c244526e3d5bd034d2236329866c8bb71574811400180021984675906887e70cd444641a7a8ce)) (q (ReplayFast.packedGroup 6 0x44cb04408180020194a3992f7182a077c04394670dfa1eb422583a50f320204a2597d68103519c1d2800101020194a3992f7182a077c04386fd0f5a112c3cc83f30c865f5a1f9c799074a519c37e806528e6000497b8c1503be02042a08e251f8e3e3ca6593fd312e2674327862b12ce1fdc590408180ca519c1d297790cda2252032c0010c6e05e41d280650c2e1854277977928cd019600080ed28e608e47a794cb074a00043d692f7010208e40e394672ef213bc38096b927fa0734225801708d203b40bc989728e61e642f980650f0e292435c825f05021b4c508976d004a49b4b45836f05621b743f187d107e6421481781a5227d1f463ad8ff52412057c3e847e395f6342431e8d188fa33c0c2c385851fc64e746878853206643b235cc001312e4bdc00b87ad0896532c11c80ed28e63af433ec67d0d711b76889875b1fea482472387e28cfb28044be89ab144a2134530408189e61994ae240658f5a519c38096b929964bdc9fe81cd002e000423494730be6278c834806515fe2cbc57d84ad01020fcc92240d78eb64d1c810924d2202035c9dd43a580022b7c3e886dd312e0004a658799280e077c043958d2de201aca0c8e0901de0e94a33867d27fa1fe4c9497d68ff3077cac6806b2de203bc067972b03ca194c31587f90f0e54cc3ad830308e627547f490f1242a4eec90e47f98cfa259caa096ec8fef06bcaa588968fa3000456f80010dba1f2c3e3c7c71c111b760008637000211a4076817928e6532c3e889b300de1b7430b86152c6249a49bc84ef20d23894ac680af00ca008c3188ceb294659ac0c58add0b7e373494f47d1a8ce1c043d681cd0c661bf497b859d0896005c000846901da625ca3994cb0f32309405795af19d6009401180211d7a09742dc825f0fa21e1c142877914ba0dbc78691130fc71d6c90490fd23f21f5e07d8b668fa351cc00095af0c16005ca3387010f5a07343198ceb25ee16740bc94ff20d11f2eac681de88d711ac88a47c781e219b231bc6612b5d11a6a3981d3057b1f1c60a40659c4a41a40d289e2800351cc0009269057a00040328469295e2cca032c0650002532c36e86370de1192e14f84328c6f557c32f85e9a7ce16363ab85839f2a47649ec906080cb000430b82bd00ca56eca3344d7a3b63f742ae91ce890713ccb3b446980020d12231cc1121990cbe0c58757247902063aa875b268e02047fd42eda4aa453c26b924481a3036c06842bd8002506419782ed299651ccc4b800100de1b749349699057a3f1caaf8b3325e659ac23442ed80025064176832f89e64bdc2cf42eda99651ccc4b800100de096c36e92692d32380415e8345283226cc3368ec11c4a40647e3955f005e05740f7880505da64a419791bd08c61f1c0ec83a488c74ff4c5290ef08961f5c4a497c2865f05740f7880527ba4e444f18dbf2c520dbc158842e85db194c987843108660dbc1588cda857b51cc000926929961b74a0c806f13660d140bc86170cc201d47608e2520d213bc0dd8fa5031659aca518b328317490c3ad92968227506c987843280cb000403240bf81d6167a032c66126fd013e4bb84308003044c05f83dd0f0e05eca3386f300ca1e8c1b786fd0e0651cc97b87ad0f32112c0008dd51f9613bc308804f0682062c29b9223037e251a0c5c6fd2b76435c3218fc71c4a58a44f181d92b424fbc0cb404fac3e08ac49a40018f5a112c08980bf07ba05eca3386f300ca1e8ca9494cb25ee4ff4a3982ed068200040278ef7002206fc4fb93d3066e3fac91592250aba2bea027c79928ce1bcc37e8113017e0cbc01a80010f0e51cc17683410f5a2144a6592f727fa0194a9494ef21de0f741b790191f8e3b04712955902ba58a44f181d901f2013c75e87d712a201543259264809f02fc3c3811328e60bb41a0836f00023f1c80c8e252c52278ca3386f300ca1e8c32a8a7e80031e64a3386f30dfa044c05f832f28e60bb41a0878700ca1e8c3d6885106de4bdc2ce81cd1d8238944f1804f0c360002027c0fd034201ec1a0818b0fee1fe43f187d1143604a402787cb2d2e439c3ad82bc865f1e1c27794cd30f24bc434c42ed8f5a519c37e811310a24bdc0329473017e0f740bd86f30f461c0c3cc82eb05da508cad59677150e4bc470480f30cda077c3158652817f4bdc03294670de6044c3d18399072607fc1b0878b299613dc14086d90d2a3f2c38093fd0eee122ca9487ad29d251cc115834106de1bf44289341065e118c3068703090601d401680bf03be03e49718ef719d606fc6dc4483868225440d993d328b5118e2cd8462865f0d042ce903f039a07cc33086371d7a33ac4a891df24350a263c383dd071242544b3421bad5e3eb20a9d93b0eb904b6c5c848302290196a39812d06824bdca3387ad0dfa044c42882891f9613bc2468dd50a3210441b794cb27fa17ccc4b844b0866512ca579479133a3824a2886110c72096c80c815302f61e2c36c869500ca29f44bd4065872a47c487787ad0896625ca39834125ee019410d81d906060cbc2c298870b1a3edc7f181ad04c23cca197d4cb310e323c5e58d1d126e3142181c75b2322134c67940658f5a112cc4b947306820dbc21b92f729962afc2f489f7282a0c0c42c8b0113c22274b14806484370d04479412da5ee519c3d686fd022621441448fcb09de) (q (ReplayFast.packedGroup 6 0x1afc5808b1315c62c6c2d58e348a3f287c04092f7021615d455c84e90a9502063788081143e042c99a870b143e181c8e98fa324ce573c2a380810a3e042c99a8edd008e51c421a81db0259020650f810b2946204c2a38081143e147c08586090ff2039c0fa47f99026151c99a863713fa536c23a94c08a3f147c50f810b266a1fe4385d3370e162c823fcc51f143e56eca338d908a3f287c08594a31026151c28f8081afa60204834832f8ff227f4197451f82164cd450f8a97002e147c3858b228a3f204c2a38cf5149e11c428f4a979026151ca51863701f227f454b97d320d21fe4a6a875703152a5e40985470c6e27f4a6d88f3292928961408206943f042c54b8a2525ee03d450f94e2944b2ae454b454b82f2152c30c4a118f161b4c5088a2495734bdc31b8b22952f176c2cd863728f22c82541c5750bca079a53fd933239a4d5422a4a7d85d2207c381857894b35db4b1785b10be126dea6696890be10e968ea85590749176e27980f50b450abe27796b4825f011c2b585670be20fec3bb8f83053e0aba08cd49b2dde176a085c11903b21eb40858e2b05c604ba085c11903b21eb408593510df204be3d08d90821704640ec87ad011a26dc0ba810b025e065c2148d90936f0464046804714b203144db87970de2181c30487a10f1601d452486f52b420a042f6819694b304640e581d90f5a286c4db88130a8e2962535d80314920c924dbc11903b218563d68d90825b04b41ca87772b0a467a08cd59d02321eb4a3393d707fa1bcc4db81170f4218524dbc6f10232519c38186f30f5a532c30387a117ea26dca154119823229869a886f92e3662ec2d7998b0f424df42184a25ac5e17c208cc1190de117b63ce819108020ffc2f68acf0ef1046608c854b9b221e2ca5187a128f21bcc37c85790afa573426194d08233181c512811900920724088942d0a96021c4d981968a9756746c8854b14b32c8ca9e8464823328943038119039a56bc6c887a10a96204c393963d310e293e73a8cf4823356740f283fd14b2045c0438615032e04645274a5983ca0ff451286090c0e567407c8d910f16528c3d08a490de61bec1938db508aa50240274a4f8f2e1e8437a8778944f1d6c7394a258b36287ea3c8d90943703aca284a018f2e10ac500431f863e1d1a503ce0d085d280e2ba8dbb28392806a93819693ef459477849df8f3a54124d9c79d07fe17b43bc454d8e52207c2a649ab9e5e3f6c82f90e9134725ec478497d9f9e46648c8855d26a525ee3f587ef27ba1f6cc5083330d4925de7fb855d2491254619a8a02926b5ebcadd86f714d523f617b8f4091e737b4a5187a10e4a1c9cc3c80b518922b8a44bc7972b42021cb61842b032d1c2e78691d50eb65e3a1c7c38f12d6536437b870b05d210ca44ad1e72601224e28296bc8e831d0440f997090a72e141998bf090a34d1c4ef92ac8fef1fdc8344813a94613bc2a598788ff338947d28ec08fef38940dd8ec08fc749643ad92a88a37146c9548f930a3a4a62134c26922e209ac8c447d197f6333c21f8c808f8f1134b1e477196222c6432b8afc8e83207c17487030ae51a06340867f0e0a1bf465745219ca240da28fcf570a3e1484935451b8e823dfc28d8f8c8e83147c29092948d731ae43a0819f036a3c5a3a0d12903523cba19ec33d067601d20dec7452dea3ecc1018326836f078c0ef83bf08a906ae3a081bd035641740ce9046835706dc0d59036837b1d040de81af1a0d1d063a09053036e429a3a0c1bd236e06648a846dd8dba1d0489481a520bd1d065c081b120911b768b690c50332475a35ccf9322da066c8eb439987321dc41c94391abee09741af83908a8b14142bb85448cfb394c0df42af88aa6344157463794b223f431b8f07037640da31bc1a9034a3b7a232c4652816416230bc5112d7d160e9f385830eb2185c232c465035a06c47c54617a7ce160c3ac8bbf22b206ec7944227844e575a2edd5d7044e0b7c7c344698e261c5c4b6422f845e08d21d2cfa71db206847e441b9834a06e215ec0230402241208dd473313502fe27980be810341a476081a913c501be2ed929c8003519c00086fd0f3225aa000c00102de1e643d694672bde1bf4af34065a8de3edc0cc91450ab23ef2000d47301020194934800080cb05ec040989700de0fa2000c06508d6019400082bd074a020408d84690c2a52bc1a24615886610c416f839488d31ddc08b93ed06890af6a39844b057a501a08dc065074a51cc000879903be011c60a808502361d0428291e71c550206a398001010256aca9b94fe82272134597408180ca51cc00092f7182a077c1d2808109e6571407894af0226519c37e87992b421e1c00080870e0251cc97b8c150f5a112c93781972c161ddc23582df072a2fd2089c001074a0204a3394cb25ee13ccae294af01e214f40329473182a077c04387030f5a112cc4b926f02265c6c3c594ef08d25c6433e92e288d31e2c027943704fe2412089c001010e519c37e87992fad0206000806528e64bdc60a81df010e519c37e87010de6532c9fe87ad08960e943cc808109ee56840898541329a065c3bb996f0916509c4ce8e0925c61b6493783f384421a7a089d4670dfa0194a39800125ee30540ef8799010256843c387030de61eb422583a52ef21e843368087032e5c6c3e394271c86) (ReplayFast.packedGroup 6 0x613424b82b120c61dec99385c520e2226c1d4880e82531374402880710e21f14364849681ff055c02088f1035a1fbc7a484dd0b964e74799826704e63cec9e68f4281c3055c0f78803162e1fa44788ee2814f538c326806b01d61e6c2d7807fa95a0792003caff08222b3c57180d908ea40b488081ad0e9207bc40188050faa4f743f08871000e538c2cd80eb0aa22b847d640079bfa146429b80a3014e43dc001800700fa01fc26e81291c72125a006c08115fe389455d8157008203fc30486070b9a23c43f887eb0fde1fcc3f4881910e2218423a8ae9010e196c06780e123ca5b0cac694692d22003232dcaff1c4a00c4043865b1cee11846ad923921560ff40cb861b0cb2214232dc75516ce0154864865b1bb12d9e3aa87b50b96099c13991e323ea485c1c482df1c812ba655d85cd15fe389447887e91006055c80c955f03dd196e2a0968881ff020457f86070b9a03fc2318fc72caa196c78f911b209e23c43f587ef27ba1f6c43d8ae9019e3b548b494510a6e15442b5918f163708fc8c84ae9ad2e1464a71859b01d61544ab48fce8cb7196c3ab912a8cb72bd406d8ae90cb52bd63ab8f3095d31d5c79881a120c1196e3ab8f3120c223c43f587ef27ba1f6cb4b81690a320ccca7186a501d63f72231d0eb0eae436a07fc60701022bfc32d96550b9a118c06780d901be3b54a2885a515c63c242a8856b0a6e03fc7a580511e91118e0408aff0c0e196cb2a8ae90b9a118c28c8b1288c72bd4231815703de2c5e40188050fd24f74752813c9627538c07581de8cb702042e68abb2186389447887f10fd62064438865b019e037c07091e520323e3c56f8e2b010a5a44984800d8a320ac491e800d23c5196e55d85cd0cb6278a57fd4c72aa52ba68f98aff15d21d5c6d64aff835a066c3ab904a88c7118c56787cc95eb2b8c23a865b1e112ba63ab8f1895c73be43ab8f0495bb200c0f74acf82ba40b43ab90349577409c80a4ab99e5228e64788a392d2d2aae40188050fd24f74555897f21a623c48214aab9e223c0407f9680952f1aec3a34a89a7fe0c8c9a6963a94c317847514a4f866a24da513d31d0789101e0ae8406872353bc1c84a1f831a54aa4c9c277284925de0ae8e44922b1984555489581b63e12409c79330dd1fde1428a888fc72dac4c94095812a39b2334c915258917a632186688bb71084aa145838f0e5a7a0b2c15d02c915de3018aa684eb662c6a242278da6089a12bc27504ad15362868db68a73009c983403d89e600f2298d4af0b3d147e2269234880f03649f243779a46160467a432f8aea280c2bc804d2399043e03a919f12a9042e044889481030204203810f0102042c07395c2821f1bc404087870216043c8348e251f8e06c4580832f0b5e0ddc58994790c762b8a197c8511b860cbc027838326162c8a197d0691b8662ec4ef8b130c3a278a087ca1b01d6043ca71410b8102042c1978ebb2b850cbe040810b1bae147c3c38dc32b8601ac02c832f06ee1e6c2d793c10c610cbe83487f7102651e43d089bf065d147e30396e30bb6043ea3c89348217043c28f810b010205ec30c84ef2e063aec29880872b1a3cb4284947906ed14c6040817b0c3201cc29c81e28217147c08780810f0e41a47128fc70362020408585310a8f1eb45914531810e1e1c6e1860702f60ff42a68eb32fe60ddc0cb87972155042e04087871b864cd40f183770f2e51e43d082e3021602d228fc10f010205ec28f97030c322bd42c184ef0a8e41a42ba832e8a3f043c04087871b86181c28f80f902f615349ff8a610f0e1fdc1bb85310aee1e822a6c3fd009e0f741c193d12b265fcc0cb451f821e02040bd933503c618dc28f85310c3201cc29cd56103bd14c63c3906906ee204ca3c832e821f02040bd84f30c321f8c08780f10a72594c29895c51d4236dc9a892f70a9a5d74043811728d20b4c10399010bd225d60f2974b022200b22f4c3fd17ea0f5c22a454d83c6077c2f185e502961c2c3fc410f810205ec27986190fc61e1c087854d03ae1eb42f4454d83ca0ff4a158bf50712207c9a889492d5a15342cd8935a5ee36422f4c5e916451f8e3c384f30f2e2bbc3d094790de61be42d2859b00d615f42f0897527fd043e31b8b2103c613cc3cb8aef28f21694085ceb33296077a040c10b266a24d43f181751bda0204b81861909e641a2040c0810fc624d408593351bda05d4098878b021e287c73892670219043e30381750262043c010801b0052554c08480f12b8a334ca538a4925ee0b4cbcd99010be250f422a856b03c51f8e37880812b5e181c49a808102164cd42e68a2725ee3b5c08d95c51f1e17948b38ded1d5a3c343f1815d03de200c45e865d08ea25da513cd91126b1e5c577896b324e1bc404095af010251e430396530216459c5914119885a38aa058c7972646129c3bc8699023202c4a5c47f98092076c2a5857d0dfa1de21c7c1752aa610b46694081871e1fe4040810b266a24d499b8e71143f289c757493581022bbc479c79712d51fe6040810b09e60e3cb7194e301d604240ef470b8dfe1c242be454b87f206f40db43bd87f20ef40db438f81021c2c2a581752aa604c4087838e8e171e5c4b5854bae1250ca28fc5750bca077a040c6f10102147c0628047143e24d408593350c0e182403a93f103ea17cc31b88f320d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e04080512b3a000c3c3860909ee04bc32686550b5e063c0ca81930c5a5fcccc5879f0be226dc08789fd0a8e2c8c0ec989728e6532c07c93812c862d6ca4b410fb21a1a6c25e810f2c8608144d6412f8a3240643c3959d13ca17342a381d9025e2d6c8c0412f83de20149ee8141025e1d6c10d8ef8825f3c04b578fb481bf1414c869377050228442a4879f0e5227a2028c05101be2b7c0ef40df800613dc04080510c122a842a085430a6a037c327405180a20204001800d0f0e182427b91f3025e2c4c3268eed258a25440f089b7063600d4a2290d9034d04be0408003001a01443c38aa10c9e1e5c3cf812f167904f602c83f909161e5c34f86d9027a5d1c22a80ab136904f63cb92b10e7e5434572842e825f07840ef8a1b25ee031c065812e81fb1d6c77640518102014432698bf164501460408003001a1e1c30484f71542193c3cf80510a8214d406f40e185020b7c1c340df8f2e07840ef804701ca38ac042810b08560c8460a92f70a9a529cabb40518a3227942e680e10a6e077c4f280e109ee286c07580110ad61544524825f05020144290925101be0ce416540df806a279406c84d511e236f43f58f1b27ba5a0a06cd0e3014e4382028c13d01b2037c5648f091e923d2c77c80fd00a104f601a81ef100a4f740a0813d21ee029c87c414190061fa44788b17159104f609e8efd014e3bfa09ec97f112a432a070d019027a07bc40293dd15561d6c07090cd12fe3be209ed019027a43948918ab920b104f63ad940d21b6446c51c8f1e8253057c053400d92d623cc006412381b629643cf85488207279476a8ec513461352080c79b2fe662e4a5c40dbb1ce193a06bc569310102f629b854d0a76193c3cd937b032a192c2b3400d8f36193a003c1a113c5000e37880032dce02040018aff0c12181c2e68e25000e19343cd85af0f161de4ad781f507063acc760806b00b2033c07380b112ce4f0455d89b703ce0ecc97196930082055447883230a9a1fbc3ed91d1204a01e435282f3068643242e591e2800f2bfc7128003000e56bc76081d103921eb44f181a11645001e00195af001a000c003851915fe17347608abb1c4a02f4176875501ad034647889d70fdd0036001800d2b5e3b02006c5cd0102000c57f8e25000e2aec42881550082146420880d1001a02f481090c911e21fac3f793dd0fb6628457086a50e2e0a3439885590ab6399c735925511be172c41182c4817b1d6c4d19024801b178402685190b9a296423f853f0f161a747028389286e24544dc89b511e210bc03b87eb05625f9a003c0e72879000e30486070102173400185e30bca001c7e3810115fe3f1cb2a896f0a3214ec297853725aa4c7c0068ed5017a3c7c8cd904f233246448c78fcf08f615742578495096221e43e788712d5e125c09186c9014d02f657a8757239e47247ee84d7047e21e443593dd0fb2628419980bc801b3f1c50d80110ada15440068e23233646448c7856708f608fc43c8871309a45c4c5c82e103f9003612f896f15ea036c3ab9061239e472411f8495014e21e40af812327ba46ac44a827f22f9001e00185e50bc6001c0068101a9c6166c03580eb0e1602c63c583b512cd01560ae816320f5003628c86070102001cb2a80030bca2bfc23a80ff001a3d4c84680d9035a015492e95891ff500360408aff0006179430380072caa146423a80ff0a6e45d429d92d50a5e18242e680b11daa00340ae8ee321023edc7cd84b1156d003601a800d1ea23b242ae89d711821972006c1011f6e06b40f78803100a21dc9ee88712d5e00347f7410182021b1413684b5035a21dc56e40b18bca45d401a86090c0e173450d80110aa2097c081810102ba378405841039e923d4425888bf0cb9040602280d9273a21fc404876d210103fe7a5908301b205740d681ef0f9a201489e93dd2d5e07547f840558a6e14bc29d85190c0e59543048a1b0022154412f805502ba37e4058c5673296023caf382050d35015601a80a700aa3e02053c0451d3501563e681d522bd003623d95b30965001e0408aff1c4a057401880030bca178c30486070b9a003423a800715be193432a8f8f20421e6c3c5879f007e1de41da838312ce02c4035825f2192563486196a0800f214428c854100aa49548f2924d000e062a02ac5190eaa491491e804508f601547c781d503b6430c2a340558eaa38940ae8031025207bc861846103ae48c2006c8511c4a057476090192abe07bc4018805101221dc9ee800d0a3211d402a9255249a1474b5589cd031501563aa920b248a015436284b308f211ecbe1923c801b1f34b5789e303aa4fd2005c08b2571001e2aa92e88007020457f86070b9a000c7e384632caa029c28c853b0a6e4b544b780411f8e001c8cd904f0546463c47884dd0fde21ec00580cf1daa51442a8856b1635002e8cd85cb273a45c4995826707124cf48bf400795ea1d5c83091c911e21fbc4bd887b1fba286c2a8856b047e473a001c00d0102029c29d853725aa1464303965515fe18e42f985cd000e11d400180cf01b23b54a288ee31e9215442b580fb00a23d2a001c0e100063d4c0d6908c8007055c020803501fe3b8c84084dd04da4e743f78141027a000c005810302020ea2136c26704da09cc8389063279a41ea1d4c4dd1bb6377c02087c5294a1f043e78871014a) (ReplayFast.packedGroup 6 0xdb208bcb2301ff02f422f80e588b64a6a06ccf4d0342421205ed7a50eb6455c7b981a1215d029e06d808080cb0ff483686ad0e7e1abc09f40558dee1c242a4404380861bc2028c77914ba02ca021c00309ee02043c380510092178c2f2814b017a595402181d503ae277c2ba80e5012a5fcc032972b0caa6304544805529422544734406593be03942a098a709160572021c00309ee020405e965500a2053c0a585e50212178c02487870c1218e406d87970ef2038403285410b8e010c13480a703b639a43ad8458814f3e3c053875b20b2468c8e593c90252471a053d189209e46648c8918f2326057c2aa80a680cb2b7c32681e3257262fc90987010779010e070808101b61e7c27b965502121e1c31c85410b8e1a7c02181db00ab11d4a2e4043829e1794084841103c60fe423a85751f1e13dc06c947329960f0436c804304be0154032847315a5015602a81ef027a201c3e2858515e503662ba8b2300ca348a05ec051029e052c2f280810212178c02480030f0e182427b80ff03aa075c4ef87ad012a045c32686550f36064cbf9879f017a166caf681bd1b56055c3cd814b029e57b46d580490b3606f43d6974701b102f607c8575017a01d49cd83230d9e580c3a38985272d045e001878700a203fc0eb87ad03aa178c040814f02961794024860909ee045c0a08e68822f000c02880ff03ae1eb40ea8081029e052c2f285e30092182427b81170283050407c8a4900ea0c8c1408d912e8e629c0558a008283277c04a853b0281057632784312fe60d7c971414193be36443cb98a731021de46d59747323a0c8c39f95b5170d045e028810900061e1c07f81d701b103fe02880030f0e03fc0a0811703b6062c5ad8e68822f02040288109028203fc0a585e50bc6012400187870c1213dc0f181171dee03e4524807500861b4c1409603034e1d6c0ae41a792de446c8c4904f2326057c748414181fe05040c58b5b028201440ed810923e6151a0c5c0eb29c50506001878700a2020408480ff0092178c2f2814b03c6045c77b84f70c1203e4524804300ea097c1408b5b23e23b548f98055027a07bc40387c50b0a162466a413d80aa062a08bd2f70e16152c3bc40ff80a2179404081090bc6000c3c3860909ee045c0f180ff0a3204f40a7814b01b61e5c3bc810f0eb6050405e815d9dda27ca0a0c14b029e1e5c3bc810f0f3e14bc29b815c827b47cc4be40ff822e078c028814f0296179404081090bc6000c27b80ff0a7614bc29b80db0f2e1de4087869f028204f48f98b2281ff020400184f70c121e1c02881090bca045c76a8519009218e407c807504be0a042e38b5b23e6015407f81ef101226bc0c5d2710625057634f813d02834bdca658d02827b1e5c3bc814b0ff256d409e85a2822f01440ed814b0bca020408485e30092036c3cb879f0ef2045c2a38b5b23e5045e29785371436159c24580c7040a00b2087c7970502037ca96838681bf62e49ea40bd9492080cc01895a80a3000c27b808100a202f406f864d0caa5cac4db879b0b5e18b43cf82d32a7e5b6c2f840df817a02042a1854100a25bc400187872b3a043c06f81e507fa03942d797f30be20384134869f1bd62d6c8fd90db2312413c3eb917e821f020405e85350a82014404380030d7e037c0f2843707fa03942d7944b2fe6662c5fa834b31623ea46c8947308e62fbc63994f91b110396043864f022e1e5cca640df817a01440ec80e50f5a037c6c8410381f6213a06fd8a7112d02f60408051000613dc06f80bd0c9a19542cd879b0b5e063c0c9862d2fe61e7c2f889b7021d03667d8854681af0f241918dab2e8d02f6040800300a2037c05e8ed50a6e14ec28c959d0f0e182427b85cd03ca0ff40c580d702ba56d43cb98a72b42252483681972dc2008c0a080d9232233cc268918e81b33b5401a89e504de26ac06c8103285d03668718fab0aba03620c5c0510102000c06f80bd03ca0ff421b87872b3a18e420880d702aa11d4592415d87fa193c6c8942b0f3616bc0c797f328ce625c6d5415582fe2c8459198a728e6278205ec0bd1435050670c831d0d5e1d1a06bc5370a5e14ec3c3860909ee4bdc2c880bd1492079406b879b0b5e063c0c997f3021e17c206bc3fd0c9e1e5c83680d70e8a04fe2f884550eee30ba087c569130a1a6a05ec4f70c121644524853b008e02f4008856d0f2e629c14085ed3101037e001878701020144ace89e50c1213dc2e69019021e037c32686550b5e5fcc3cf85f1136e00d40a0815516b645fc32890db2312413c8c7826501f60e8c26c813e82ab29241018deb0d62600cba141418f0e2d6c59240df821e4064001878700a2567430484f702aa037c07c8a4916b645fc32890db2312413c1328303074603ecb2191fb109d037e0aa8081000613dc304878700a2567406f81d9011a1eb46c88797314e56840cb8a0108020504af08a6b02af5d1c73441558102000c27b86090f0e01440ab81e501f20ff40aa41578102000c27b86090f0e0144ace80df03b202343d68d910f2e629cad08197140210040a095e114d65d1ca2e4155825e1e5c3cf98a72b4262040cb95e114224f42097c0810c9e064ccc5812e8283011c4d9840103b21eb42998a59142a4c64365831f0bd904be040959d00061e1c27b864f0f3616bc2848195293a10c4394812d0a91)) (q (ReplayFast.packedGroup 6 0x2c8c1bb846480cb51e406b403b80761bc201ed5372b56186201dc0d70f2e0034001803b0f16231c141803d28e6519c3d68eeb295a16bc84a89a4807b000c06b803b0f160a0c304860701ca1e5cb08803d0c9a16bc058807e807b000cb0886090c0e035c072800d00761e2c463828328961e2c3cf8797007a10a44bc838312ce0a24ca585b30a9202540ef403d8c1203fc1f088e9295a0edc22681df0bc22a5c836403b8c0e035c3cf8797000600ec32697f3007a51cca6587ad1dd60d049de83f9085a1a7cb44934d080500f606b803b0c9a5fcccc585af000653ac3c382850c12181c072879712d61e7cb08800d007a0dbc21498c1242662c428998b906be0d841a0819305e202049ff939730f21a1440690c716460ddc79c914308c23f649d18f29230e07dc9e3403d80761934cc5800329d6182430380d701ca1e5c4b59611001a00f40f282c1029e10bc19e8b2306ee271c8a1403dafe616bc1fc842f067a06dc22a862d2b42064c65c934d216a4b2c3a3403b81ae000c05298c1068251cc3048607050a3a1ca25878701ca1e5c4b5879f2c2200342f9806503ca4ffc09c814b029e03445918d23007a118422d803a81a32c8c8a184612792348a032c315010201948368533277a077c34f85e331710296001860701ae0344a6593bd0d0a1eb4a39839d001a519caf0933f2c22182407280d3068210ac1588eeb289614643c386bf0f2e25ac31c84110b9a625c97d87e50202043c08b81d7140201dc09188171f2e02943e787ed102a23c43e9412388e60f542aa85572009045e9558fb90ab227b2087caaf153e2afc48c8cf08203532ca3395e1267e625c3d684370a324f2408081df15020552080c7ad086e532ca3987970bc6075c4908eed069611cc54f8abf29f233c2068c0d72896000c304860701ca1e5cb0880d101ff07940f1974b0bc6053c4d98a2881a3035ca2587870006182430380e50f3e58443cb8065277a03442238081085e14cc16a94e481a33bac1a087470d3e0b34c42406580ca178c2f2814f0ef203441fc845480cb01940ef40e5808e3f9a06bc93501ad037e9578ebb275e186206bc0d901ae19546c887ad086e000cad894eb001a10446c88b210f32532cc4b844b12d618dc232817f06010366a398d9081af003400180d7001a000c32780db0a12064c9b29949086210cc16d85490c2a62c4ace879b0006075c0409537313e662c144812c81af3644a339473073a56ea068c315061a1af2053c5590aaa3f5a01ed00f215a3f542ac8555035a6322006c00309e6571cb208505001a1e5c392803d0ada42d48b9403d800613ccb2095c70a0a003402180f7014e13cc01e8618814f017402692e5068d020618483150e1d010e95798f32a6d00f6304803c801b000c27989352c81000e3398081008605e400184f70b9a5c0c3c3800d014e5b9cad781f500d601640738915039207343d695a101a2195432689b70f3e16bc31697f30582064c2f880d701b207fc06f869b259626a4178837701ca117c7b9900d215e383c88540e5a1f63d347f98e0f2109036634f82e929a226343818205053a4dca06bd7f30b5e01ac08080e50d3e4b2ca6840d18102010c00181792e06029c0e495af2dce04bcc53879f03ea2454ad081cd0f5a00343c385cd01ae1de49b385b10bc203442158a01012a0362068c519039a072407380d10eb6117c7b9900d215e268c88540d1964607340e480e7019e016403580d101fe2854a7895e1012a3aa44ae933303f608d44de845b1b162fc463a823d23d903fe1ca845b18663524093907a81a348dc917923120fe3fb487a855909a6034206bc1cd0392039c035877707fe17c40cb8949012a637406c86ad070e03fc21783230792035c1b789c7020741fc90891e123de43d41d1826b0205036639480ab1c8653c2053c0a70006010c0bc808109ee036c3cf81f529a203643268acd0b5e23fccb497f3284217c434f814b021d03fe5c392b7027903961b4835f085d03660218081000605e4b8180db2dce07d407380d91506029ca68806b2b5e005c3cf8797001a1e1c27b8a630bc6052c0a78779170e043c191869f0e8e14cc387820502520c8c591974701ca02f206cc0810086036c00181792e06029c0fa94d12b5e5b9c3cf80d901ce016403580170f2e13dc2f0877901fe045ca78850528b1045e99f869514f903fe1fc8387085e1a7c53f933e81b3010c0e880a7000602040bc970301b607d4a6880e700b256bc00b879f0f2e00342e685f10b660364b608f830442465a06cc77709ee5b9c0bc81f500d62d4c59181d129a2039c02c95af2e061e1c07f870d0e0214cc754869f15964bfc19380d881ff1ddca788a15072a10bc22383fb0e8e4c62053c003008605e4b818787010213dc40686cf014e07d402c80ff0c9a2b342d798f10e1a144c28a8aa92b3e281a07fc1170102010c00181792e06029cad796e7002e1e5c3c3880d001a2c8c09180fe827b4cc421741238102010c591817903ea039c02c95af2dce000cb8186cf001a13dc2e6812314b21c04283850b027a17847c1854f03f6093c40f80d9ae8e111406c90392102421471d908281b3036486692a7227d036606c81a1254e3be209ec7790be226d41fc919f0d621154988842e822f029c001804302f25c0c04095af2dce005c3c3800d03a2045a094d52d3182) (q (ReplayFast.packedGroup 6 0xe3e6b986571a410d866568657191d0d161ad83ca867b31cc6c4893717dd02060408344865f0cbc0ce81a320c10cbe82581af22550c868aa901b23750c7e21d92b2862f601cbff8b9e8617319c5f18d6f109a3452184c77f03f90c0e1a580648603240c6c5423f9946321411f8cac814b032c05242398e7a5dd209dc34f027654e2052c745067a543a040c0011646020405282391b2238244ce83010f2e0d241a383e725ae0a7408483032b7226c409686dd2bbe0c5418b81e28607193431b94eb03550c06ace899d1c12509c6c887970102029411c834907ce1c9c180816f03ae3b440ea81110c222814c41830909de62040cb89b10e02021c2a4836086033824052899d06920d1c14e8d9107ce56743cb808104720c04ad2864d2b7226c418f95df062a0c5c0f243019b223824052899d06920d1c040823908561c9c1f387971402620418a997c85130ff422a421f979a2d0c79281991dd105d60f188e903bd042e218843306be087c1ca40819646029411c8081284e38244ce834706924b5c0b781091a1a1844502810b16ba13dc0ba944b2a3e0b641bb8eec82eb4b5c3cd8ccb0caa1dcc2db878b0c521ca46bb830b03c50206052823902e638244ce83470692364439387a1032606543cd862b0c5a6534040830b03ca05bca1d912682174eac19740a596460c0414482391b2205d4a3c941f060613dc3c386112c9208e46c8941f060613dc308816f03be1e5c4ce8e0912d60294392879713621414063832123e6150408593090e7a559a181cd910e4a2674704823907462474b53838f311a0c0a1d1c3a3025a14f442843a39362430c282853d064247ca0bace090c9a0e8c3d087a502ea1bcc37c838f0c22276c35c43a38c9a430431b86dd015e022c1904301a84e0c041d18b2286031dcc18043a38f3625ac6c8828904723824a2594e307461e1c86143a3a93218440b781df15be0e7e8f9944508e20e1e8288f2103424472197c637058218ca144cb231b221e5cace8e09284e08e4197828906c21c94a0f8379014a05ec30884f309de19cc02a85492b425d244d943618c9a563482b4289865e36443cb959d1c12509c11c8d4913620d843929479283e18e41bc828909e618440b7817b178656841c385b9129210042b3807e870f35d43cb95a1082226c44d98cbd3102065c517874532fa30ccc99845486430c844d84289936214144ce8e09284e557c2a4935509ee1e1c33d93a1264a2fc42b9816f03b20cd439e89a928ba0a248c690db073e31d21b0d59d0c9a5634a71836086430cd419098f317e10de60438a012d850c7e18f89e6865f3644ace8e090472512cac694e3065e0d869f3875b08c90cbe704944b29c618e4315832f302e512c0b981950f2e05fcaaf87870ef211ac1a584111ac632f46a48cf517e216a4c03843b31ee4b845c287ff318230ca197ce0929c60cbc3c3837722b50c264ce8308868711c4a24433987620792197c59b2abd0c8619b8b84863f284c79781af1de50c7633a831b8ef64bb2189ce4b00e90c3671588f6861338243089363271d0346ba580d0860726c442843018eea42eca644159a3d24d5206ac0d502b10be61258e5a85ef45147a881a121150bce9a180c082a357a40a886830e0a008448342ed9eaa423c0d0914885bf35d40c18cbc8217042ca7a80b48217150c08540079c4a001c76042cb8a8a41e444942c18f361be438085092f0d0aee0b28ed320b504a69108f6524be49cc84e812923d50abe13f822c85475bac2dd95be851326a412d426f98263cda117c281045d09b670183da84d73a84b5940978552025a134d213072509963659290847f16b441542358d9a12e4a5d42218e460fca10ece41216e5c1a10dcdef0f210816078958c840701b4c9541ff849e0c9a0fec34f0826623a0fdc795127507bea6895cc837b0d6c1eb98db2a21069ea5885c8807b0f7c01e418ba7a62a34a2f4179a7c62d4a0aecbfd27be33420abce2b01665bfc045857880ab0154af0988082ab0d7c10e414199ea18fc6ba413f99ea027c5c2412d825a417c79781a1225104f609e813f05ea0be4763413f91fa3b3a09ec13d034204fc17a82f91f7504fe7e082f7226504f6761907705ee3e82097cbfb0e6e3682096c12d2092066c779412d835a066478b412986f20aec5a6410f88ae043c8d34123829e11341e4411782f64e92087c45708ba613a080c70521764ae207fc047009a15d206fc2510059035e223834081a7060c3fd40d18ed20f12052d447243a11cc8cc407f83ca0ff40ef40658876646201ec3dd00e900ee02481de801b1b2cb1b400380061bf4a338173000700ec97b86f100ca035c304860700761e5c0068003007a1d14157854d01ca1d145018575065e15e43bb804d098614444da833d223210bc1fc856e807b000c06b803d01490196032803d8076035c3cb80030f3e01fc06f803d059a56e4bf0864c80ff000c304860701ae03943cb879f2c2200ec006807f140615d477583410eee013426184bd085a018c03580d1093e1a7c9de950727fd034600180d70f2e003401d879f00fe191c1a0842b085a18e42088b23016335d46a48cbd145e30ca03fc74500fe1934287830b2c5901fe282830b163d00ee01d80d7000601fca3980a59c5a1e8203fc0d70f2e25ac01d80032c22003403294eb00fd025639f988080ff) (ReplayFast.packedGroup 6 0x4d485041158f360f5cafd89792a260d6c2da8e832a2e50244aa8433022a539ca7642518b521e543c08677069e203c3ff4153895a054a115cd6d047e65ec6968cd10e6208ac6c181830cae13fc17d88b71176223c9db980d1466307c5fe8c8317261cfc22692b104a60a742549855065908ae6d28cd10f2a29e4cbd8d570b5208ac3208d010bd2585c12894bf02fe320c6ce97ff0f0a0d4c18e422b94f233441158251062e1c54680422b8b5233443ca8a791a5a320c3c2835308720f5461f822b110e00346808643251e17a4b0b8309297e05fc22a8d9d2ffe3a4c18d431794f234b4350839b04a2340400688851102230c1858bfd32d65b32185d2e10876614cc71400d8b0228b49ba8e89091a2e4c0068d9c845710e41a9879510b65054c298b9310da08acc124251a7da190cb0b85e9251e1ddc12886bb185e1e1c8dc43098e7e093c35e430183d64aea115c22b13890bee32b840284cf52fc365976f101a52aca5a827f22c508fe10692f7041a4e440338ad115e62c2c106833d163a1eb4228845314f5054e3c095a9114e57c2041c43d01031cdc1db4067841a4e4410692f7067a0834040840d00ce31843788ca30f1a51cc20b83cd05f5019e206833d01060834040806702a6099c56a8c8f06c208fc3784267841a020c19e840d00ce054c04086f10b5a1e34a3983cd082e099c32b8ad282a732b4a39830a80cf1bc4106840d067a020c3cc808128e6512c74b878928ce1e342cd86bf0de61bf41e687a30bee1044569815315aa31045d883a300ce08f419a98c1068247d20a9d4670de61e8c20883cd0dfa1eb421b80170f32054c1e087811206235442b8309062e0ef40bf98c107be621c1a095e9023647ca0a9c30117d631bc6778911066a1c542c08152847f13fc2d68789047e1afca9d433da996083211fc23f09121882133c4170306099c42e87bb0c4e188c27f863928f236ba17ec5530eb90bee6518d5f07562f72133c45903060c5a041c20d05fa37246f69387067a358451f8d731a8e55c41c78d211b121cc49d484ff0f0212b445b88b5271a2fb444788d9114a17d42af8a5f26b6240c2ef875104ce5bf440987d901060bec05c43a98f0a08f421e93b526b50cf61d4820c85fb1bc410682fd08c60cf224aca4f1a85118e228835b2b5257c41eb98890212095c1ca433d997651ccc558bef066a532c19e42fd841a628c17e98970f5a10dc6b08cbb186231cc6a387850b520f5222ccbe32582319a206d89704190e3e1c78d6086c30d8465143018e661cbc5f542fd8f2a32ea106cb23060208346c887252b6e0c041068d9108c6358c206944b1aea2e1461984210e4a020419b8d49024e11642828e7f06820bf463a8785069a0f3c6b88ddb2cd2395217ecbf10de22e1419b8c3302e61e7422197332f261c0c3c688210f1241fc35f846126de413c6c295c3137a0314bb082fc88b330cc6a481271aea18f45c2833702e6358c3ce89b11a464e6445a883d0bb631d4a9a83411042422a206cc33084210ac15092d10c1e10346ba8d492aa231d41a581271bca1e1422c4463841a364423184898c7251e2231c3011ac608346c88463170a0cdc0ca8d750b5a06340bf8c3308421c940b98d492c9e049c24a85051cfe2fc41a0907d07fa41fc22d8461087a41ec8278c752b86547424485b8892b049c21089b10c46422c45d80d7100211fe85984610381118e0ca8d751866108421582a10c263524b278c75024e37943c2834d08b1083667a8d6306021e7404084631aea1e4c2d684fd1b2211fc5c2813f08460cdc24a8c33041a125c378849b06d654d43c68789290e592c03492af02ee02d48f9449b970a0cdc211813f19ea35d427e8d630b5a1e4c0a0871502e62fc41a098f9051a1a3441196cf1cde36cc4588d8b0f3e619c310873d136108365c28337084604fc67a84631aea13f40a08715148a29040bf972b2f1222dc45d888710522004703852932620b0c95a81c50b162fc410681eb08c2049c22393cb1ee912561ae84292ee664fc24a4497970a0cdcc208bf106823964346447f88c610ac96f446399ea1c540b98d9108fe2e1409f8423066e125c6198d4908c61904c5a8c750e3e176c41f888710524dd4c9882c71a462fc414597e0892f0d7421498a927e612561a08f4488ff0654523842b26b911ee27f93572731118e22192d32a3a380c892445d832a586c93a4459879e35c21dbd931154a53ea180ccbd1a920c046ba863d082e364437882df1ac6558c3ca808108ba2e145298cf50e4a1164a898c7506a61e1421c8a330f7e370442c885d041226c43dd85050c4a1ba447d877b1b0a1a7cbb7849b1b1661941db445db18211666a48d75082e1bc45268c328603358c6c880812896105c378879719ea1c541808b85027e0a4419b82c710464b84a0a8c752a2604fc6a48173186610bc4108e308603630418044578ef637da180c7271a9233d432085a90de205cc619877f024e1e343c487ff079a1afc4518a5b279e20fc5f89403053a4d24bf08d851a461b2c18043098b520c22222d8ef0ffd104e43e893e8807060c5b443f98b5a63fa1f9c04f0f490f561a9877f0bb64bbc41c43c197ae505c62c43bd97fe2e5c1d58c2c876f2fc4960893710b6637c42943b3a9a21b6474e84f50ae90ea622587aa870f38dc1c343a398822ec4601891915a9)))) (q (q (ReplayFast.packedGroup 6 0x1ddc3188a251cf9040e28785930b1e165400a93eb0206544c21881150f1a0f641ed804702e90456ae09513040a0fc4b2781b303b25194773857d009a0f6c3c641038b1e197c306981f258e56541028773037e04542184063847e018400a810300c6320c20b8bfd149e368a031c06327d607c40f981550cce544c32984312c8e1e243c683d91d3a663420b81d3137642720aac06303e207cc07f80150cc2182c1ed846302aa074c0e783c914921e2a0aad325059505460e681c90789018e00a80631d1e320c5fe843f052a115417280b71b4608f439b83071062215c488410b8aea004c0ef406381fe00543ca8e8f0cda19bc329860b02aa05f4b4781511d7a018c12f82810da62ff46b68a771b46558c6c1822b1b3a355c14a846b0e6e060c42d8859066a14b43bd8433021644b42818501056208520bec65312f210c409b88f70a86150496a8da31b0665ec6ce86c1030645520aac60b01fe2524652998d2e42031c0ec81d507b6289a0a8ce4b018a5c8437f81b727c5040e030823f01fe00543cd850f020607cc0f893eb02aa11540be86671d2e190c3c495c1044a090cabf85b50f1a0544b2581e72e32031c24b424383965634b1689bf0aea1c0cb2182e8844b51942198a8d244105f6330981f2e36072c652857482ab4fac0f881f30a1e03fc0aa86672b82190c0be95130862591c1128e9d07b21e32112c5730aea1bcc38181d303962b7c17594652f4905f607f878902ab07cc28786610c163af496396b904da090a081c79b00c208fc07f801527d605f422a848b2176063c0c98e8f29a619b433782e52b2a3b4431580c515be3af44b19143086610c4113822506de0f740aa987904ba4e5c456875b0205122e0f181e10212262c10f43f1ab1a593c4b1417d802a19bc3408115086205f41ec878b050a11aa0bec66f0c16534c9f5850f0f3603fc75e972102fa12a465286bf004a00ac9f18907069605fc1f84243b03e4b1c3188777048630ba1f8c41707e2216c46c8bfd1ada368c3c0997282fb01b403480c52e4204dcb1689bf264a132438192d5004a00ac1188de328ca0d0405981b282175f2c6d14015802a042c2c784628217129c39e983702fa122c08589a689631cf4c1b82f9134e129e25c86cd30ad122e0be81f30e7a60dc75e86cf05f2122624d895b1cb505f633780150e7a60dc306817d08aa0b940628ebd0d9e396c13c878a85cb079476881e282fb1cf4c1b82f91d7a392c44640158e7a60dc244859302fa269c00a417d895e042e3678e5b04f21e4200ac4890b2a163c2c984af02fa057422a850f0f361cf4c1b867f068e00542b58adf297e1af4afb93830e1e1cac17283bd08610056287873d0afa07940f184bf021200540c9958d12ea042c4b1417d8a1e1cf4c1b83db05f2580403a84a7028a05f425880c70ad655344838631092e18ac24544b183be544cb2744af8e7a60dc32f8e7d093618c2244c50f0e7a60dcb168573018e12fc25c84970936269c39e962d018a143c2b99837018e12fc24b848909371b3c1228e5a892f4b8c48344899d7a19ba17cc6cf05f112068889706871f1134065974b03c60e3c0f24037887200da124c2490d9e1ada231cbfd082e360cc068d6d08b321743dd83f91a01103614a843b29c1100e0a281f103c10f06bbb84a0877b00f43c643b382da57a2088c111032d0e8e75e8788871f2524088893e86c31cf4c1b89792a2652ac367860d00ea269c73e8e4b018a19b4b168652867b1b441d9432d8196029414e85932e0e15d411b9830863b3e4443e431b97ca31a44268d7a845765ecc0642178afe2602030c23f042e01841158ca9192a32cc000831b09fe195c39894cb312e2b5462284ad047a4d6c46a88db116622449cc8a3b0abd08ae030822a862f105cc06422ba8e6532c3d69897038e10dc18b841704560c745278be704a22f4218ecc6b04a23152115cd290e8635f45fb85ad0306195ca91406180c232a4000822b063751cc5dc422b992a1cc4a3394cb0f5a625c3808ad5086e08ac6228c9f047a18e4321935b191623542c083b7110620ec5b08a2d1d12176c2468cc329ce301a030d47300c2532cc4b8bf9082e0cd463f89371b3d0186a3994cb312e018418bcd6917be318c20b8a4e80c31eb421b94670e5a1c043799897299651cc3ca8001045618e4321841700c22fdc5d18bd117b22f1c3c085a90b020f545cc87890d7e240c46a8857110650545168e89168e1234a738bf280c3105c19a8317122224dc42d88591a52354467d8887107a16040308a2d1d12176c5c6848d1b2a539c61c4317866a0a543ca8c7b18aa317462686770e2a160418592e711da1234249875d18ee1afc96a425388724b84a79422bad7219aa10bcd6d0456368c6968a7319a209446c182171b49094625687350f0219dc2d6865709fe0bec45b88b5111e236445285630abe297c48185dd0bbe1d442c286c52dfa3a1440987d9053602e210bccd10f2a08ac6d1878114f234b411f8d570b5265ec1288c8308720f5461f82530ef6367410b885b2ffe50540bf8b932c2e5ed4a7380250056120448342178e6a19dc46c89030d7e53f45c987bf2f42082410b8d0084a70d4c3ca87810cee60544368b9311b2601448197c71b390946cbd8d571a5a368c2568a7919a205cc08a8431187e26ec3bf82510c725c6c31884cd004e) (ReplayFast.packedGroup 6 0x456322981f1c2e0464b95817f258e1ddc287811502ba0d0448094a3058e1044234974720022e4436b8cff013e1904be7415dae36143c3a28b5d30ca013411586308233191470b971b0e4a163c6c797b125a25d7c24e8119264904563228e17303e4b1c28794af0f425cac37986fb141a05741a082c7022a07cc0e5962d0b2619944e041158cd619b49f381150b190b1e3b986351d0619aa0aed71b0a1e057214dc29b04be357214dc25f1b02097c12994af185633b414d842f16fa4bcc15fd2f51af10a6e129825f2ade30ac2d483f30c720a6c5f482c70e8a1e5c39398f305320afcb9c42c78b521e5421b844d18da1e141ea42bf82e6620214dc43b08890a6606586610cc605f48f4949f0ae9094e12994af318234fc322850f258e607cb8d829b29461e843bb85b702fe064c3798a0d005a0a64c328d992f790a6e322850f303e5c6c3d0817f141a0a640aed81730ca12bc0ae866a8533105c6718bdb16ee601c42d882930d1094e1f986451a7d094618e838e8457510cbde404381961bec37c87c7089a010c240418198520f3c6344061802a08fc030822b29962b54c4b9473325200040c08cb1193a18f46498ca7273222dc46c8bb71282310a115c061002a08fc66794af192e32346558ca10b0219041218cb50cae4ea445b8887111e28b47448961091a08ac6624243994252bc64686410c8a5c6ca3b94a30f4212940c98cc50e4e02cc249995716c508ae25699752935071e38b8333051a0b1a030c015047e0184c4b94cb28e664a400081810456071c121983911764edc519983911764edc0c199631741090e18d8d58838f090c6a781c704a234ca121cbd51a5e315c4268d3884570604c4b94cb28e6105c6298bcf149e349a0c0d89729961e5c00b87ad28ce52bc3c687890cde1bcc37e95cb0b3e1e8ca4780691d66234c542869e80c3005411f824303020184a57841731820dbc3cb82530e620a0414c8183307213fc34888bb00124edc5198b5704562de214cc417322233b4148833704090a06b7d8d3f1a6a2ddc67185ad1e1d094e68d8d0b19b22dcc31e8a528487060412186451c2e105cb8d8d55295e51dca51972b094a0a645c88291066e081467f42438302191470b8061295e528c3d287a128ee104437c871102fe5cac31785a72e361294140829904a60a4419b82050486339a102c641040a5eaa121c9f119ee18c433a877b04866054627425392da25c45b684930c6213ec2c086410a46090c440825316ad0a6666c8b732f323492140cd0b143a338c5bb8d4d0e6218c427d867504865c944934243889a604a112c8bb276e200445a883d083604ea0c0c06104be06046b58d551a561cc46c08183307213fc004822517210606a5783f3082e18e40c08d351aba29346134181882e0a041658181132e30ac60782513072294c61d88bb169e12149db8a331801060620b956305961cc417881270efe29345188ced0e2a13ec2c081a71af24bcc21782431afe12b43c0877f069e1e54be588590ffa19dc0938ea70ed621bc15f8843091e0a6c14c813b0bb666040c0876284871c7c12141a78926069c74442cb9a36293460c4281aac6308cb7d8d3f1a1628641a7818309fe0bec39882511b8200246a99725090a2dda12fc64507e5092620e8a528487121436594bc846b0f9c3cb8820845709440ff8b8e844b0bec45d93b714de09445198da1090a32020ffd2b12e1e121c96440d38c7a034a030d4af00c1040e5c88d9b187a4c8452a406183fe040c5fd8cc7082e018210ad8f9040b22e49ba410383fe331c20b806117a62f845e48be917b608142c095632fba195c5da88b1169263043ff8b9a80c3018438a8335042a160418588ed0eba1afc081974d0c7e34fa081c30b11020a54b6b848d2936040cbfb8e891af1040e69f81031a99085668d97f71a150816102863f0c822f52102cbc10c7a2ef20ffd44b0c8a331ca5183f30f4251dc20b8e170df21bec0bf83412e8e5cac317877703fe2f245a4977117b507fe3ca82950876601c42d8829106a4d1411b81ff040a13ecc34852d12d908164f88b6d0c6260d416241ff96e664c466c41558cea646a081c6751d01018614a8cd919da339c0c185ad09fe195c18f401580c24bdc00a8cd0806f060c01b4015802a4bdc030401580c208fc00a8155020636920dbc2a503fd040ebbe81031ada320c6c18459146505f63a2983702b9040e9f4810316ba013428785930b2a1d14065817d0992242c015971b120e197c0bf804d09521e546b68c831b4665ec6ab87850b525ffc39783d510b630fc46c803d2aaa1a9a0bec10316ba01342c985950f2a12bc6b68c8332f6355c3c285a908720f541de8c3e82073694bbe80cb0aea605c32993550a1a03fc336810302bb1d1411a8249134d05560308015047e05546d2977d063a05746758653071e07c43329513086204dccbd89bb214d05762c98595063a143c5ae995b009a5c6c1ed865f0f19055611f8061002a0c74bbe80cb26aa605c2ba850d0ca6040e652866680c7450c3aa8f78802b369411f806100c6163c231823f00c2018c2c98595002a5b9c53c89c0802b08fc03080630b26163c2ca80150206057422a974b091605fc102815502fa00f43c886bf1906239442d88d91b4621545fe417d88620fc20aac65f2b3a3dda08ac5950c1a164c524865f258e)) (q (ReplayFast.packedGroup 6 0x70e3c294d717260cdc38b8731114a2314a01835d14f229dc53982a70e7e531413286bf1b3a5d6c3ae86750a5a5ef42c28587051e0a4c0168d5708f21dec4fc88fb056e083c1aa83010385054e69687311ada195c2d6879d03fe368c0a98da4822330fc6b68d2d0cae13fc2d68a79088e0a9c3c982351a02044421a840b088252140bf8c83143e189c3c297ed116a398c6ce41119ada34b461f8111190607dc45a883d0bb6355a0fbcd6d1a5a186c0fb4111987e08d468084210e62195c27f85ad14f2111c1b585cf0c360d8ca9a844102fe189c45b88b51176355c4dd8111111e227440099250efe172496181c5091a1cfc04c8da32bc212b4a4842358e62195c27f85ad05e21e4c31f882b0b021c5445b88b52386221c447883d145a25842b084d1095212ac25686a51b461f64958887319061e1473185db093107762bf866c801b04ec03c800d03b907de10c9398801b34b430d821917fa35b432b84ff0f26186c9cc88b72806221c414888f11b2003468081f717261c5c1468423261a204c1628d9d1b46082439089c31b4907de6b6817329ae109ca3e979b088636740c68713300a368c6ab95f529b21dec10495f70b72121cc75868e83bb04ec03c8d2d17fa1ce46b6865709fe16b461f879308420cd40fb8b93086a0d0438b828d1cb2232c0ee847a83ef186c0fb8219b24a355a0fbc2a1187e10846b68657273222d445d883d1002355c4dd85db1906110cb99817f2c9e11fa006c9611b4a12b46d1800d1aad077645b868d0352189a0aed7c10bb605fcb998c64827701e411f8d83032a617422e8447088604ecbcd8d2d1aae34045fe8b9306620a342118204827735b461f8d2d1aae34045fe8c8313760d341e7877f0bb619041d48da51082368c45082672ff6172208fcb57174a64c46274119886a521208ac19526b90446b8f824d05aa16841914069816602d47158021055a01a40ee41078e7e0ca203cc06125ee002200ac4fd051a2382004c00900c2005411f94af048632d4650863d00f22d8c646809f0846333c65a8793191a13f4083874502ae328408894a30f42331437c849309423df2088ccb50f26323427e81070e8a055c65081110df21c7c3cf8cc509423d9a088ccb50f26323427e81070e8a055c0658b63066e05cc3cb87a3085e057408a850d0232047cbd9822907125bac088411f991a32846629777092638fc3aa94c30cbe3dea08cc50d0e1a640408c97b307122bda08ccc8d19423314bbb8e78822b1c743878579051615fcba088b90a5104461a4880d00da47a2083cb63066e2eec1a0868d0cee36cc56a873d02ad01e66558ccf0e4e52bc3d098c10c7219140838079022a63cc2888299191a328408884370b5a302462381270efe1e142ed8839108222c442288a1105662f41d64111b19a0444b9c41159942115439387a3082263046048c4717761f8c0938785079e21d46b882351bd101e639387a3020e01e4c6083e70f2e208465087a10c8a274c6048bbb024e0cd409d811f022a04643c08ad50e7a52ac17c988108061eda09dc1f303e219843c687892b82421c1ec8e9d211617448414119824e104422d84611ba6413c8288d712a6e56ac1ec834b150e1de408c81e2823f049c39387a1023e07cc0f88d6503a619842ba878d0f120f6474e411fb1821c9c1f38797104201e43d086450f4652bc08f953705aa0b34ad5813b043207dc0ef80c501ca57020fbc79703b60efc1dc93e303ed08663cb89490232076426483b103ef59b43c6413b8e7a0be4b8e9067310230d4bfe411fa09e27541d883b90232077c56f91f2822b630439383e70f2e20843d086450f4641fc16c811503e61984ae0411587ce1e5c10f905514020464239997d076a4242083c7270f42191465a40798e4e1e84322829a8013018497b823f002a018408a8009082e01e4a578b7919ce0cdc0214079830663046138d350b5618f411298ff295e339a021c2912f56208c45892e11211002611f801500c204540c1861b058e18f409d80092fee5f7445b88bb105220049db8a3330022d5c5a4831d04a21134065804326aa47a4c6980731935002608a8417027652bc31e85ad0306186c2a88b6d059627bc1b780791792041c31288bb00124edc3978a3319fa0c746274107819613e4374935525ca5a240218c4f0f7e6054104877b30ee33da021c5930b2a09440218d6480f30cdc14886910c7a16b40c187950e6610ecc038a4b2fca216442e8823113620c43dd82c52e825b449af83ef03ee01e457082610dd214043ec88150f6608641ac811f020e1dec47d85d90b8904ee20b8115318204eca5782ca827718f40c1861b2fee5f7445b88b51176236441e8801276e28cc09d8c0113362e6c18e8251089a30ec0f8872f0f020cb2165c417181e293467f42c7847e005403082cb295e105c08a8b77058e338a165d4af3182308c20b81150306186c6aa8ce307e60fe445d93b72a726034b92829b17b50b1e38b829103060fe431f84fd013e1d3a14dd8f305320942129cc3d069e094a124c63d0491094e67f98fd17f50456129829b022a3604129829b022a0dbc3cb94af1aba16a40b98a35082e6444676974d05220cdcbd5882325c25054636951306b625e42f9860b0c1a25ac35f89551c6a39f45a98d790d964f8a115c6cb29350576a89831d0cc20e3a08cc9491521) (q (ReplayFast.packedGroup 6 0x59a40d94081847e01e40068081088654b40568363088610443ce952d0232037c09781f303e207240a883cb078a17e47504151839607c40f9836325a6110c0a8951d09620f64701826d067a0e8a097d52d0f3a046420880df2c9e110cba5952d0f3a046420880df080206340bf83412e8e0ab405992d3021a054c3cf817903d604bc5fd8b911b024c846aa8cff051a1c746ed8a7483d71e74baa4179831a0d8c9698443021a1e74a8e81eb0b7200ac243817907863c543c54179a8620f64bb08a0f31860f2a0b6cb7d185633b415f8d3e81bf0d04ba382ad0166110c08697330806586cbc986fb0e061c3409b91f32f4a07cc22d929b055e05b4b1280df26da365cab68bfb172236040be8cfe82db0f6c1ec8d65074613ac2b94081847e01e43ce800d2a5a0464085808082a74f9c22f81788217055c39e810a810308fc03c800d2a5a1e7408c808100f20034a96813b02da10041fd81e125d65d1c1a091f2823304640a94081aa5a04ecba3834101020f8cbb29647264241ea040d52d02761e740ee808107fe072c10c81dd0f4235943308575041e1e3210cc9bf2546164c9f14081821a54b409d81dd01020d04ba3964704325e4431e863f19c508660f886610f1a592c3c4420f84764f8a0eec73d094e60dc4d386cf091105b611f8079001a54b409d948100f20034a969747068207741fe816d07c65d940ffd45d231105b603c823f001a54b4ba3834103ba0ffc1fe818d02fe05cc208810d0f3a593c9f3879f03d602040b681ff16922f245cd895717b505b63ce856705ca01fc0b6945d1cd107feba5866f321a182c75e81ff0da6557a0ffc7931b2e557c35f948f2c0a2dbca2e91fb02fa2d3a040cb7d17d235fc6368133010233b20f5c73d2e9e1c3a0eec17323e61e7441041c387c65d946c081c10842303c6118df1186d07067aa8cdd233905e631b83fd1eed042eaa78e2b2dfe5cac085866e82a71c94324858f1b1e5ebc9828e2b3319046639e87250c92163cbcb8aa31c56573a086c645032a607a006c09b001a4e1c03c409b847e003403c80630136054c6d240ad854e4dac3a28a3706820dac4cc8247049a5bac0bc409b9b4a08fc03c800d00c6046409d94650682320c5fe8b93087a1ccc14684230136368cc0483b7147a20cc4188d011b3a235c412872110aa5dac162409b847e01e4006806317261c5c211828d0e6610f453c8a7714e605cc2a8873d094e5364056845d1cc248dc72e92211b0607040be858f2f2e392c91880b71c5600f4b688f47242220c404d83d307a220941f28899058a187c26f8209227248cc74189e8815b1cf40b9879d015a0704bcb94751c56074c0ec84bf23e604342dc41c19b06513c5c98d0102ae027c6d9817d813e13f434640ad8e7a2e4c53c81730f3a143cc2e84050e1e340439580ad11cd0466a6b947d2f360464223817f032a07346c18d6d190636746d18bfd0e660cd46ee87132bc628f446a88d70dde22cc47783ef0eba18e40ee41799d564d520a9c44306ba1e74a1895a9286a25e4a89836104f613dc50781788277111c065936b0276266208cd4d7088e19fc08c413ba55e09dc64d82e482672fa421e8c6c82331cf4c1b94d72f364e240c6819103b2046435e971902f9046621382a10e7a60dc1ae95f7330e25146f1849b07be283c4df40639b4a08fc006806300f102b611b977480c730fc2108a7902e61e7408c844306c650c40a9813303fe2ff419a8063086a0d044dd907c80c7046453c815303fe2ff419a8d6d25b2360c2d68da30f02110c1b1840902fe513c3ce8173286204cc1568c3f08421d7c0e18d9d1bba1df409d8d010a0a163c3948d571376649405687fd038207140f4847308c2026433780630b064242056c7811186227446b95f30b8a65cc24685d10a9202b4845413b8c7e5e2445b88b51176500c46288010275070e39182270d2e4f8c50781c282771c546d1872f1b3a37743be8e572be61d74347851d06e6071208ccc3f14ee29cc6b6855119061e1409d8da30e5e07ac5fe844726d62664bbe845d22323404a2781191b0507ae39783cf069a108419a843d123208f436286c3281e5c9c4258849052e20d443382ff08ee07b40f595d4827730fc64183cf069a35b43c284210e7a04ec5fe8335041e513c6c185ad043210d41a08e591ae2355a10ccc8317fa10f439e83cf069a10840b99389296e34046ce86750efa23e472b880f10ca22d441c84772f1206641bf420f987e0d3453c81730f3a06542879117022a2a746ab89bb0e1e169c3bf85db1c5a20844218ddb1bbe1daa0ffc44306c610240c692d326d61d14220893f086a143416d931a8233046497f82371b4616b4641878506760964bc9817f2f1222dc45a88d91cc61aa46ce86bf2bad07de3c0878518f904ee39e98370275054e39e983725b2054a0e1d72100e905f625f802c82a71cf4c1b84a708860d8ca1882f906261cf4c1b844306c612c4a1882f90ca638f209dc36b088e032c4cc817d049e078c0c88975097e3eca06fc2ad30ae396c06f84b9049606340a48a6281bf615c72d84bf01bd04469c88078801b01e49c88079027600341b5844702220d74bb99731082205fc0c88d6d0b5a34b432b84ff0c4e22ec40088b5116e535c5c987930c363c3c68081531906369446c81f70432070a0fbca791b46240c35f92911bb9) (ReplayFast.packedGroup 6 0xccc0d182c1b12e36920d1c1a303a6096a0d1c1f30cc217bc02682c103450cce907875b24c1068e33086630ca6150c0d192f71b49068e2f7976528e6532c9dc93812a96068a198c15105d90cbe01580d50fbe11ac196c43106434e446d2425b8f5a369206ac02b1b1a07dc06a810fa722364206ac10f00da5ac4082802b1b1a04d40348d9128e6532c3d6989704b651ec0e881cd03a6387406d80d502f105462388150821f0c84235843117ea06543278ded021d0c86015813501b6639c0868ded06850c7e12896d51d3a1e4218dd41105f5020632e8081118106b68518f69035a46ca18ac0db03550c4e06d8636852f5d2c14b430fa83e1e8c3d2864d0df24ae2081c103199d085610a8e4e8617060c6c043079c4a23c455d400b8a7a352c005865285f73bd4a0042bd8ede1dcc410425d96aa2d7c5a28937171507de001878c827b04f4bd241a1857a097206ac15105f607dc0d08efb1d9a035479f413d827a2fc20b2d7110bd61dbc3b981648603480c2f542d7808e17bc2f594410ede1dcc14f409183be17bc456809084030804c3941b980d210c4bef85b305ad05ce1f181b9034a05cc81e861d030100c6018802f1dc90bfe1f1820faeca07060e09785041d06668d2914b0332425a17dd03120ea3e7c06a907c838b071484d420f841e467217cd2f908a908660a9821885d75d941c342c1a572040416042e39e7e41d40d6918282cb26e4c40415b82ca056a0aed63b0646271a002c9e5034600140ae8c0d08de0dd2169c2d305c61c3a172d1790f1d0b5e7468e8b14510b360168f8319910b2e2f7804d1fc10a7e0638571053e41020b6cf6d02da4542125d2a5217e16f494941bb809a12ec12589a6825f04bc61041a9aeca0696bb381bb0352069477241bb9e1606ec81d42c7aeca0432162d8f308a90b0ecbe81e514025cea15fc14f028e0f8215dc42f088e621a156d121034a4152037c2ad00dd0ade9fb8c16855f060431f863d025e302a156c5550ab24072053c0a72791056e76982bb02b640aa022c1e503c6052cbef403f808a00fc7ef901114a2407a10ac2151dde066c8224215835a0664789419d833a0852153c9d1231d059e7658f9d035a3f420afc97702ce057a14dc81f0e5202ac8cb8e270a910a6632980ab232e3e0a14bd97d04d90336a81916b01990a4e07783152f0d057e0af91a482c715642aa8ff082bf057c0b1905a851f57dc9a0936885170b5418782068503021c0cb801b04d906be0d791b484db65447f0814b032d099e1a08265ae8e06ca130c44d31990946304860700e9025633f80948083010401f8fae849f1b34a44424d982a6412121c14f044e078211ac14f2aba4d9a119c06d2d6204640bb814f14c5089e0a7844d31350866a4585251209085679191b28347498488392270346401a107c95f20a107de8678fbf01aa44c20f5d11f1fa646bc71d91b0835f42940d68f6a8347035490240059fa6437c8c18005231505760ae920e833b068c0ce81af2085068e89181a320b1049e093812e80d310840344039a01200e488441dd865e0c820e2d1a9035a3d820e1c045007e3ffa0dad1a5212e06b47ae41b1a292423c0cc919c834f17acaba99528287077c76b88f6826b04dc09a95530285067e26f85fc82fb105c5a540d78e4a035c4df406d80da64f20bcd26322920694847402b822200aa0b9d153215206847b7416d8342429a0aecffd220600148fe415380d625a20a8d07d1e8a068489b413b86820e7a097c3cf18b50466ae18177237d02063ed8ae080c710f45dd402b8056018a034c417180d00ae004952d2ed2019c01592cf00126244040952d25e601a2082c0591b95035e03896f2807348a406a92068057003401c8079082208fc01594a3312254b4a57806982da035c140974d00d1035e6928c1919b22dcc97a8d0a807300e411f800d0c9218e403c8411312200aca968d8101ae0a04c908b91027633fa06bc02b1a5600e6006823f00f200ac3cf86490c726244a96879d02321044082803900d204bc1409921027664846738c0f273222d444e80d7269d04ee19b93751e1e081444288810cae0a2c41e88b102ba309a097cb7916da4e6445b8887145a035e246826e80d30a04c90806901ae4e6432b88b7116a3c3ca018829107a33dc60789652e2a176ca8c8cfd1792569c62740d79ace309a034ca09169e2de45b6896d024e16040d3403982e610443ce8c191a2633645b98d0b024e4bd419b809f14e234940bf80392a9e01a4c3384470886099c3a34039824e10446d38ee30682035c01c97312a6a3ba41a581f708b635c2082cb7d1a3630ac6ae8a3119da34fc0b68337013e1dfc093821526ea558c1028be9110a222c376828f052600e444e883d11ae20044168d7f269e176c0e282c326b65f2c24781050ec5046609b966917862082086c10d023206c40cf903a8233453484c410da23a469c0d2905081bf037c84c91a7035a3d7a06fd943036206d477240ad84120f8c0e182d708d500ae0068079047e043404084292a5a5514adb92f3031a1bd4abe802b0b725362040c23f001a01e404080ad0c261bec3d140adaa5a1e7408c813b02165d1c1a080ad01be072c9cf8663137e4eb206fc10b015a591c0f8810d25e605b43c987a52bb608cc33180072c9627fc94d837503ba119cc258c0f1736365c0be40ad88d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1401281f1026e07cc3ef80950cc2528c05380af2a9e022c39387a705b200fc8b593210daa3892053c00b295e001204ac02b0016001401281f1026e1f7c33380738c92035a01fc45500631f44bb2932121210096005802528ce1bcc3d0802b004a1eb400580050fbe51cca659391026a00c401f81d70c9201cc32f991680e700ac0129391001600143ef9473299604d43d68031007e25240ec81d70b9a19bc30097c3098e47dc03981c502ce44142ac875501023d8a039c2b708e627d415b8473014d00fe31b88f7070e1924217847108e647ccb9e95ab2cee17ec8094031805600949c887ad2996001401881d71292654404397df059616ccb8640318056009476b8005026a4e44a3394cb28e61f7c08d8031035604341ce812f030218f41a140318056002c00281350fbe173432480310cbe149c6a580f1265e057c03984ed09ea56ac0119693293600fc4fb9565012a06644c8985f0eae07b48c44095856e11c42398fb724ba465449882a722e100c6002800b0c9200ac09a87df0f2e19bc30085e3006253ac9368e9f23ee430a018d2f3033a1b543aa81dc804b00ac00580050fbe0094b27803101aa0254324865f01af5d94695932131ea33fa06ac005004a002c0a187270f42002c0128005028600ac06b89492fbe052c06a8455006218042d986490a2e45ac71940d782864704215958d01de11aa04ad76501bd01466aa8253199d00c6015800b000a0094b2787df0f2e19bc33596d32de2192417f879f01ae02540ae952d08020ffcbb2817903aa58ac0e180312dd601ccb3b40318056002c00287df2eca00c40da866b0c9219bc2e68ed5020e0c8c14792bd31161b546c98051132105e62f7807f01d654220aec797012a593cbb28c812642333c21c9090812b075c1fe85ef1292139c04a84c681af593c17f828901ae54b41a097652e8e07fa06bcbfb1aaa33fc66797f71b0101460af985e804b00ac00580050fbe035c3009553058e0bac324865f15be077c0a585e32c6a0144a9680b32ef6009424f815d0f3e11aa0aec0b3004602d4035822d2ef600ac00287df0d3e080c86140518056001400587df058e192456f81df0296078c3cb824d02f20574393805082f32994383415d8f2e0a4c861879724da1de424f836d061247da06bc02b001600143ef87970cde19acb69864900724bac1758adf2dfe149c6a5958103c61c9ca96807309da139c27a8023049a52eca4d825904620a4c173841101ae5d9489789910d46368206bd76513221f8c6c08d97187a35c4708403983be17bc0758d86800b002c3cb802b01ae0e6c0a789b9026a1bc4a4c878b0072662c034878d03ee113c2d7944b269a1c9c38f818f032632e40bc8deb131a5cac117817d25960b340ec93bd03de40640024129818e185a06bc00b005606c4094815d03961bc406b806882bb00ac09492f700161bc409a878b007201a43c6944b125a1bcc393871f000619a40f7981704cd04a60d8800b0f2e00ac0ed96b100da04140e6994503961eb4378878b007201a475b878d03ee0bbc2d7944b032a063c08097f30e4e1c7cb7392cd145605f40ae812883b706c4005879700561bc409a803900d21e342d7944b032a063c39380030b3628acb95817d038206b460684731c9906c601581b100160c3c01541b183ee1bc20d3c1f3312e053c3cb85ef046a17aca57844d0eee1dcc057954f27b6022ca8f81bb0e8e0b4a0d1c14f0cde17bc2f584e7098e1ddc35993da82f307349b3836706ca58440e596b1029e064c75c92cb00d21f1c4d44173b12210bc480416da95e553a0a1d75d28fe5caa079c3fd085d03560f294af15bd01a60fb87a280731e340018a22801700ac01c80d50092051c0a1800b0c065b543c882851bde13ac4d3937080170c840a1802b01aa051c0248039001603cc03486032b7e0c7a034c0d502da002e0a1802b01aa051c02480390016180c10d9370801700ac06a814b25d6050c2188069029e17346d294670f5a1c040eb81db257206c447b81ab0016194c337819d0a8258d423981ea8287050c087c10f0861050e01c802b01aa051c99c80d525d600ac18a80d983ae185206ac02b01aa10c49c8817901b1035606a80390056050c9c8817302f31f7c6d24173ab62584422398412c4606441654143834200e406a80f3005601a406c87df1b4a51cca65946725ee1eb4c4b95ab068e1c040e681d32882272495c969d02f20adc09781810c7a4a0c93e85592011036601c80d501b256c206ac02b01aa1f7c196802b01aa1f7c190802b01aa1f7c0d0803900d23694a3995ab25ee1f7ca65933b28ce1bf43cc8143288205cc0df93d72fbe25242d98e3282e7197c0b98dd10eaa06b20b9d95d2bf25684bef40d58056035421881f70641035649a81a1007200ac06a81ab037e364433e80872e0251cca339391312e4f5c16782dd034e378cad6935912925de4142976d28ae1bc206ac10f007200ac6c8879928e6532cc4b95ab2882193c2d78a610be100e601580d50fbe0cb4197803902db074412d403986420cbc03481a300720684199802b266a05b46d2989702e5068609a802a80730cbc199802b01aa0cbc0d1964700d207cc99a81791b4a51cca65946725ee625c76b8181025e18f401c82570341068e034832f005603540d1813506660cc20d1c1a30667073412d41a38cc6) (ReplayFast.packedGroup 6 0xe402380810f120a1c15f85ef0bd627643bb87730b5e16c4005808503b2023401282cb140209b40a982ab010e4f9ca5186d91526621a043d5d10f2e1e7c32685710af60c94c524085805600140288031026a00e40408789050e0afc2f785eb0b625744a3385af0016276402391f303c2021c042851f011f0cd45f84087aa5a0aea042c02b000a1e2414382bf0bd616bc01881350c6e1934005879f03c217bc2d895d128ce0be429780fc81030c4c0ec81d506023ddc22f93e6807300ac02881350062001401c80810f2e1e2414382bf0bde17ac0f287730b5e16c42d9800b07fa03cc02781970e4e1934055988120de5b84af0408180a200e406c8073807200ac09a8031060207945fa81be807300e400240518062001401583e30bf2306c0a789b90bde17ac3b78773057a1bc4337866b00a215ac71086db011a023c47b84310f3e1924a8440518de219ac337802b000a0f8c0a785eb057a17bcb8898970062077c0f2844d00a2194cb4480730366547cba34073804a024cb8889b932a2053c2f585b10bde10bc3cf82e902ca09fcb70969280a352bc6d24031800a00ac0188087004a054cac680510cde14f43354051806200140158087004a054cac68051318e0a049c880731b210146043802502a60144039d58d2d86547cc53837880a303641804025829e26e4b88802480630684002802b00620f8c03980511c5600e2039c66f0cd614f456f8175050e5012028c00500560684018805115be01cca3c810f035501ce1f18adf0e52021411d81530a7a14d406d80cd0f120b5c0a3964a80a300ac00281a100620f8c01cc175050e1e22018c14f048605340ef85ef0bd634c40238e2b15be1dbc394829e804b6544165400b944206fa002c02b0016001401289b9006210bc01c8051039a08d433087a480a300ac01289b900160014018803902e625240a780d1089a10bc1a0846a807300ac01289b9006210bc0a7813500720c340ef4039805600940a7800503e200e4091844d048e08d43008a62807300ac0058005004a26e4018842f02fa04d4a57954f05da0d040a84031804a0014005802b0e4e00e401881cd19ca08d2018c005001600ac0189483004a26e401c9481029e09840284039800a00ac0058025006204d40a680390e4e52bc67280050056002c0128031026a053401c81f303e21c9cc4b87df152a4b6c02684b72d12130c3bb8d6500ea47dc9ed8277008b4c847124039829e1c9ca4081e103be011c06280c715be0b341b293db13260802018c00b0e4e0094002802b007200c400587270056009400280450c0201cc2d78645269a064cc21971b0c624c744e793da80e700c40158025029e26e44a480d1089a002c00294af00a3625c3ef817f2a3e10440288d80808b26e40a78a5702ca25240d140318056002c0028025026a52bc3938031007333940f98727029e08d496d81a70bde11343bb93db132606ec1009833288100c60a781e103be089c31b97ef0062180432f8eed0eb61d5418d91f2806300e433740258056002c002803103e204dc3ef802525ee01140b680732eca2e449908cff013e3b92039c6490e4a5ec2022c02b001600143ef802529064bdca9694af01020c2c66740318056002c00287df004a520c97b94810062554c039817f008a042cbb28d81038210445c893211aaa1aac67f4045808a01cc0c8817f0056002c00280312aa60094a4087df29064bdc393842b05424bcc0568de280e7011400580050062554c01294812a5a60f4085813a808b00ac00580050062554c01294810fbe520c97b808102fe01cc022865f085e06aa040cd811aaa30f46678cff2fba5d34112404580160f9c393802b000a00c4aa980252902520c97b879700e6197c2ca80450c6d01ce018802b004a4bdc487814b2c6a001400594810aea2b7c0394031804a0014005948100561f7ca4192f70aa21734018952d021602540bf964f014a0754bb28d81038207140b3841101024c846aa8a7119fd0296015800b000a0254b278025290200c4a96810b0cde1f7c97b85ef0ad601fc1074095804a00140059481005600c4a96810b0fbe04d4c1e834101173e648f94031800a0094005948100561f7c97b8031021610bc03992f302fe040a018c02b004a4bdc00580050fbe19bc2c994932902520c3cb872707ce0114039964f011601240a381d7014a00c2045c5ef052e159416240738056009497b80050fbe04d4175404595be5e1c022874508a900fe03f92f2804b002c00280253122097a012c005001600ac01281f3007e072403986650bde52bc6c340738056009401f81cd0f5a002c00281f1026e1f7ca5780d6807f00ac0058005004a07c409b87df007e4e44a9680730cc605b40d44073801600fca96802b2722001401281f1026e1f7c0b68073035100fe0158005004a07c409b87df007e022ca3994cb28ce1eb437981d103a6025481186612dce069453482b7055e0e9204ac02b001600140f88137288217bcad58d6509d6001a045d7652642333c185903a807f00940058005007e4f0c012802b007e1eb40e894670de63b5ca659473001600140f881370fbe1734a2085ef099e56ac6b284eb2702022c55d8e2513c60c1c07d87ef0b861f6c8ff92191c5e400a045c1811c4a278c0938183180900fe0058005004a00fca57954f0e4e359201fc02b0016)) (q (ReplayFast.packedGroup 6 0x11ac4ee878881ef010c06d9391299651ccc4b92f715322c3c5978ac315f6213456c40db8cde010ca65939125ee01e400287ad28ce4c5437980db0ca614dc2cb853d2e8a510436a81d7021232fc17d40db800a010c337939100f21eb498a98970f1a194cae585990079036607b8ac680872cdc06c80430c86360a021c005013619bc06d865309823694b88879b000a15dcc288143280a243474c80fb020e1e34273968911fe0754143906b070a2e1c021948f03665394191974681b7001406d866e82871e341c1810681b3036459b413b8cee0a5498140db8b26165406d41378ce6507209ac673076504be33995fa825719ccaf441298ce641b2093c6733101048e3398a84823719cc4c141198ce6637208bc6730769043e33998b0821b19cc4b5410b8ce65422083c6732fe5040e3398538820319ccb7240898ce6022207ec6732b4103ee339934a81e719ccb1540f18ce65762076c6732bcd03a6339951c81cb19cc38740df8ce61de206cc66f01b2165c2cc800501b70ef46d240d98c36194a06bc32b0bdd03561a78353156a544c562403186ba00c2068c4df0bfe4fe4095401595d62c645628a8f002a2cc205acc5f16ae31e404f84931e4d01ae2248a98804702d4bbd806b004502ce33985f680472b7c05980b50646008c17940cd8a1e04a448340b189261b7a056c7df03ed01a63ef8068810b1ccc04240ab8c0e2762053c73f036d02963c283ae812b000c68f40918efa0dc2047c97503c5021e2798530810b10ec9a240818ef62562039cfc32e7501564ce83488007180c001405180061842021c53d01e230944ee4041883a010a015c05f00b21692012c01b00b604c2005c003000100160158005001605dc0128051004a01cc00580170f2e00ac00295c30232598408280ed01ea039c0a789b907e60104001879f085e17bc2f587892e220f9c2d9864d053641bc02a8811011e00ac002800b2b8603b401280f500e604644dc8041085e0f9c001971107e619343cf87890f2e053c2f585b3020a59842f7829b20de01541198437311a104400b81e9079a11dc43288b31a4635d416f97c11a910106039802500560014005811913720fccae180e701ea598400b87a3283e547c4df864d02fa5c442c18377008101ce0158025000a002c0bb807300a3180c0f9805080e700140058119312e3642028c035029e0212022d54b00834a043ab9226806b17bc02689d9138100c6795840e804b001401583e31372009402780350f4a0096005800502ee1b9c1f193a52cd2625cb1286630089002e01580250062002c020860300061e92020c00b004a01040188aef000a1e5c01583e3137225ac02781be808300c400280250056010430183e31836053ca578038801700ac00280250016180c1f180310b06045c32f95530c92306c0a780392abd002e012955300621e5c002802b008201440a789b9312e000c3d188f72a3e002ca0f86f502fa16bc0c7819333160ec465c82cd03ca286c1bb81ac80a300ac002802500620104aa9858302f6522c00181b30eae3742020c003061e547ca0f972a80732b7c3e54031804a00ac01a8603026a000c18a8031037e36440159391312e4f5c6f681b8806300ac01280350c0e0014301817b0c9e1e6c2d7998b020200c414180e529160afc19c4031805600d409a80250c06000c01881b31b2251cca338ee7310d00c60158035026a00943018003062a193c002819302f63644a3398970e060862012c0050056009414182bf0bde0134018866f0cd603dcb3f84e700ea01043cb864900721e243fb8e952a1100e614182bf0bde139c07b87c905060afc01c81e4808300ac002802505060afc2f7804d006219bc07b84e700ea19ac01a878930a217ac32985b12a6e14ec29796e125f100d600282c107c500c60158005004a0a0c15f85ef006a03a4020879700621e242f587f70ee616bc2d887a32ba201440ec82c280a3078496b8091067d00c60208797004a00d4074802b000a0a0c15f85ef009a00c41f185f913725c4499485eb0ee6002c21788ad1c420d1a020c035005600140128283057e17bc0268031026a17ac189876f0eee16bc0468301059609b40df82ab086a0b6c1454035805600140128283057e17bc018817503ca4c4c01a8797007227643c485eb0ee616bc005841101e60b6c03f804f310218e4356944125ee02c201cc3e3274a1134a9b4035800a0094141802b057e01cc6c64025800a00ac02880250cde19ac01a804701d600e43249405050e13d44ee82bf0f924a1a01cc035004a19ac337802b00a200c402081d9011a075416593bf30a259fc14b9623007210d2020c035004a19ac337802b000a014409a803111ee36a46ff8431086a26e40438039808e17bcc2885eb280a194c2d882990a5e57441704035804a19ac337802b000a014409a80310b9a00e452b8649280a0a1c27a82bf02ea533c2f785eb2cfe16c4b708035137201fc0a992f30f4626246fa4035806a056c3cb8ed531021c9c3cf871f02fa06cc6f581af00820b8c84f826309b500e6012802b000a014401c8081029e021e0a38085ac965012040c66b0cde17bc9df98510bd60794b3f94050ca616c4b70853b0a5e5154c404039804a19ac337802b000a04d401888f703c605d4218843504fe0fec40f82e9257214ec32940258056001402881350062) (q (ReplayFast.packedGroup 6 0x2ed459c4175a33e037a0b9d4a92716130c253824521aa051c94340ff8d82115a015c047009a03fccbf802a82db130ca5f41678b5613f4a5940c9800a2ac2044c0890191050e0018142823f047c59141659d76000c704415f81fa5f7a0aec2871d39056639e938b01ca4e149c1415182a2180c09641518c06049a09dc6df217a16f4950411188762b6a004c111001104e639b823d26c104de301866a8267180c000412d808619aa093c0492899047e9c8947315a22a64a33989729961bcc55f8b1d066a1e8c208893680cb10ec93b80648233282c0428c991a92351c580810b8896001498b8066810b3524378812718b21e5437080850d7e042c5ba8291282a105419b885b106a2314a3992f717ae04646828733081a350417e852c8217042c08f8c1c810b042c60e808516ea047ec608d46810b042c60e808506be049c62c841528e6256c5eb97c50929021608f8dc50d7e049c62c947317ae532c6a1823d10aa23743de8084823f1e64000800b023651cc09b8d3717ae04b4a6586bf0e66000408d8d37024e31643ca86e11a8604ec27f811e825b51cc5eb8733024e31640858c1d0f2a1b8435a8d43072208f409693e10276187c906412da8e6049c0858c1d0d821bc46a094fd16ea105408c41279a92042c60e8d470de2048e1eb951328ce00043798068823f4bdc682410b86de042a08ccbd718b25cd424a410b800a2c0207dc337066a2ceca398b6c8013002404d40f7843a390413e835681d710a4bb940e9808619c206bc1cd2f35035607b818a814b21d40524009800a263c00440d3ac5a15d439e8ca4819f0c74065815881732b6c21c8ac4814b2e9421c8bba812b119c345408b8b0228b447a875c8087010c00a8053312e191432480950cde022c58a40958cde532ca398797000a63049c896ff00f21eb497b83412b0e025407d8b3f23e5014e00a80430c8a2c64029801500860014a8986451b01014e00a80430c8a2c640218645002a360400280150086192432287973182014c00485cd26e21f7ca0296ff01660f7c2dd95cb13ba533c06780eb00c6523c05282f1024e046405387a3025a47cc1c1847501be3ee47c1807701721f744308658814b1154099815e80c74bcc1c4987680a70014c6084292a8a4fccbb983410cde014cac39595167e06ca029d49300c500560218053014a005205acaed157a213458140a5a8e60ad433794cb312e19249c8808b0f5a10dc56b82950f262b9c5608b2d066a13f438a88e08117532c324879725ee1e34a3387892b96561c379948f2c961e8c1c4812330ed018e2c983bc802b014c59a80430c92014c57587151612005456d86450c7203540459513156a018c3c4878d0d961b4459883db0e5e524c4e58afd0cee1e4c58887710f021bac23d408b961219245758adb0f2e2b1405a879f01162c449b887df280a0a1cae594cf014a63040a9964b00c60afc943987705a2042a052cadb085e2a3c1c48291282a61dc42d8a431655022e56d864915d62c2456280b50f3e10e406a85ab09fa1c543c986390f0a029415899130efe07f41fb866f108e05fc2bf83ad011604e49cc890f15f902962088adb158a10e45848aeb085e2a3c1b787bf05225054104970510b621740c2818711b2290c3dd8b2b11c65eccbb7847916622a6c39780a4816b4bcca8f8b2b151e0a44a0a8a4310b500fe2868412802b014c59a805300861924a968015137227ec07487892f722bac0218645007e014c031c4fd0f121afc31c8b0914122cac24982170cdd00fe3cb871f04dd00563248aeb0c72191432480632a5a2c2455a87150cde15fc00a87df280a08ec0a9964b0b3e051c94389890fce00fa00acac5069a1dfc1e78a8f066e107c2d584fd0f262c443c2808b2f1a238c0bf8771307a0ad4399828d087a5c9c71c8015046e08e4595408b869a22dc45a88871cae53dc2918b2b16621234115406388525514979817f2bea08245758b091be22caa029c0430c9219143cb800500a651ccc4b98c10cde532cb7f939100f21eb497b94672b0e0d0437980fb00c6022c04ac94903ae035a031c7a329961e34a0280952b96523a029c00500866304021864902a2014c004866f19c600146468cff16da0a4420e95130fbe313c1ee83df0872283c0698cd880a7001402198c100a605440318b910492333a031c0530b56054400480050086192432287972a264dc4a0287df2dfe0a8c27a80b3007a533c0758063024e1e8c08c838923e661dc23a80b5006e0cdc5b14063801200149b882a32a2616ac22a81e302fe5e3445b88292e8e047c73d803700c5049e3cf963d086e057208cc7970f46049c1c4873f30ee5342029cd5502a200242e680050086192432287972a264dc4a0287df31825bfc4cf84f5016600f4a6780cf01d65c940ae879f07060e2406f98770b66523c08c821f042a47cc22a805308ea0bc405388a91f723e0c3ea807701710466b9281190e7e11540afd7471cf505760049371280a13d43ef80052a261e8c97988f712c61bcc37d948f03ae1154b7b815bac4e0c9a0a8c005008610a4bb986492a5a5514979834127e657d4235838d04c9053621c80d282471e243c683830245010619b804081ef10443d140dba5e655f4aa240d996f66304614404381b62ccc337804329964e4497b87ad01b203dc4868e990ca616642cb83bd0862) (ReplayFast.packedGroup 6 0x84c38d85ab0efa1f143da87cf103601ec09080810592209c41188c3107a07ec970837d07ea551c0c383a1060a024434981f909221ec2048c6a3048102062128057014501ee1488419069e084c38d877d14aa4e540c380a280af106403d8503034d00be34281af119a16ac00781ad0efa1e4c27e8719092618ec0da821325ea387c7148cb70102233c017809d09c6222445085231c9206ac0db894b0312015c04888af0ba6067a0dbc27104e6399456d41899c3e233c4508e4902421df40d5871909fa18ec24988890a4616ac109808109c638a46f8807b25ea574c3fa87591bf60a440c441b5800a2a3a0d7c1ad0efa00145848aeb151e084c70f8df111a205fc4168843083e5c5cabd8a992a6a2b12007c00f000a2baa007c1ad0efa19d43c984fd02fa16ac29584930c7638fc15c93491c6a232446788b111425e34724934f00f604840d785d10ba611f4407834f06a2252c00741af82fa06bc0d641b1896a19e20d7c5ab057218ec71a877d09fa37dc26f9349119e22840d585810bfa22a445e865c835b001455a41ab8b5618ec2498e4902c217020d4c63b0cd619b42f9857f0271069e2d58291069e29541fa885b10ba500c3dd92bf0b7e18920bec005161105e65db8bbb02f24bdc5d441799756069c5d785ab03522e545dc8bb10266544c5ce81a7175e52bc0be98c1174e2eb454c85810cae05e20d4cbb10266069c5d784ff0efe2ee4a5780170f122e9c02186bf0c761604a518df71765069e5d8992917710696a578b2283471ab407241a197124e9c156419db18200120ccca43113e39220cac77b28da17020c8c6c11bed063e53388aa8303338c66f81810002338400b812d0231060608c8ce119be05f6a3386f30c06005c02187a082f71b4c114869880cb0194418876707c905be69f8d3d1a76005c0b781188023130c0084175802e05be099812c800f001c0ba40e9800e03a2085c007021504b6003812c807f001c01f4015800e0052029c00700a5010e0038042819b001c066416d800e09a2018c0070061056600383bc8277001c8d64127800e093a08ac00704a1041600383a281b7001c24b40af800e0452043c007134d00f6003803c80eb001c8dc406f800e283a030c0071b9d017e003841280bb001c4ca405b800e253a02cc0070c61013600388368097001cb634049800e4c52023c007244500ee00391cc805b001c70e402b800e4e82012c0071d7d007e00383da803b001c75e401b800e23aa00cc0070059002603a800780de001400c98c1008e01340048575000e0074030842901b50066037800d000f01bc02c802b024e007cc2187770f32001402e8049009a5bdc02d813b07d2059c00c8025072a4c24a39834700be3e24cc5800900364e440cb8006803f00ac0938049009a5bdc004804700de001402c804b0032007c02e805f0076198453687a128f2385c37986fb015e127c4f88349064e5d1c73a403b8056012402696f700de0014004801b0032007402381df14da63043368645032e01fc06d402b948e00ac08280470092501a015c1050036006402380493316065c0ef400980b6016401581f500125d2a015c03b00560564043865f024d056601d8665024d00ee015800900de00149998078805701bc0158009009a0124ba586650bde0032015c05900be00aa004c05900be0024015c5a30056291a004c03b001201bc02d8059009a012402e805f02de26840ac83fd02da167c967809b2dee36920b6c06f009a0124506817b0cbe1e8c0b6417b803201bc02c804d008e6634057805b003604c40df416f80de016402f819500f2049cafc85af0cbe4b1c2cf403b839a002601d805b00b207d401d806f009a012433286630bde00220b6c5ef0135059e08683928077011c01d415980b60164023804900ba017ca0389a0810f19ac02c87a1141a021a09dc04b009211441a241398e32059a076c6bf027101c60bd924a80df251c02d805901da07d403881cd1bce24bc09d94a31272013400c801f008e012402f8929004a128c3bd806f0afe0564057892309fa124c31d8df72532443c85c8f7d202e4a2c946415981da016402d8947295e07d2037c92900b6016407681f5128e01c40e68de7125e04ec02680470aea2494037863b295e248a09dc0ed00b2016c0fa8947009a007c023804900be198c33086490aea24a401285ef093e24944958657027503b64a380ed2a3e253402e815900b605b41f480ed00b20d24235416db2da03b44a3805900ba017c1a4846b25e6523c3c48133126505660ac807081db01c4076815988a22532076c0ed123e10444a3805b00b2017402f891b02b2244c2168917079e2534038996d08a624f41d58a9882b3246c076891f00e2505442d8835129a65b4229893d30122a62076c07108962532038d74b129a251c00b894280df01bc814401182fa01c4c7d816f2a365c0c39e98372a3613dc9c5827b00e263ec0b780750eca05b4b90859100224b34af6870b0a9a144407680df02ea00b41b48c7080e3546c9c5827b0e7a01c4b81878728ce063c00892a3030101c62f1873d0eca24b494380710ae6540c37c815880e34a1c0384159a8d63632038c76f2a364e2c39e97d500e21414390857d01ca0c640ac418f8ae61be40c0c0691b2105f6a8d84f7271609ec39e98370c0a283c5a9417b9ff2155c9294179806e)))) (q (q (ReplayFast.packedGroup 6 0x124c5218199247e216c08e834100ba5054562405d889a261a026c0230f4a51e459a8ae725ee01aa011c05700461e843d2842928f2528c3cb86f1324e08fc00180ad0286544c1c1838b01be385408c8141009a55dc50b92a2809b166c1bb824a8047385ca5187970046013437840238f421bcc3d787a50de2008c001820c80472c8c37887a528f2385ca51823f015a1e241ee838b00464ec464d94eb06921194a68805d06ed008e3d28b230156008c1c580ad00cd02ae3d0872728f21e9421486fb0de6037419481d5047e030c05680ab00790376b958b23138e5d1c09f8f4680472c8c3d284290f421c9ca3c8023138e5d1c0d0954f2f49008e3d087270df61bcca3c8023065218dc07396b100da08fc08a815880930124093878a809b544c0868986807f013401f40cf809a033a044c1010111002e005823e805f197c017407b8cbe01ea010c0210205017e026805e817f1e6c078816c8163180c01a40a19442193a04ed6890ae9022e2748787026a0eec08b84872d65002627a8591001102162798665207d01ee331804280930574135402b9f860d22005c05728e600ac005817902162fba005c057000a51cc5f7807b28e62e7cc6092f70f5a532ca338b4117962fac37982910e2e50543d1885b0016204c0248be280f70d6cc3d83d70de100ae02b800500560cd4a659391312e1eb4a338cbb0de22b5462084370de663043d1878316b2002c14680ed0f1100ae02b94cb312e4bdc20b808500f64b040158c72810b34745278c5080f7216c37894670de61eb4c4b8295000a01ec5278c7331821e8c5a8800b0e2e01244098c6680f74b84431885d0f76216c414833528ce1bcc3d68437299600146c498c10f4601a45bf800b079a071c0248477033635bcbe0808480570014960830302361bc4091831718cd006e0158b37002b00ac5998519005601ec32a94731532519c379807d0cc604cc00a80910c722c1ca65879909f62cbc19a801b01fe2ca200dc7310e2a1a5c3c4878d01e21afc00d9085011616f4927407b80562ccc03d8133013a2c3c09b87ad0cce03d40e88034813b00ac0489391312e51cc56c94cb1586044c54c407b964200ae040807b0056024427d8015023e64a458a92f3164e2c143bd863b0322532c596408180562cd203dc02b166a1044a658b2d28e6625c9c88a991582293c56b406b882200ac04884fb0e622cd4c9487a129462c543938b270f262a2c33a833700f62b5c21493931c720a34035407baf42216ca0a9897158100ae04e87a10122005428c8639010202840588645017e1dc4301807b0fbe4dc43a6828703e600ac0438e9d006a1b440e786df1612124c59540bf89f61cc438a8eb11d6a2c2458c85ab11c6470c45b8887111e231446596d71d1215842468b2b29361afc159875c8163020459140a3802e01f204ec6f328ce02740488015164618e4393864516322a3c3c9871f0e621c545958b09001e0554148828d15b603ac54c40a18b363bdc017409d8a320274050859d01ea167c27a87888143047c04e85190f521e9438f87270142000c30580bf0906622c5478091066e2cac584877b092606a49208fef16321574b8d84c524750286335811e813b047c04e8017026619c204ec7270e3e047c33685192a9e199c3d280910a32000c30598790a361dc4a3b971b16562c240e584c50161024657d8afd324e2be457d8afd0103005c02b807d8266010a00ac5810a3227f42bf8afb15f22bf4c94801702662bc400a867080bb130c02e972102e501eea02811e80af047c5904053965600ce0078b1880032c3c5888b0d161600043c68789002e010c03a402f8cc6014a007c005001e069459b400f801e00bc0028ada805f00bc002952d166d003e00781ad00ae1a2403d889b0066338c57585ab0c7a4d3a019c07b1136220400780570d1206b4108868700660d3c01782b10efa13f40be85ab0c765fc49a78e490356170429180dd06f6138c4a587c127ba05a4050807d2e0901ee0be81ad069e1df433a87930b56203c007805700f622c4bee88e309fa1a1c35f808111be02445888b23280a2cd2048c63b0ba61d2c09c4081835a015c03d88b12f1a186c0c38185069e1df433a87930b56203cbee88e3052a2a6404085cd0f0a1e043b88ac5063a2cc2040c02f129622c4bc6863b0b5613f40078689035a082c343803305621df404081390b82138444f88872fe203740b487cf10d61ecc3608a2d0361020635f85f30f122cd203dd2e11162338c57586e30dde024202bc0570dde01ec458808119c62bac048c5ab0c7a6162040c07b00ae1bbc37281ad069e00bc158877d02fa22c433a87930b56124c31d8df12a1638a465b97dd101e065446785d31112228429181ab01ba063c0cf407b835a232403d950b02f9015e02b85ab02f9015e02b81ad119201eca858b0931fe217c371407b90720d3c6718aeb0836660202bc1ad25c21b8c57581ad25c21b8c00786750f2613f438c88df1612124c31d950b119e2224c07402f801e06b43be86850cea1e4c0d788cd0b5600bc4f789eb16da323438d8213069e106414884250d8e0204a299961059209c403d8057014604943e7838114aa207441f8839030a500c970880f0d26551c24887b30f860e9c17a8090810310641a782130d7e1df4413883d06fa0f343c58cfe80f710941488419069e) (q (ReplayFast.packedGroup 6 0x630499984292a8a4fcc22381cd00860d04ba3959d0365006e0138023005e52bcc608c8d266610a4aa2835d27e6110c22381d9039a010c1a080f9002a182c00d4027804600bca5798c10022004c3cb83ed030601e4013818101f600549b88603280a07cc07880b1259a5d4c0e4804c804f0fb403c98c1002201045bb85ab2fee2e4401b8b4900b62d5a008c011312219144808023009d00460098d79004e32d458c800500f2105c1b78023295e6444676829102de1dec249802f16320cdc10297ab1a36209c00888c32be635fa013c027000a2c62013d89100466304a579333085255149f9802f088e06340e680e9003e0d0459f8e0b0365004e0138029294600bc00a871f2b6e05ec0098078804f4bcc01498c1294600bc32286490e3e1e5c00f8aeb0102032c3a29355011215d4386803b0a1a5a24025949b2c42009c27580cf010e5a6c096808f3202280c09492af02564b5a014c0050052528c3248aeb294600bc32492f30102011403096890aea2b7c02495d70e8213c4a9b94108093528c9798649005e0204022804915310186a5192f30c9200bc040804515325394024c2d5066a003a022c29d019615d4b44963729ca088427582d5019e5a6cc804029a94600bc32492f3085e001400f844715d6020407b80cb013a61da00fc3411db6003a009d3710026501200ec16312e5004e3688086801f012459b8015002619843c680490c921914584801303d201ec1e6800f003a2c64575925311c61d5445d806510d25484979401d8026012400781770c922bac04080150cc201ec0f9801d0aea05743c4401d83a6072c0e7801e802701ec0248043002a2cdc3cb86490c8a2bac040801d0f0e00a47e38adf08da59b4022801300fe057c0ef401d8092005459b864915d60204322807b26e22c44ab180430c7200747e38473242e1d5490f401d88d62bac3cb860b25124dc458485f30d7e38d4595880d0da600745a9990d2d124f8c070987680930054051807d00f619843d6844b0f1251cc54c8ad925ee1e3414386bf0f5a07440bb879901660f3402481d328ce1cb43798437299607cc228808702ba018401a8697000202d4037841103162ca4b7682090cea2a6414a87950e2627e4464882f1146237cb68855b0ea501be54c80b516ca3edc36f85bd249e15549234049a4ae1e3492987ad25ee074ca6587990166074484590ff02c203442de9241267e5bdc92580710bae344200fd139246248cc2ea90f4802b005459a80150de2007c03780053182008ca578b910c8a33fc19b84231aaa36040208205199e0a34214977317f50056378801f00de1544024836f000a52bc00a4049a996625ca3999290aa20324c608023295e4e4403d8015010613fc02440839af62f9463480d9010633a200ac01515cd0126a3983411f32532cc4b94670de6035412e8049012a32245e28c4b149e33e204ac7930b020104733868d02f1007e04a80b91b0234ac378806f166a0014c608023295e2e440178cff0082333cadb9545003e4cca05cc09500de1bc405c8005318252bc9c892f716e2345c649804119ad02e697b8af8812b01bc04a99290de1025603786f10c8a008c0028b3480df3694a3394730e764e44c4b9463199a367c5fc8c7f012a24da003c575097a179c0a380f30392001c016803b00dd02ae553805d897a0172042c1430c9901be2bc8703287d01762d792c50326001a023d7a91fd900fea948149028a04c2019c7450111007e0ec89be803756741c9839704fe00f4b4c400f8036003c21b80b901565c8c2148b368037003c1eb8b34801f10dc042800f003e54d400d8177039600ca00dc17707b2011c01f801b00b900fe1b5803f26a9011e0378047016f006c575405d95d652bc59b403387d64e94be6401f9532003c042805d03e62cdca968a8f166a007c1ec81050d7e1b44a098b2a801f003c0888a98801f021421b81f302ee2cdc00783eb2c4a4e9413f827926da0c8c59581cb1bce00ca007c01f07b2097c0828b19001e1b4459540858156021405c40ab953210f4562408582ee10dc22e96752916054cb2583e306ae0c8c0e78789016202143b888508117001402e407582b21bc2035c5590aaa402a026d039228216f489d404984ba027c67c8c4b178a24dc64440299d8221447e386390266180c305860d0be652bc32287710aa264340268575264a0124014850d02624d547128a99080e0cd4812880b1fdd01260248ca4809b02dc0658a990e660cd4230846d16322c44ab18b0915d61e4c27e8715009a2b6ca968a8f27660a344198831113a0f943b08e670a3a1702009c4e900d61794b1986ff0e12004c00f83bb0d6e59f42654013b1c2004cb1a86b7004e4d544ad406b8bca022cb19406596562bac15c8b188023130c00885750bde073c021405d956a017497b801b155a51e4559405da5ee006c55680570c922aca026c29500ca556a011c05d009a1e8437c86f30f4a10a470b80790046519c9a88b91199e01046c0405db24e51e467f8023809a008c3d2842900f2180ca0280750159013602680230f4a10a4a3c8e1706de528c3cb99271656644c56d8aeb0cea01ac02e8b1902864b1cc0f80011612169c3bb877b302a2b141eb9513021a50249938c2e80bb008c3d29479324e2bac035836f32260cdc2148adb0522528c59587a10de6385c1e08b090c76) (ReplayFast.packedGroup 5 0x72401d8c9b017900f601e800f001205ac0fa8033029e052cb58803b1936007c1af8255170e4d0c06092cb00564cb201ec0390012005c00d800f2d6201b40b5802d0066053c0e781c90076326c19180a5027900e600780092d6201b401b4033801e08fa017c011001e0024b7380f52b861e32004c0090053003c0054009802a007c007801b004e00a4033802b0f1a0f7c3c482872a26008c3cb80fd032e02340af864d0e4a00cc004988d0aea00bc2724033803e008c00d8027001e028420881190076348c5c28d75197a31d4148814c805f1c9401d87970b2200cc1a0990c8057007c0118027001e000c05040298052007c013800f0142008a014c01f004601040088045007a00ec00792af00a200e43cf803b001e0d0400f801b004e1e5c014802b00e6019c056802f0f120e2432685b30b62025c00c97bd054a53441038063062214cc0724045808a0042020c0410036009c00780492236002c16f4049803e008c31c8041003600ec013800f08c211cc236800b05be2e1465e91371c3644d438b82910716321c04c91f2808b007c3cb838b021a1e32020c03b001e0cdc0058b84807300ecbbd80ef2ea61c94a0f88c70f2201a401c403f801e009c3268022807b00ec6f940398076003c01c403b833a006a017c79701bd009e007800b005e003c65e800f004e348c02b823f000a105cc53810f19ea31d413a810702fe0d7cbff805910b6046431c888706ee28b496e8e89091a254c5c240399c12015201bc17102125c2c531402987061e32013c027001e1e5c0458029015608fa014c039004e00a404586470a1e003c3cb87a30de6648c01b94e32bda017470440378a1e004401c87a30de6648c0148647004e022cc608157006e00bc97b800f0f2e4d544df80a508aa0314a1e803d021a258c1cc40398052003c0088647004e022c042823e806f004401380290116191c0078797021e04bc1ad83d70b6e16d402f803700721e7ca89949902ca538c086861101a65024a1c80c7078e012c993403987ae0d6c3cb9511007e059c0de83c70e3e580411140378052009c0458797002204bc31585b507ae191c2878727085a57ac066803f017e036c0548038805f009c0458429015d00a601380230115009e1b7801f800a006e00780568027403c035900d0aba4a12008c6f1001f00540ba801b001e004430d801300a5006e002800f804600bc31c94af31820044009801b16562a3c5758b090ef6124c2d5801f016e0cdc0659355001e26fc01d95b715b60a445218199113e04742e0802b0be6524a00dc01b004e63040088013005201e45b18ca1198a027c71f86bf280a333a014c023295e))) (q (ReplayFast.packedGroup 4 0xc561402380062cba010c00318e5007e0018d88803b000c59b401b800632ea00cc00317dd005e00198988023000c599400f801e07440f980350029003e30180148013180425b9955039e17ba003cd910007000c01f801e8007007cc498029001e1bc4019802b0006003c0048007006607440e9802f00da009c0089441137e2c7ca35401180660024007800703a217ac2d8879701e207342f7955d0042000c0e996b10076326c053873f00320aa40ad4003803e00cc3cb8009000e0744078845506b650241eb952927b6000c3dc82e50bdd001e01985cd005e003c00496b10076326c036801f004e1e5c00380170f5a0044af880370036072cb629951129203f400c80770126397c0529231008e43d47f6907f01c636c405d401b801e0024b58806d0066001c008801f03ce298c073860902b1005e017800f00125ac401d8c9b002e4bdcc699746802f003c004806d003e005c073943d00e9005e00381e7000e004400f8023004e6544019800f001201b43cb802b0bd61e241658a230bde510401280930f3e068a003c0110072002400d800f2d6201b40b5802d039200ec64d8041000e117c17b40078082007c019803d001e0024b58803b19361e5c079801700da00bc0e7800708be007469140418072006c00780092d6201b40b5802d005e) (q (ReplayFast.packedGroup 3 0x343334011800e004400bc12d001b0054301800c8023001c33280330029002e0028011312e00a400a86032a25001e0058006800300749c88000800700540018007003a00e40144003a8ce114c00a845127221cec001801b002e007c00c8a4f0041008e00280008013180c0a881f3006600240ac4011b12e001a001c03b272201e4000c01100ae0074001803b0002008cc4b802480474bdc048947329962a64426802280771eb401cc603001e04b201bc0d729ad005e00b801a806b003c3d640338f1a04ec3c4402f83e602c2001c00315b100b60018cd08057000c696400d80060032014c0030135009e00193e8804b) (ReplayFast.packedGroup 2 0x2001c0018079000a003c00a80030046001c03c800503e600643308159280a13ac008802f039e002401a800b005a00ac0138012800b005c00340038032001c001800d0085000e9c88005006e00a400180312722001c01481c9005e005200cc0070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35497 : (runProg 6 (evenMask 217) (s35497,get4 s35497 0) p35497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h56 h64 h78 h79 h96 h106 h111 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have good : Claims4 f s35497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z6986,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4548 u62 62),(R Z7585 u111 111),(R u65 Z849 65)⟩,⟨Z1481,(R Z5326 u63 63),Z1481,Z1481⟩,⟨Z2273,Z6194,Z2273,Z2273⟩⟩,⟨⟨(R u1 Z186 1),Z3671,Z7110,(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),(R Z4754 u78 78),Z7757,(R u68 Z1012 68)⟩,⟨(R u65 Z1692 65),(R (R Z5507 u60 60) u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6534,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3841,Z7236,(R u1 Z401 1)⟩,⟨Z1151,(R (R (R Z4861 u48 48) u78 78) u106 106),Z1151,Z1151⟩,⟨(R u53 Z1888 53),(R (R Z5707 u62 62) u63 63),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),Z6758,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z605,(R Z4252 u63 63),Z7412,Z605⟩,⟨Z1313,(R (R Z5175 u48 48) u60 60),Z1313,Z1313⟩,⟨(R u56 Z2033 56),(R (R Z5836 u60 60) u63 63),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3013 57),Z6861,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7022,(R u65 Z28 65)⟩,⟨Z897,Z4597,Z7643,Z897⟩,⟨(R u32 Z1512 32),(R (R Z5379 u60 60) u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2316,Z6302,Z2316,Z2316⟩⟩,⟨⟨Z249,Z3713,Z7130,Z249⟩,⟨(R u117 Z1058 117),(R Z4778 u78 78),(R Z7824 u111 111),(R u117 Z1058 117)⟩,⟨Z1761,(R (R Z5550 u63 63) u106 106),Z1761,Z1761⟩,⟨Z2613,Z6622,Z2613,Z2613⟩⟩,⟨⟨Z450,(R Z4001 u78 78),Z7298,Z450⟩,⟨Z1175,(R (R (R Z4887 u48 48) u62 62) u78 78),Z1175,Z1175⟩,⟨Z1942,(R (R Z5736 u48 48) u62 62),Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z6782,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z657,Z4345,Z7437,Z657⟩,⟨Z1348,(R Z5219 u60 60),Z1348,Z1348⟩,⟨(R Z2080 u120 120),(R (R Z5867 u60 60) u63 63),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6892,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3569,Z7060,(R u4 (R u1 Z90 1) 4)⟩,⟨Z942,(R (R Z4669 u48 48) u63 63),(R Z7664 u111 111),Z942⟩,⟨Z1590,(R Z5424 u48 48),Z1590,Z1590⟩,⟨Z2366,Z6382,Z2366,Z2366⟩⟩,⟨⟨Z310,Z3754,(R Z7160 u111 111),Z310⟩,⟨Z1095,(R (R Z4810 u60 60) u78 78),Z1095,Z1095⟩,⟨Z1805,(R Z5574 u60 60),Z1805,Z1805⟩,⟨(R u56 Z2667 56),Z6713,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4038 u60 60) u78 78),Z7338,(R Z518 u15 15)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5066 u48 48),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1968,(R (R Z5768 u48 48) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2846 117),Z6809,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z675,(R Z4394 u48 48),Z7457,Z675⟩,⟨Z1381,Z5250,Z1381,Z1381⟩,⟨Z2157,Z6010,Z2157,Z2157⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,Z7080,(R u68 Z164 68)⟩,⟨(R u4 Z973 4),(R Z4704 u62 62),Z7691,(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5474 u48 48),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2493,Z6459,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z352 4),Z3803,Z7194,(R u4 Z352 4)⟩,⟨Z1120,(R Z4841 u78 78),Z1120,Z1120⟩,⟨(R u4 Z1837 4),(R (R Z5670 u62 62) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6734,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4166,Z7377,(R u4 Z561 4)⟩,⟨(R u121 Z1271 121),(R Z5113 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2001,(R (R Z5800 u48 48) u62 62),Z2001,Z2001⟩,⟨(R u57 Z2916 57),(R Z6836 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4490,Z7503,(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1441 u96 96),(R Z5284 u63 63),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2217,Z6124,Z2217,Z2217⟩,⟨Z3413,Z6953,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,Z6997,(R u1 Z15 1)⟩,⟨Z864,(R Z4557 u106 106),Z7599,Z864⟩,⟨Z1496,(R Z5339 u63 63),Z1496,Z1496⟩,⟨Z2278,(R Z6222 u111 111),Z2278,Z2278⟩⟩,⟨⟨(R u65 Z207 65),Z3677,Z7114,(R u65 Z207 65)⟩,⟨Z1018,(R Z4763 u78 78),(R Z7784 u111 111),Z1018⟩,⟨(R u65 Z1703 65),(R Z5529 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6550,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),Z3868,Z7253,(R u65 Z415 65)⟩,⟨Z1157,(R (R (R Z4867 u63 63) u78 78) u106 106),Z1157,Z1157⟩,⟨(R u117 Z1905 117),(R (R Z5715 u62 62) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z6767,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z620 u15 15),Z4281,Z7423,(R Z620 u15 15)⟩,⟨Z1325,(R Z5182 u63 63),Z1325,Z1325⟩,⟨(R u56 Z2042 56),(R (R Z5845 u48 48) u62 62),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6869,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z7031 u111 111),(R u65 Z32 65)⟩,⟨Z905,Z4629,Z7648,Z905⟩,⟨Z1533,(R Z5394 u60 60),Z1533,Z1533⟩,⟨Z2326,Z6314,Z2326,Z2326⟩⟩,⟨⟨Z257,Z3725,(R Z7134 u111 111),Z257⟩,⟨(R u117 Z1065 117),(R (R Z4783 u63 63) u78 78),(R Z7837 u111 111),(R u117 Z1065 117)⟩,⟨Z1765,(R Z5557 u62 62),Z1765,Z1765⟩,⟨Z2635,Z6646,Z2635,Z2635⟩⟩,⟨⟨Z461,(R (R Z4012 u78 78) u106 106),(R Z7304 u111 111),Z461⟩,⟨Z1179,(R (R Z4892 u62 62) u78 78),Z1179,Z1179⟩,⟨Z1948,(R Z5745 u62 62),Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z6787,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z661,(R Z4362 u62 62),(R Z7441 u111 111),Z661⟩,⟨Z1361,Z5224,Z1361,Z1361⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z6898 u111 111),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3575,(R Z7065 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,Z4673,Z7669,Z950⟩,⟨Z1594,(R Z5447 u48 48),Z1594,Z1594⟩,⟨Z2388,Z6406,Z2388,Z2388⟩⟩,⟨⟨Z323,Z3775,Z7173,Z323⟩,⟨Z1101,(R Z4815 u78 78),Z1101,Z1101⟩,⟨Z1815,(R Z5579 u62 62),Z1815,Z1815⟩,⟨(R u56 Z2679 56),Z6719,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4046 u63 63) u78 78),Z7343,(R u79 Z531 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5072 u63 63),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1973,(R (R (R Z5773 u48 48) u63 63) u106 106),Z1973,Z1973⟩,⟨(R u64 (R u56 Z2864 56) 64),Z6821,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4412 u60 60),Z7466,(R u79 Z732 79)⟩,⟨(R Z1392 u123 123),(R Z5257 u63 63),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨Z3359,Z6928,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3619,Z7087,(R u68 Z168 68)⟩,⟨(R u4 Z982 4),(R (R Z4721 u60 60) u62 62),Z7701,(R u4 Z982 4)⟩,⟨(R u32 Z1620 32),(R Z5485 u60 60),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2502 u111 111),Z6470,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u68 Z366 68),Z3809,(R Z7199 u111 111),(R u68 Z366 68)⟩,⟨Z1125,(R (R Z4847 u62 62) u78 78),Z1125,Z1125⟩,⟨(R u68 Z1853 68),(R Z5684 u60 60),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6739,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4181 u62 62),(R Z7385 u111 111),(R u68 Z574 68)⟩,⟨(R u121 Z1279 121),(R Z5131 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2009,(R Z5809 u62 62),Z2009,Z2009⟩,⟨(R u57 Z2928 57),Z6842,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z758,(R Z4506 u62 62),Z7520,Z758⟩,⟨(R Z1445 u96 96),(R Z5291 u63 63),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6133,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3422,Z6971,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7009,(R u65 Z20 65)⟩,⟨Z879,(R Z4570 u106 106),Z7634,Z879⟩,⟨Z1500,Z5364,Z1500,Z1500⟩,⟨(R Z2290 u106 106),Z6250,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u65 Z214 65),Z3686,Z7119,(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R Z4768 u78 78),Z7801,(R u53 Z1032 53)⟩,⟨Z1720,Z5537,Z1720,Z1720⟩,⟨Z2583,Z6570,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z424 65),(R Z3977 u78 78),Z7278,(R u65 Z424 65)⟩,⟨Z1162,(R (R Z4875 u63 63) u78 78),Z1162,Z1162⟩,⟨(R u117 Z1913 117),(R Z5723 u62 62),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z6773,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z639 79),(R Z4302 u60 60),Z7427,(R u79 Z639 79)⟩,⟨(R Z1336 u122 122),(R (R Z5191 u60 60) u63 63),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2060,(R (R (R Z5852 u48 48) u62 62) u63 63),Z2060,Z2060⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z6875 u111 111),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3538,Z7043,(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R Z4645 u63 63),Z7654,Z914⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5401 u48 48) u62 62),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2344 u111 111),Z6342,(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨Z277,Z3733,Z7141,Z277⟩,⟨Z1076,(R (R Z4796 u60 60) u78 78),Z1076,Z1076⟩,⟨Z1788,(R Z5563 u60 60),Z1788,Z1788⟩,⟨Z2649,(R Z6661 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4022 u48 48) u78 78),Z7322,(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1184 32),(R (R Z4897 u63 63) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1954,(R Z5755 u106 106),Z1954,Z1954⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6791,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z665,Z4373,Z7446,Z665⟩,⟨Z1368,(R Z5228 u48 48),Z1368,Z1368⟩,⟨(R u121 Z2123 121),Z5978,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3582,Z7071,(R u4 Z154 4)⟩,⟨Z958,(R Z4683 u60 60),Z7674,Z958⟩,⟨(R u79 Z1598 79),(R Z5457 u48 48),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2398 u78 78),Z6426,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u4 Z335 4),Z3783,Z7180,(R u4 Z335 4)⟩,⟨Z1107,(R (R Z4819 u48 48) u78 78),Z1107,Z1107⟩,⟨(R u4 Z1822 4),(R (R Z5586 u62 62) u63 63),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,Z6723,Z2706,Z2706⟩⟩,⟨⟨Z543,Z4124,Z7358,Z543⟩,⟨(R u57 Z1244 57),(R Z5095 u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1977,(R (R Z5781 u62 62) u106 106),Z1977,Z1977⟩,⟨(R u56 Z2871 56),(R Z6826 u111 111),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4418 u63 63),Z7475,(R u79 Z737 79)⟩,⟨(R u32 Z1399 32),(R Z5266 u62 62),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2194,Z6106,Z2194,Z2194⟩,⟨Z3376,Z6935,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3633,Z7095,(R u68 Z172 68)⟩,⟨(R u4 Z989 4),(R (R Z4726 u60 60) u63 63),(R Z7720 u111 111),(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5491 u48 48) u60 60),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R Z2506 u128 128),Z6478,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z3829,Z7227,(R u68 Z373 68)⟩,⟨Z1129,(R Z4851 u78 78),Z1129,Z1129⟩,⟨(R u68 Z1860 68),(R (R Z5690 u48 48) u60 60),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6744,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4188 u63 63),Z7399,(R u68 Z583 68)⟩,⟨Z1294,(R Z5145 u60 60),Z1294,Z1294⟩,⟨Z2022,(R (R Z5820 u48 48) u60 60),Z2022,Z2022⟩,⟨(R u121 Z2941 121),Z6846,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4512 u63 63),Z7570,(R u79 Z791 79)⟩,⟨Z1470,(R (R Z5297 u48 48) u63 63),Z1470,Z1470⟩,⟨(R (R Z2241 u111 111) u123 123),Z6146,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3428,Z6975,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z7013 u111 111),(R u65 Z24 65)⟩,⟨Z888,(R (R Z4585 u63 63) u106 106),Z7638,Z888⟩,⟨Z1505,(R Z5372 u63 63),Z1505,Z1505⟩,⟨(R Z2294 u106 106),(R Z6282 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨Z228,Z3696,Z7124,Z228⟩,⟨(R u53 Z1041 53),(R (R Z4774 u78 78) u106 106),(R Z7812 u111 111),(R u53 Z1041 53)⟩,⟨Z1736,(R (R Z5544 u48 48) u106 106),Z1736,Z1736⟩,⟨(R Z2608 u122 122),Z6602,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3988 u78 78),Z7294,(R u65 Z431 65)⟩,⟨Z1167,(R (R Z4882 u63 63) u78 78),Z1167,Z1167⟩,⟨Z1924,(R Z5730 u62 62),Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6777,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z653,(R Z4310 u63 63),(R Z7431 u111 111),Z653⟩,⟨(R Z1340 u122 122),(R Z5206 u62 62),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2071,(R (R Z5860 u60 60) u62 62),Z2071,Z2071⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6888,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,Z7056,(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,(R Z4652 u48 48),Z7658,Z922⟩,⟨(R u32 Z1554 32),(R Z5410 u62 62),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2348,Z6370,Z2348,Z2348⟩⟩,⟨⟨(R Z302 u15 15),Z3739,Z7148,(R Z302 u15 15)⟩,⟨Z1084,(R Z4801 u78 78),Z1084,Z1084⟩,⟨Z1797,(R (R Z5569 u48 48) u60 60),Z1797,Z1797⟩,⟨Z2662,(R Z6678 u111 111),Z2662,Z2662⟩⟩,⟨⟨Z493,(R Z4028 u78 78),Z7334,Z493⟩,⟨(R u56 Z1198 56),Z5059,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z1963,(R Z5763 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z6800,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z669,(R Z4384 u106 106),(R Z7450 u111 111),Z669⟩,⟨Z1373,(R Z5233 u62 62),Z1373,Z1373⟩,⟨(R Z2131 u106 106),Z5986,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3333,Z6917,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3593,Z7076,(R u68 Z160 68)⟩,⟨Z967,(R Z4690 u63 63),(R Z7682 u111 111),Z967⟩,⟨(R u32 Z1612 32),(R (R Z5466 u48 48) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R (R Z2424 u15 15) u48 48) u63 63),Z6453,(R (R (R Z2424 u15 15) u48 48) u63 63),(R (R (R Z2424 u15 15) u48 48) u63 63)⟩⟩,⟨⟨(R u4 Z345 4),Z3789,Z7189,(R u4 Z345 4)⟩,⟨Z1116,(R (R Z4824 u62 62) u78 78),Z1116,Z1116⟩,⟨(R u4 Z1831 4),(R Z5662 u63 63),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u120 120),Z6727,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4149 u106 106),Z7366,(R u4 Z554 4)⟩,⟨(R u57 Z1254 57),(R Z5108 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1986,(R Z5793 u60 60),Z1986,Z1986⟩,⟨(R u56 Z2878 56),Z6832,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u79 Z745 79),Z4477,Z7484,(R u79 Z745 79)⟩,⟨Z1429,(R (R Z5275 u62 62) u106 106),Z1429,Z1429⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3644,Z7101,(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),(R (R Z4732 u62 62) u63 63),Z7748,(R u68 Z1004 68)⟩,⟨Z1659,(R Z5498 u63 63),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6494,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z384,Z3835,Z7231,Z384⟩,⟨Z1137,(R (R Z4856 u60 60) u78 78),Z1137,Z1137⟩,⟨Z1871,(R Z5699 u60 60),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6752,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4245 u62 62),Z7405,(R u68 Z590 68)⟩,⟨Z1302,(R Z5164 u63 63),Z1302,Z1302⟩,⟨(R Z2027 u111 111),(R Z5827 u63 63),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6854,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z833,Z4529,Z7574,Z833⟩,⟨Z1474,(R (R Z5310 u60 60) u62 62),Z1474,Z1474⟩,⟨(R Z2264 u48 48),Z6164,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3446,(R Z6979 u111 111),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z6987,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4553 u106 106),Z7586,(R u65 Z851 65)⟩,⟨Z1485,(R Z5333 u48 48),Z1485,Z1485⟩,⟨Z2274,Z6198,Z2274,Z2274⟩⟩,⟨⟨(R u1 Z187 1),Z3672,Z7111,(R u1 Z187 1)⟩,⟨(R u68 Z1013 68),(R Z4757 u78 78),(R Z7763 u111 111),(R u68 Z1013 68)⟩,⟨(R u65 Z1694 65),(R (R Z5508 u62 62) u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6538,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3854,Z7238,(R u1 Z402 1)⟩,⟨Z1153,(R (R Z4863 u78 78) u106 106),Z1153,Z1153⟩,⟨(R u53 Z1891 53),(R Z5708 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z6759,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z609,Z4257,Z7413,Z609⟩,⟨Z1315,(R (R Z5176 u48 48) u62 62),Z1315,Z1315⟩,⟨Z2034,(R (R Z5837 u62 62) u63 63),Z2034,Z2034⟩,⟨(R u57 Z3014 57),Z6863,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7023,(R u65 Z29 65)⟩,⟨Z899,(R Z4613 u62 62),Z7644,Z899⟩,⟨(R u32 Z1514 32),(R (R Z5381 u63 63) u106 106),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2318,Z6304,Z2318,Z2318⟩⟩,⟨⟨Z250,Z3716,Z7131,Z250⟩,⟨(R u117 Z1059 117),(R Z4779 u78 78),(R Z7827 u111 111),(R u117 Z1059 117)⟩,⟨(R Z1762 u106 106),(R Z5552 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2622,Z6630,Z2622,Z2622⟩⟩,⟨⟨Z453,(R Z4004 u78 78),Z7301,Z453⟩,⟨Z1176,(R (R (R Z4888 u48 48) u63 63) u78 78),Z1176,Z1176⟩,⟨Z1945,(R (R Z5737 u48 48) u63 63),Z1945,Z1945⟩,⟨(R u117 Z2786 117),Z6783,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z658,Z4346,Z7438,Z658⟩,⟨Z1349,(R Z5220 u62 62),Z1349,Z1349⟩,⟨(R Z2081 u120 120),(R (R Z5868 u62 62) u63 63),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6893,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3570,Z7062,(R u4 (R u1 Z91 1) 4)⟩,⟨Z945,(R (R Z4670 u48 48) u63 63),Z7665,Z945⟩,⟨(R u79 Z1591 79),(R Z5428 u60 60),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2376,(R Z6390 u111 111),Z2376,Z2376⟩⟩,⟨⟨(R u79 Z315 79),Z3756,Z7161,(R u79 Z315 79)⟩,⟨Z1097,(R (R Z4811 u62 62) u78 78),Z1097,Z1097⟩,⟨Z1808,(R Z5575 u62 62),Z1808,Z1808⟩,⟨(R u56 Z2672 56),Z6714,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z523,(R (R Z4040 u60 60) u78 78),Z7339,Z523⟩,⟨(R Z1231 u120 120),Z5067,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1970,(R (R Z5769 u48 48) u106 106),Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z6818,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z676,(R Z4396 u48 48),Z7459,Z676⟩,⟨(R Z1389 u123 123),(R Z5251 u48 48),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2158,Z6022,Z2158,Z2158⟩,⟨Z3352,Z6924,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3614,Z7083,(R u68 Z165 68)⟩,⟨(R u4 Z976 4),(R Z4705 u63 63),Z7693,(R u4 Z976 4)⟩,⟨(R u32 Z1617 32),(R Z5479 u62 62),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2495,Z6462,Z2495,Z2495⟩⟩,⟨⟨(R u4 Z353 4),Z3805,Z7195,(R u4 Z353 4)⟩,⟨Z1122,(R (R Z4842 u48 48) u78 78),Z1122,Z1122⟩,⟨(R u4 Z1838 4),(R (R Z5671 u63 63) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z6736,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4169,(R Z7380 u111 111),(R u4 Z563 4)⟩,⟨(R u121 Z1274 121),(R Z5114 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2003,(R (R Z5801 u48 48) u63 63),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z6837,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4501 u60 60),Z7506,(R (R u79 Z755 79) u111 111)⟩,⟨(R Z1442 u96 96),(R Z5285 u48 48),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨Z3415,Z6959,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,Z7002,(R u1 Z16 1)⟩,⟨Z873,(R (R Z4564 u48 48) u106 106),Z7619,Z873⟩,⟨Z1497,(R Z5353 u106 106),Z1497,Z1497⟩,⟨Z2285,Z6226,Z2285,Z2285⟩⟩,⟨⟨(R u65 Z208 65),Z3679,(R Z7115 u111 111),(R u65 Z208 65)⟩,⟨Z1023,(R (R Z4765 u60 60) u78 78),Z7797,Z1023⟩,⟨Z1706,(R Z5530 u62 62),Z1706,Z1706⟩,⟨Z2580,Z6554,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z418 65),Z3875,Z7259,(R u65 Z418 65)⟩,⟨Z1158,(R (R Z4869 u48 48) u78 78),Z1158,Z1158⟩,⟨(R u117 Z1907 117),(R (R Z5716 u63 63) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z6768,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4286 u48 48),Z7424,(R Z621 u15 15)⟩,⟨Z1326,(R Z5184 u60 60),Z1326,Z1326⟩,⟨(R u56 Z2046 56),(R (R Z5846 u48 48) u63 63),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6870,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3533,Z7038,(R u65 Z33 65)⟩,⟨Z908,(R Z4637 u60 60),(R Z7649 u111 111),Z908⟩,⟨Z1535,(R Z5396 u63 63),Z1535,Z1535⟩,⟨Z2328,Z6318,Z2328,Z2328⟩⟩,⟨⟨Z264,Z3726,Z7135,Z264⟩,⟨(R u117 Z1067 117),(R Z4785 u78 78),Z7838,(R u117 Z1067 117)⟩,⟨Z1776,(R Z5558 u63 63),Z1776,Z1776⟩,⟨Z2639,Z6654,Z2639,Z2639⟩⟩,⟨⟨Z462,(R Z4016 u78 78),Z7305,Z462⟩,⟨Z1180,(R (R Z4893 u63 63) u78 78),Z1180,Z1180⟩,⟨Z1949,(R (R Z5751 u60 60) u63 63),Z1949,Z1949⟩,⟨(R Z2805 u120 120),Z6788,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z662,(R Z4364 u62 62),Z7442,Z662⟩,⟨Z1363,(R Z5225 u106 106),Z1363,Z1363⟩,⟨(R u57 Z2089 57),Z5966,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6902,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3577,Z7066,(R u68 (R u65 Z117 65) 68)⟩,⟨Z952,Z4674,(R Z7670 u111 111),Z952⟩,⟨(R u79 Z1595 79),(R Z5451 u60 60),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2395 u106 106),Z6410,(R Z2395 u106 106),(R Z2395 u106 106)⟩⟩,⟨⟨(R u79 Z327 79),Z3778,Z7174,(R u79 Z327 79)⟩,⟨Z1102,(R (R Z4816 u78 78) u106 106),Z1102,Z1102⟩,⟨Z1816,(R Z5580 u63 63),Z1816,Z1816⟩,⟨Z2694,Z6720,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4047 u63 63) u78 78),Z7348,(R u79 Z532 79)⟩,⟨Z1235,Z5074,Z1235,Z1235⟩,⟨Z1974,(R (R Z5776 u60 60) u106 106),Z1974,Z1974⟩,⟨(R u56 Z2865 56),Z6822,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4413 u62 62),Z7468,(R u79 Z733 79)⟩,⟨(R Z1393 u123 123),(R Z5261 u48 48),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2162,(R Z6090 u111 111),Z2162,Z2162⟩,⟨Z3372,(R Z6929 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3620,Z7088,(R u68 Z169 68)⟩,⟨(R u4 Z984 4),(R (R Z4722 u60 60) u62 62),Z7706,(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5486 u62 62),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6471,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z3823,Z7200,(R u68 Z367 68)⟩,⟨Z1126,(R (R Z4848 u63 63) u78 78),Z1126,Z1126⟩,⟨(R u68 Z1854 68),(R Z5685 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6740,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4182 u62 62),Z7386,(R u68 Z577 68)⟩,⟨(R u121 Z1280 121),Z5133,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2010,(R (R Z5815 u60 60) u63 63),Z2010,Z2010⟩,⟨(R u57 Z2929 57),Z6843,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4509 u63 63),Z7522,(R u32 Z770 32)⟩,⟨(R Z1446 u96 96),(R Z5293 u48 48),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6134,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3424,Z6972,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7010,(R u65 Z21 65)⟩,⟨Z882,(R (R Z4577 u60 60) u106 106),Z7635,Z882⟩,⟨(R u32 Z1501 32),(R Z5366 u48 48),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2291 u106 106),Z6254,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨(R u65 Z218 65),Z3689,Z7121,(R u65 Z218 65)⟩,⟨(R u53 Z1033 53),(R Z4770 u78 78),Z7804,(R u53 Z1033 53)⟩,⟨Z1729,(R Z5539 u60 60),Z1729,Z1729⟩,⟨Z2585,Z6585,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z427 65),(R Z3980 u78 78),Z7279,(R u65 Z427 65)⟩,⟨Z1163,(R (R Z4876 u48 48) u78 78),Z1163,Z1163⟩,⟨(R u117 Z1914 117),(R Z5724 u63 63),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6774,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4305 u62 62),Z7428,(R u79 Z640 79)⟩,⟨(R Z1337 u122 122),(R (R Z5192 u62 62) u63 63),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2061,(R Z5854 u60 60),Z2061,Z2061⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6878 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3539,Z7048,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,(R Z4646 u63 63),Z7655,Z915⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5402 u48 48) u63 63),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2345 u111 111),Z6354,(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3735,(R Z7142 u111 111),(R Z279 u78 78)⟩,⟨Z1079,(R (R Z4797 u62 62) u78 78),Z1079,Z1079⟩,⟨Z1789,(R Z5564 u62 62),Z1789,Z1789⟩,⟨Z2658,(R Z6662 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4024 u48 48) u78 78),Z7323,(R Z490 u106 106)⟩,⟨(R u56 Z1186 56),(R (R (R Z4901 u60 60) u62 62) u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1955,(R (R Z5758 u60 60) u106 106),Z1955,Z1955⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6794,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z666,Z4376,Z7447,Z666⟩,⟨Z1369,Z5229,Z1369,Z1369⟩,⟨(R u121 Z2125 121),Z5981,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z6910,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3585,Z7072,(R u4 Z156 4)⟩,⟨Z961,(R Z4685 u62 62),(R Z7675 u111 111),Z961⟩,⟨(R u79 Z1599 79),(R Z5461 u60 60),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6442,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R u4 Z339 4),Z3784,Z7182,(R u4 Z339 4)⟩,⟨Z1110,(R Z4820 u78 78),Z1110,Z1110⟩,⟨(R u4 Z1825 4),Z5654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2707,Z6724,Z2707,Z2707⟩⟩,⟨⟨Z546,Z4125,(R Z7359 u111 111),Z546⟩,⟨(R u57 Z1248 57),Z5096,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1981,(R (R Z5782 u63 63) u106 106),Z1981,Z1981⟩,⟨(R u64 (R u56 Z2873 56) 64),Z6827,(R u64 (R u56 Z2873 56) 64),(R u64 (R u56 Z2873 56) 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4420 u63 63),(R Z7476 u111 111),(R u79 Z739 79)⟩,⟨(R u32 Z1400 32),(R Z5267 u63 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2195,Z6109,Z2195,Z2195⟩,⟨Z3380,Z6936,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3635,Z7096,(R u68 Z173 68)⟩,⟨(R u4 Z990 4),(R (R Z4729 u62 62) u63 63),Z7733,(R u4 Z990 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5492 u48 48) u62 62),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2507,Z6480,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z377 68),Z3830,Z7228,(R u68 Z377 68)⟩,⟨Z1132,(R (R Z4852 u48 48) u78 78),Z1132,Z1132⟩,⟨(R u68 Z1862 68),(R (R Z5691 u48 48) u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R Z6745 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4226 u48 48),Z7400,(R u68 Z586 68)⟩,⟨Z1296,(R Z5147 u63 63),Z1296,Z1296⟩,⟨(R Z2024 u111 111),(R (R Z5821 u48 48) u62 62),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2942 121),Z6850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4513 u106 106),Z7571,(R u79 Z793 79)⟩,⟨Z1471,(R Z5301 u62 62),Z1471,Z1471⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨Z3430,Z6976,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7017,(R u65 Z25 65)⟩,⟨Z890,(R (R Z4586 u63 63) u106 106),Z7639,Z890⟩,⟨Z1506,(R Z5373 u106 106),Z1506,Z1506⟩,⟨Z2295,Z6286,Z2295,Z2295⟩⟩,⟨⟨Z242,Z3707,(R Z7125 u111 111),Z242⟩,⟨(R u53 Z1043 53),(R Z4775 u78 78),Z7818,(R u53 Z1043 53)⟩,⟨Z1744,(R Z5546 u106 106),Z1744,Z1744⟩,⟨Z2609,Z6606,Z2609,Z2609⟩⟩,⟨⟨Z436,(R Z3992 u78 78),Z7295,Z436⟩,⟨Z1172,(R (R Z4883 u48 48) u78 78),Z1172,Z1172⟩,⟨Z1935,(R Z5731 u63 63),Z1935,Z1935⟩,⟨(R u53 Z2760 53),Z6779,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z654,(R Z4312 u63 63),Z7432,Z654⟩,⟨Z1341,(R Z5207 u63 63),Z1341,Z1341⟩,⟨(R Z2077 u120 120),(R (R Z5861 u60 60) u63 63),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6889,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3564,Z7057,(R u68 (R u65 Z64 65) 68)⟩,⟨Z926,(R Z4653 u48 48),Z7660,Z926⟩,⟨(R u32 Z1555 32),(R Z5411 u63 63),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2353,Z6374,Z2353,Z2353⟩⟩,⟨⟨(R Z303 u15 15),Z3741,Z7150,(R Z303 u15 15)⟩,⟨Z1088,(R Z4802 u78 78),Z1088,Z1088⟩,⟨Z1799,(R (R Z5570 u48 48) u62 62),Z1799,Z1799⟩,⟨(R Z2663 u123 123),Z6682,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4029 u78 78),Z7335,(R Z514 u15 15)⟩,⟨Z1209,Z5061,Z1209,Z1209⟩,⟨Z1964,(R (R Z5765 u60 60) u106 106),Z1964,Z1964⟩,⟨(R u117 Z2843 117),Z6806,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z670,Z4388,Z7451,Z670⟩,⟨Z1375,(R Z5234 u63 63),Z1375,Z1375⟩,⟨Z2145,Z5990,Z2145,Z2145⟩,⟨Z3337,Z6919,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3594,Z7077,(R u68 Z161 68)⟩,⟨Z968,(R Z4692 u63 63),Z7683,Z968⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5470 u60 60) u106 106),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),Z6454,(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩⟩,⟨⟨(R u4 Z346 4),Z3791,Z7190,(R u4 Z346 4)⟩,⟨Z1117,(R (R Z4825 u63 63) u78 78),Z1117,Z1117⟩,⟨(R u4 Z1833 4),(R Z5663 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R Z6728 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z555 4),Z4157,Z7370,(R u4 Z555 4)⟩,⟨(R u121 Z1265 121),Z5109,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1992,(R Z5794 u62 62),Z1992,Z1992⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6833,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4481,(R Z7486 u111 111),(R u79 Z748 79)⟩,⟨Z1430,(R (R Z5276 u63 63) u106 106),Z1430,Z1430⟩,⟨Z2207,Z6121,Z2207,Z2207⟩,⟨Z3386,(R Z6943 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3645,Z7107,(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),(R Z4751 u78 78),Z7750,(R u68 Z1006 68)⟩,⟨(R u1 Z1663 1),(R Z5501 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6498,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,Z7232,(R u1 Z389 1)⟩,⟨Z1141,(R (R Z4857 u62 62) u78 78),Z1141,Z1141⟩,⟨(R u53 Z1874 53),(R Z5700 u62 62),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6754,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4246 u62 62),(R Z7408 u111 111),(R u68 Z592 68)⟩,⟨Z1305,(R Z5169 u60 60),Z1305,Z1305⟩,⟨(R Z2028 u111 111),(R Z5829 u60 60),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2954 57),Z6857,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4530,Z7576,(R u65 Z840 65)⟩,⟨Z1475,(R (R Z5311 u60 60) u63 63),Z1475,Z1475⟩,⟨(R (R Z2265 u48 48) u60 60),Z6186,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3451,Z6980,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R Z6989 u111 111),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4554 u106 106),Z7591,(R u65 Z854 65)⟩,⟨Z1487,(R Z5337 u60 60),Z1487,Z1487⟩,⟨Z2275,Z6202,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z202 65),Z3674,Z7112,(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R Z4759 u78 78),Z7776,(R u68 Z1015 68)⟩,⟨(R u65 Z1698 65),(R Z5525 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6542,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z404 1),Z3861,Z7242,(R u1 Z404 1)⟩,⟨Z1154,(R (R (R Z4865 u60 60) u78 78) u106 106),Z1154,Z1154⟩,⟨(R u117 Z1900 117),(R (R Z5710 u48 48) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z6762,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z618,Z4265,Z7416,Z618⟩,⟨Z1316,(R (R Z5177 u48 48) u63 63),Z1316,Z1316⟩,⟨(R u56 Z2036 56),(R (R Z5842 u48 48) u63 63),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3015 57),Z6864,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z7025,(R u65 Z30 65)⟩,⟨Z901,(R Z4616 u62 62),Z7645,Z901⟩,⟨Z1517,(R Z5387 u60 60),Z1517,Z1517⟩,⟨Z2320,Z6306,Z2320,Z2320⟩⟩,⟨⟨Z251,Z3719,Z7132,Z251⟩,⟨(R u117 Z1062 117),(R (R Z4781 u60 60) u78 78),Z7833,(R u117 Z1062 117)⟩,⟨(R Z1763 u106 106),Z5554,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,Z6634,Z2623,Z2623⟩⟩,⟨⟨Z456,(R Z4008 u78 78),Z7302,Z456⟩,⟨Z1177,(R Z4889 u78 78),Z1177,Z1177⟩,⟨Z1946,(R Z5742 u63 63),Z1946,Z1946⟩,⟨(R u117 Z2787 117),Z6784,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z659,(R Z4358 u60 60),Z7439,Z659⟩,⟨Z1358,(R Z5221 u63 63),Z1358,Z1358⟩,⟨(R Z2082 u120 120),(R (R (R Z5872 u60 60) u62 62) u63 63),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3207 u122 122) u128 128),Z6895,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3572,Z7063,(R u4 (R u1 Z92 1) 4)⟩,⟨Z947,(R (R Z4671 u48 48) u63 63),Z7667,Z947⟩,⟨Z1592,(R Z5429 u62 62),Z1592,Z1592⟩,⟨Z2377,Z6394,Z2377,Z2377⟩⟩,⟨⟨(R u79 Z316 79),Z3757,(R Z7167 u111 111),(R u79 Z316 79)⟩,⟨Z1098,(R (R Z4812 u63 63) u78 78),Z1098,Z1098⟩,⟨Z1813,(R Z5576 u63 63),Z1813,Z1813⟩,⟨(R u56 Z2673 56),Z6716,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4042 u62 62) u78 78),(R Z7340 u111 111),(R u79 Z525 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5070 u60 60),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1971,(R (R (R Z5771 u48 48) u60 60) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2848 117),Z6819,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z677,Z4400,Z7461,Z677⟩,⟨(R Z1390 u123 123),(R Z5255 u60 60),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2159,Z6058,Z2159,Z2159⟩,⟨Z3353,Z6925,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3615,Z7084,(R u68 Z166 68)⟩,⟨(R u4 Z978 4),(R Z4706 u63 63),Z7695,(R u4 Z978 4)⟩,⟨(R u32 Z1618 32),(R Z5480 u63 63),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2498,Z6466,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z361 68),Z3806,Z7196,(R u68 Z361 68)⟩,⟨Z1123,(R Z4844 u78 78),Z1123,Z1123⟩,⟨(R u68 Z1848 68),(R Z5677 u60 60),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6737,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4177 u60 60),Z7383,(R u4 Z564 4)⟩,⟨(R u121 Z1276 121),Z5127,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2004,(R Z5804 u60 60),Z2004,Z2004⟩,⟨(R u57 Z2918 57),Z6839,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4502 u60 60),Z7508,(R (R u79 Z756 79) u111 111)⟩,⟨(R Z1443 u96 96),(R Z5289 u60 60),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2224,Z6129,Z2224,Z2224⟩,⟨Z3417,Z6960,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3477,Z7003,(R u1 Z17 1)⟩,⟨Z875,(R Z4565 u106 106),(R Z7630 u111 111),Z875⟩,⟨Z1498,(R Z5356 u48 48),Z1498,Z1498⟩,⟨Z2287,Z6234,Z2287,Z2287⟩⟩,⟨⟨(R u65 Z212 65),Z3683,Z7116,(R u65 Z212 65)⟩,⟨(R u53 Z1027 53),(R (R Z4766 u62 62) u78 78),Z7799,(R u53 Z1027 53)⟩,⟨Z1712,(R Z5531 u63 63),Z1712,Z1712⟩,⟨Z2581,Z6556,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3881,Z7266,(R u65 Z421 65)⟩,⟨Z1160,(R (R Z4873 u60 60) u78 78),Z1160,Z1160⟩,⟨(R u117 Z1909 117),(R Z5718 u48 48),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),Z6769,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4289,Z7425,(R u79 Z637 79)⟩,⟨Z1328,(R Z5185 u62 62),Z1328,Z1328⟩,⟨(R Z2052 u48 48),(R (R (R Z5850 u48 48) u60 60) u62 62),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z6871 u111 111),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,Z7041,(R u65 Z34 65)⟩,⟨Z911,(R Z4638 u60 60),Z7650,Z911⟩,⟨Z1544,(R Z5398 u48 48),Z1544,Z1544⟩,⟨Z2330,Z6326,Z2330,Z2330⟩⟩,⟨⟨(R Z275 u78 78),Z3729,Z7138,(R Z275 u78 78)⟩,⟨(R u117 Z1069 117),(R Z4787 u78 78),(R Z7840 u111 111),(R u117 Z1069 117)⟩,⟨Z1782,(R Z5559 u48 48),Z1782,Z1782⟩,⟨Z2645,Z6658,Z2645,Z2645⟩⟩,⟨⟨Z464,(R Z4017 u78 78),Z7308,Z464⟩,⟨Z1181,(R (R Z4895 u60 60) u78 78),Z1181,Z1181⟩,⟨Z1950,(R (R Z5752 u62 62) u63 63),Z1950,Z1950⟩,⟨Z2806,Z6789,Z2806,Z2806⟩⟩,⟨⟨Z663,(R Z4366 u63 63),Z7444,Z663⟩,⟨Z1364,Z5226,Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z6905,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3579,Z7068,(R u68 (R u65 Z118 65) 68)⟩,⟨Z954,(R Z4681 u60 60),Z7671,Z954⟩,⟨(R u79 Z1596 79),(R Z5452 u62 62),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6414,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨Z330,Z3780,Z7176,Z330⟩,⟨Z1104,(R Z4817 u78 78),Z1104,Z1104⟩,⟨Z1817,(R (R Z5584 u60 60) u62 62),Z1817,Z1817⟩,⟨Z2700,Z6721,Z2700,Z2700⟩⟩,⟨⟨Z535,(R (R Z4048 u63 63) u78 78),Z7349,Z535⟩,⟨(R u57 Z1239 57),Z5076,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1975,(R (R Z5778 u63 63) u106 106),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2867 56) 64),Z6823,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4414 u62 62),(R Z7471 u111 111),(R u79 Z734 79)⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨Z3373,Z6932,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3621,Z7089,(R u68 Z170 68)⟩,⟨(R u4 Z986 4),(R (R Z4724 u60 60) u62 62),Z7712,(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5487 u63 63),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6474,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z3826,Z7203,(R u68 Z371 68)⟩,⟨Z1127,(R (R Z4849 u78 78) u106 106),Z1127,Z1127⟩,⟨(R u68 Z1857 68),(R Z5686 u63 63),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2734 53),Z6742,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4185 u63 63),(R Z7392 u111 111),(R u68 Z580 68)⟩,⟨Z1282,(R Z5137 u63 63),Z1282,Z1282⟩,⟨Z2013,(R (R Z5816 u62 62) u63 63),Z2013,Z2013⟩,⟨(R u121 Z2939 121),Z6844,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4510 u63 63),Z7567,(R u32 Z772 32)⟩,⟨Z1447,(R (R Z5295 u48 48) u60 60),Z1447,Z1447⟩,⟨(R Z2239 u123 123),Z6138,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3425,Z6973,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z7011,(R u65 Z22 65)⟩,⟨Z885,(R (R Z4578 u60 60) u106 106),Z7636,Z885⟩,⟨(R u32 Z1502 32),Z5367,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2292 u106 106),Z6258,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3690,Z7122,(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),(R Z4772 u78 78),(R Z7805 u111 111),(R u53 Z1038 53)⟩,⟨Z1734,(R Z5540 u62 62),Z1734,Z1734⟩,⟨Z2602,(R Z6590 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z428 65),(R Z3985 u78 78),Z7281,(R u65 Z428 65)⟩,⟨Z1164,(R (R Z4880 u60 60) u78 78),Z1164,Z1164⟩,⟨(R u117 Z1917 117),(R Z5725 u48 48),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6775,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4306 u62 62),Z7429,(R u79 Z641 79)⟩,⟨(R Z1338 u122 122),Z5194,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2065,(R Z5855 u62 62),Z2065,Z2065⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6879,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3540,Z7051,(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,(R Z4648 u63 63),Z7656,Z916⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5405 u60 60),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2346,Z6358,Z2346,Z2346⟩⟩,⟨⟨(R Z280 u78 78),Z3737,Z7143,(R Z280 u78 78)⟩,⟨Z1081,(R (R Z4798 u63 63) u78 78),Z1081,Z1081⟩,⟨Z1790,(R Z5565 u63 63),Z1790,Z1790⟩,⟨(R Z2660 u123 123),(R Z6663 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4025 u78 78),Z7332,(R (R Z491 u78 78) u106 106)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z4902 u60 60) u63 63) u78 78),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1959,(R (R Z5760 u63 63) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z6795,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z667,Z4380,Z7448,Z667⟩,⟨Z1370,Z5230,Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6911,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3589,Z7073,(R u4 Z157 4)⟩,⟨Z964,(R Z4686 u62 62),Z7676,Z964⟩,⟨(R Z1601 u96 96),(R Z5462 u62 62),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6449,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u4 Z340 4),Z3786,Z7186,(R u4 Z340 4)⟩,⟨Z1113,(R Z4821 u78 78),Z1113,Z1113⟩,⟨(R u4 Z1827 4),(R Z5656 u48 48),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u120 120),Z6725,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4133,Z7360,(R u4 Z548 4)⟩,⟨(R u57 Z1251 57),(R Z5099 u60 60),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1982,(R (R (R Z5787 u60 60) u63 63) u106 106),Z1982,Z1982⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6829,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4473 u106 106),Z7477,(R u79 Z742 79)⟩,⟨(R Z1418 u60 60),(R Z5269 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3641,Z7097,(R u68 Z174 68)⟩,⟨(R u68 Z999 68),(R (R Z4730 u62 62) u63 63),Z7735,(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5493 u48 48) u63 63),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6486,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3831,Z7229,(R u68 Z378 68)⟩,⟨Z1134,(R Z4853 u78 78),Z1134,Z1134⟩,⟨(R u68 Z1863 68),(R (R Z5692 u48 48) u63 63),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6746,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4230,Z7401,(R u68 Z587 68)⟩,⟨Z1299,(R (R Z5150 u48 48) u106 106),Z1299,Z1299⟩,⟨(R Z2025 u111 111),(R (R Z5822 u48 48) u63 63),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2943 121),Z6851,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4514 u106 106),Z7572,(R (R Z810 u78 78) u96 96)⟩,⟨Z1472,(R Z5302 u63 63),Z1472,Z1472⟩,⟨Z2244,(R Z6158 u111 111),Z2244,Z2244⟩,⟨Z3441,Z6977,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7018,(R u65 Z26 65)⟩,⟨Z892,(R (R Z4588 u63 63) u106 106),(R Z7640 u111 111),Z892⟩,⟨Z1508,(R (R Z5375 u48 48) u106 106),Z1508,Z1508⟩,⟨Z2299,Z6294,Z2299,Z2299⟩⟩,⟨⟨Z244,Z3710,Z7128,Z244⟩,⟨(R u117 Z1053 117),(R Z4776 u78 78),Z7819,(R u117 Z1053 117)⟩,⟨Z1750,(R (R Z5548 u60 60) u106 106),Z1750,Z1750⟩,⟨(R Z2610 u122 122),Z6610,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z440,(R Z3993 u78 78),Z7296,Z440⟩,⟨Z1173,(R (R Z4884 u48 48) u78 78),Z1173,Z1173⟩,⟨Z1937,(R Z5733 u48 48),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6780,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z655,Z4337,Z7434,Z655⟩,⟨Z1343,Z5208,Z1343,Z1343⟩,⟨Z2078,(R (R Z5862 u62 62) u63 63),Z2078,Z2078⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6890,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3566,Z7058,(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R Z4654 u48 48),Z7661,Z935⟩,⟨(R u32 Z1558 32),(R (R Z5416 u60 60) u63 63),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2355,Z6376,Z2355,Z2355⟩⟩,⟨⟨Z304,Z3750,(R Z7155 u111 111),Z304⟩,⟨Z1090,(R (R Z4803 u78 78) u106 106),Z1090,Z1090⟩,⟨Z1802,(R (R Z5571 u48 48) u63 63),Z1802,Z1802⟩,⟨(R Z2665 u123 123),Z6694,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4032 u78 78),Z7336,(R Z515 u15 15)⟩,⟨Z1211,Z5062,Z1211,Z1211⟩,⟨Z1965,(R (R Z5766 u62 62) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2844 117),Z6807,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z671,Z4389,Z7454,Z671⟩,⟨Z1378,(R Z5248 u106 106),Z1378,Z1378⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3595,Z7078,(R u68 Z162 68)⟩,⟨Z969,(R Z4701 u62 62),(R Z7685 u111 111),Z969⟩,⟨(R u32 Z1614 32),(R (R Z5471 u62 62) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z6457,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩⟩,⟨⟨(R u4 Z347 4),Z3792,Z7191,(R u4 Z347 4)⟩,⟨Z1118,(R (R Z4839 u78 78) u106 106),Z1118,Z1118⟩,⟨(R u4 Z1834 4),(R (R Z5665 u48 48) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2717 u120 120),Z6732,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4162 u48 48),(R Z7374 u111 111),(R u4 Z557 4)⟩,⟨(R u121 Z1268 121),Z5110,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1995,(R Z5795 u63 63),Z1995,Z1995⟩,⟨(R u56 Z2882 56),Z6834,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4486 u48 48),Z7501,(R u79 Z752 79)⟩,⟨Z1435,(R Z5278 u48 48),Z1435,Z1435⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨Z3390,Z6944,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3647,Z7108,(R u1 Z181 1)⟩,⟨(R u68 Z1008 68),(R Z4752 u78 78),Z7755,(R u68 Z1008 68)⟩,⟨Z1680,(R Z5502 u63 63),Z1680,Z1680⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3839,Z7234,(R u1 Z392 1)⟩,⟨Z1146,(R (R Z4858 u63 63) u78 78),Z1146,Z1146⟩,⟨(R u53 Z1879 53),(R Z5701 u63 63),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6756,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z595,(R Z4248 u62 62),Z7409,Z595⟩,⟨Z1310,(R Z5171 u63 63),Z1310,Z1310⟩,⟨(R Z2029 u111 111),(R Z5830 u62 62),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2955 57),Z6859,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4545 u62 62),Z7578,(R u65 Z843 65)⟩,⟨Z1476,(R (R Z5312 u62 62) u63 63),Z1476,Z1476⟩,⟨(R (R Z2267 u48 48) u60 60),Z6187,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3454,Z6982,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3471,Z6995,(R u1 Z14 1)⟩,⟨Z859,(R Z4555 u106 106),Z7593,Z859⟩,⟨Z1495,(R Z5338 u62 62),Z1495,Z1495⟩,⟨Z2276,Z6206,Z2276,Z2276⟩⟩,⟨⟨(R u65 Z206 65),Z3675,Z7113,(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R Z4762 u78 78),(R Z7779 u111 111),(R u68 Z1016 68)⟩,⟨(R u65 Z1700 65),Z5527,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,Z6546,Z2573,Z2573⟩⟩,⟨⟨Z410,Z3866,Z7251,Z410⟩,⟨Z1155,(R (R (R Z4866 u62 62) u78 78) u106 106),Z1155,Z1155⟩,⟨(R u117 Z1903 117),(R Z5711 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6764,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z619,(R Z4273 u106 106),Z7417,Z619⟩,⟨Z1319,Z5178,Z1319,Z1319⟩,⟨(R u56 Z2040 56),(R (R Z5844 u48 48) u60 60),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3098,(R Z6866 u111 111),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R Z7028 u111 111),(R u65 Z31 65)⟩,⟨Z903,Z4625,Z7646,Z903⟩,⟨Z1531,(R Z5389 u63 63),Z1531,Z1531⟩,⟨Z2321,Z6310,Z2321,Z2321⟩⟩,⟨⟨Z254,Z3721,Z7133,Z254⟩,⟨(R u117 Z1064 117),(R (R Z4782 u62 62) u78 78),(R Z7834 u111 111),(R u117 Z1064 117)⟩,⟨(R Z1764 u106 106),(R Z5556 u60 60),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,(R Z6642 u111 111),Z2634,Z2634⟩⟩,⟨⟨Z459,(R (R Z4009 u78 78) u106 106),Z7303,Z459⟩,⟨Z1178,(R (R Z4891 u60 60) u78 78),Z1178,Z1178⟩,⟨Z1947,(R Z5744 u60 60),Z1947,Z1947⟩,⟨(R u117 Z2788 117),Z6785,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z660,(R Z4361 u62 62),Z7440,Z660⟩,⟨Z1359,Z5223,Z1359,Z1359⟩,⟨Z2083,Z5957,Z2083,Z2083⟩,⟨(R Z3208 u128 128),Z6897,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3574,Z7064,(R u68 (R u65 Z115 65) 68)⟩,⟨Z948,(R (R Z4672 u48 48) u63 63),Z7668,Z948⟩,⟨(R u79 Z1593 79),(R Z5430 u63 63),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2382,Z6402,Z2382,Z2382⟩⟩,⟨⟨(R u79 Z322 79),Z3763,Z7168,(R u79 Z322 79)⟩,⟨Z1100,(R Z4814 u78 78),Z1100,Z1100⟩,⟨Z1814,(R Z5578 u60 60),Z1814,Z1814⟩,⟨(R u56 Z2678 56),Z6718,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4044 u62 62) u78 78),Z7341,(R u79 Z526 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5071 u62 62),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1972,(R (R (R Z5772 u48 48) u62 62) u106 106),Z1972,Z1972⟩,⟨(R Z2857 u120 120),Z6820,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z678,(R Z4409 u60 60),Z7462,Z678⟩,⟨(R Z1391 u123 123),(R Z5256 u62 62),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2160,Z6074,Z2160,Z2160⟩,⟨Z3355,Z6926,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3616,Z7085,(R u68 Z167 68)⟩,⟨(R u4 Z980 4),(R Z4708 u63 63),Z7699,(R u4 Z980 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5481 u48 48),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6469,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3808,Z7197,(R u68 Z365 68)⟩,⟨Z1124,(R (R Z4846 u60 60) u78 78),Z1124,Z1124⟩,⟨(R u68 Z1851 68),(R Z5679 u63 63),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6738,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4178 u60 60),Z7384,(R u4 Z566 4)⟩,⟨(R u121 Z1277 121),Z5129,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2007,(R Z5806 u63 63),Z2007,Z2007⟩,⟨(R u57 Z2927 57),Z6840,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4505 u62 62),Z7510,(R (R u79 Z757 79) u111 111)⟩,⟨Z1444,(R Z5290 u62 62),Z1444,Z1444⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨Z3418,Z6964,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3481,(R Z7006 u111 111),(R u1 Z18 1)⟩,⟨Z877,(R Z4569 u106 106),Z7633,Z877⟩,⟨Z1499,(R Z5362 u63 63),Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z6242,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u65 Z213 65),Z3684,Z7118,(R u65 Z213 65)⟩,⟨(R u53 Z1030 53),(R (R Z4767 u63 63) u78 78),(R Z7800 u111 111),(R u53 Z1030 53)⟩,⟨Z1717,(R Z5535 u48 48),Z1717,Z1717⟩,⟨Z2582,Z6562,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),(R Z3966 u62 62),Z7268,(R u65 Z422 65)⟩,⟨Z1161,(R (R Z4874 u62 62) u78 78),Z1161,Z1161⟩,⟨(R u117 Z1911 117),Z5719,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2752 117),Z6770,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z638 79),Z4293,Z7426,(R u79 Z638 79)⟩,⟨Z1331,(R Z5186 u63 63),Z1331,Z1331⟩,⟨Z2058,(R (R (R Z5851 u48 48) u60 60) u63 63),Z2058,Z2058⟩,⟨(R (R Z3102 u122 122) u123 123),Z6872,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3536,Z7042,(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R Z4641 u62 62),Z7653,Z913⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5400 u48 48) u60 60),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2342 u111 111),Z6330,(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3732,Z7139,(R Z276 u78 78)⟩,⟨Z1070,(R (R Z4792 u48 48) u78 78),Z1070,Z1070⟩,⟨Z1787,Z5561,Z1787,Z1787⟩,⟨Z2646,Z6660,Z2646,Z2646⟩⟩,⟨⟨(R Z487 u78 78),(R Z4020 u78 78),Z7321,(R Z487 u78 78)⟩,⟨Z1182,(R (R Z4896 u62 62) u78 78),Z1182,Z1182⟩,⟨Z1952,(R Z5753 u106 106),Z1952,Z1952⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6790 u111 111),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z664,(R Z4368 u63 63),Z7445,Z664⟩,⟨Z1367,Z5227,Z1367,Z1367⟩,⟨(R u121 Z2121 121),Z5974,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3263 u111 111) u123 123),Z6907,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3581,Z7070,(R u4 Z152 4)⟩,⟨Z956,(R Z4682 u60 60),Z7673,Z956⟩,⟨Z1597,(R Z5453 u63 63),Z1597,Z1597⟩,⟨(R (R Z2397 u78 78) u106 106),Z6418,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨Z334,Z3782,Z7178,Z334⟩,⟨Z1105,(R Z4818 u78 78),Z1105,Z1105⟩,⟨Z1818,(R (R Z5585 u60 60) u63 63),Z1818,Z1818⟩,⟨Z2701,Z6722,Z2701,Z2701⟩⟩,⟨⟨(R u79 Z538 79),Z4122,Z7356,(R u79 Z538 79)⟩,⟨(R u57 Z1242 57),(R Z5087 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1976,(R (R Z5780 u60 60) u106 106),Z1976,Z1976⟩,⟨(R u56 Z2869 56),Z6825,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4416 u62 62),Z7472,(R u79 Z736 79)⟩,⟨(R u32 Z1395 32),(R Z5265 u60 60),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2191,Z6102,Z2191,Z2191⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3629,Z7091,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),(R (R Z4725 u60 60) u63 63),Z7719,(R u4 Z987 4)⟩,⟨(R u32 Z1623 32),(R Z5489 u48 48),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6477,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3828,Z7220,(R u68 Z372 68)⟩,⟨Z1128,(R Z4850 u78 78),Z1128,Z1128⟩,⟨(R u68 Z1859 68),(R Z5688 u48 48),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6743,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4186 u63 63),Z7398,(R u68 Z581 68)⟩,⟨Z1288,(R Z5141 u48 48),Z1288,Z1288⟩,⟨Z2016,(R Z5818 u48 48),Z2016,Z2016⟩,⟨(R u121 Z2940 121),(R Z6845 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4511 u63 63),Z7569,(R (R Z780 u15 15) u48 48)⟩,⟨Z1469,(R (R Z5296 u48 48) u62 62),Z1469,Z1469⟩,⟨(R (R Z2240 u111 111) u123 123),Z6142,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3427,Z6974,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7012,(R u65 Z23 65)⟩,⟨Z887,(R (R Z4581 u62 62) u106 106),Z7637,Z887⟩,⟨(R u32 Z1503 32),(R Z5370 u60 60),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2293,Z6274,Z2293,Z2293⟩⟩,⟨⟨Z225,Z3691,Z7123,Z225⟩,⟨(R u53 Z1039 53),(R Z4773 u78 78),Z7806,(R u53 Z1039 53)⟩,⟨Z1735,(R Z5541 u63 63),Z1735,Z1735⟩,⟨(R Z2607 u122 122),Z6594,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3986 u78 78),Z7293,(R u65 Z430 65)⟩,⟨Z1165,(R (R Z4881 u62 62) u78 78),Z1165,Z1165⟩,⟨Z1919,(R Z5729 u60 60),Z1919,Z1919⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6776 u111 111),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4309 u63 63),Z7430,(R Z650 u78 78)⟩,⟨(R Z1339 u122 122),(R Z5201 u48 48),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2067,(R Z5856 u63 63),Z2067,Z2067⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6886,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3543,Z7053,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R Z4650 u48 48),(R Z7657 u111 111),Z917⟩,⟨Z1553,(R Z5407 u63 63),Z1553,Z1553⟩,⟨(R Z2347 u111 111),Z6362,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z281,Z3738,Z7145,Z281⟩,⟨Z1082,(R Z4799 u78 78),Z1082,Z1082⟩,⟨Z1796,(R Z5567 u48 48),Z1796,Z1796⟩,⟨(R Z2661 u123 123),Z6666,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4026 u78 78),Z7333,(R (R Z492 u78 78) u106 106)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R Z4903 u62 62) u63 63) u78 78),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1961,(R (R Z5761 u48 48) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2819 53),Z6798,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z668,(R Z4381 u106 106),Z7449,Z668⟩,⟨Z1372,(R Z5232 u60 60),Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z5983,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,Z6912,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3591,Z7075,(R u4 Z158 4)⟩,⟨Z966,(R Z4689 u63 63),(R Z7679 u111 111),Z966⟩,⟨(R u32 Z1611 32),(R Z5465 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2412,Z6450,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z341 4),Z3787,Z7188,(R u4 Z341 4)⟩,⟨Z1114,(R (R Z4823 u60 60) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1828 4),(R Z5660 u60 60),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u120 120),Z6726,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4141,Z7364,(R u4 Z551 4)⟩,⟨(R u57 Z1253 57),(R Z5101 u63 63),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1984,(R (R (R Z5788 u62 62) u63 63) u106 106),Z1984,Z1984⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6831,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4474 u106 106),(R Z7483 u111 111),(R u79 Z743 79)⟩,⟨Z1424,(R (R Z5270 u48 48) u106 106),Z1424,Z1424⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨Z3384,Z6939,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z175,Z3642,Z7098,Z175⟩,⟨(R u68 Z1002 68),(R (R Z4731 u62 62) u63 63),Z7742,(R u68 Z1002 68)⟩,⟨(R u32 Z1627 32),(R Z5497 u62 62),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6488,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z3833,Z7230,(R u68 Z379 68)⟩,⟨Z1135,(R Z4854 u78 78),Z1135,Z1135⟩,⟨(R u68 Z1864 68),(R Z5697 u63 63),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z6749,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4242 u60 60),Z7404,(R u68 Z589 68)⟩,⟨Z1300,(R (R Z5156 u63 63) u106 106),Z1300,Z1300⟩,⟨Z2026,(R Z5825 u60 60),Z2026,Z2026⟩,⟨(R u121 Z2944 121),Z6852,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4517,Z7573,(R u1 Z814 1)⟩,⟨Z1473,(R Z5305 u62 62),Z1473,Z1473⟩,⟨(R (R Z2263 u48 48) u60 60),Z6162,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3445,Z6978,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,Z7020,(R u65 Z27 65)⟩,⟨Z895,Z4589,Z7641,Z895⟩,⟨(R u32 Z1511 32),(R Z5376 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2310,Z6298,Z2310,Z2310⟩⟩,⟨⟨Z248,Z3712,Z7129,Z248⟩,⟨(R u117 Z1056 117),(R (R Z4777 u48 48) u78 78),Z7821,(R u117 Z1056 117)⟩,⟨(R Z1760 u106 106),(R (R Z5549 u62 62) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2611 u122 122),(R Z6618 u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z447,(R Z3996 u78 78),Z7297,Z447⟩,⟨Z1174,(R (R (R Z4886 u48 48) u60 60) u78 78),Z1174,Z1174⟩,⟨Z1939,(R (R Z5735 u48 48) u60 60),Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z6781,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z656,(R Z4342 u48 48),Z7436,Z656⟩,⟨Z1347,(R Z5215 u48 48),Z1347,Z1347⟩,⟨(R Z2079 u120 120),(R (R Z5866 u60 60) u62 62),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3204,Z6891,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,Z7059,(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R (R Z4665 u48 48) u62 62),Z7663,Z938⟩,⟨Z1564,(R (R Z5417 u62 62) u63 63),Z1564,Z1564⟩,⟨Z2357,Z6378,Z2357,Z2357⟩⟩,⟨⟨(R u79 Z309 79),Z3753,Z7159,(R u79 Z309 79)⟩,⟨Z1093,(R (R Z4806 u48 48) u78 78),Z1093,Z1093⟩,⟨Z1803,Z5572,Z1803,Z1803⟩,⟨Z2666,(R Z6702 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z517,(R (R Z4037 u60 60) u78 78),Z7337,Z517⟩,⟨(R Z1229 u96 96),Z5065,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1967,(R (R Z5767 u63 63) u106 106),Z1967,Z1967⟩,⟨(R u117 Z2845 117),Z6808,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z672,Z4392,Z7455,Z672⟩,⟨Z1379,Z5249,Z1379,Z1379⟩,⟨Z2154,Z6006,Z2154,Z2154⟩,⟨Z3341,Z6922,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3596,(R Z7079 u111 111),(R u68 Z163 68)⟩,⟨Z970,(R Z4702 u62 62),Z7688,Z970⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5472 u63 63) u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2491,Z6458,Z2491,Z2491⟩⟩,⟨⟨(R u4 Z351 4),Z3801,Z7192,(R u4 Z351 4)⟩,⟨Z1119,(R Z4840 u78 78),Z1119,Z1119⟩,⟨(R u4 Z1836 4),(R (R Z5669 u60 60) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u120 120),Z6733,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4165,Z7375,(R u4 Z560 4)⟩,⟨(R u121 Z1270 121),(R Z5112 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1998,(R Z5797 u48 48),Z1998,Z1998⟩,⟨(R u57 Z2915 57),Z6835,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4489,Z7502,(R (R u79 Z753 79) u111 111)⟩,⟨Z1436,(R Z5283 u62 62),Z1436,Z1436⟩,⟨Z2215,Z6123,Z2215,Z2215⟩,⟨Z3405,Z6952,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3651,Z7109,(R u1 Z182 1)⟩,⟨(R u68 Z1010 68),(R Z4753 u78 78),(R Z7756 u111 111),(R u68 Z1010 68)⟩,⟨(R u65 Z1689 65),(R (R Z5506 u60 60) u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6526,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3840,(R Z7235 u111 111),(R u1 Z398 1)⟩,⟨Z1150,(R (R Z4859 u78 78) u106 106),Z1150,Z1150⟩,⟨(R u53 Z1885 53),(R (R Z5706 u60 60) u63 63),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6757,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z599,(R Z4250 u63 63),Z7411,Z599⟩,⟨Z1311,(R Z5173 u48 48),Z1311,Z1311⟩,⟨Z2030,(R Z5831 u63 63),Z2030,Z2030⟩,⟨(R u57 Z2956 57),(R Z6860 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4546 u62 62),Z7583,(R u65 Z845 65)⟩,⟨Z1479,(R Z5320 u48 48),Z1479,Z1479⟩,⟨(R (R Z2268 u48 48) u60 60),Z6190,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3456,Z6985,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35497 ok35497)
