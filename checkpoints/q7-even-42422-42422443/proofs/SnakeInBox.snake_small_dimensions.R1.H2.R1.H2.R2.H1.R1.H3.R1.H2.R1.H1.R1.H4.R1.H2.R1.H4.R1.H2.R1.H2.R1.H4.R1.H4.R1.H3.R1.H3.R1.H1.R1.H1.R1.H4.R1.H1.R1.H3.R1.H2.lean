import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27183 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95666438078510) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 98962489573428) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 7010456380421731205134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9445818463007429755056) (lf 140750105591868) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812062219) (lf 86869471903772) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 15436054630) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 7010609506107596963860) (lf 62128917192721) (lf 62128917192721)) (lf 140754603065534)) (node (node (lf 12013756563) (lf 7895981169550786134046) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 1080990362728530022) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556769360) (lf 1153024869035114522) (lf 193520556769360) (lf 193520556769360)) (lf 3440955)) (node (node (lf 52231030431767) (lf 837764096744439852) (lf 52231030431767) (lf 52231030431767)) (node (lf 8389107741) (lf 1022425980218163268) (lf 8389107741) (lf 8389107741)) (node (lf 1958115) (lf 1153024869706203172) (lf 1958115) (lf 1958115)) (lf 3391869))) (node (node (node (lf 1335443) (lf 1106016) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 1035926878395613236) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1153012773601722382) (lf 15638012103) (lf 15638012103)) (node (lf 2023603) (lf 140751447769168) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 1026919677798285340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 963872582892437562) (lf 105015105872015) (lf 105015105872015)) (node (lf 1613973) (lf 846764700942696470) (lf 1613973) (lf 1613973)) (lf 3293449)) (node (node (lf 711652314142883974) (lf 10604183582) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515577) (lf 1022407285298987028) (lf 1515577) (lf 1515577)) (node (lf 9003074085041039229124) (lf 972868789715271718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 855771350710796430) (lf 7896017207143898185774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 140753059471464) (lf 4228243487) (lf 4228243487)) (node (lf 16175177957) (lf 972868785286086694) (lf 16175177957) (lf 16175177957)) (lf 95666437472284))) (node (node (node (lf 319495) (lf 113258757996620) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 15301640268) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1153025967741452302) (lf 44535388872717) (lf 44535388872717)) (lf 8121147479)) (node (node (lf 113811198828687) (lf 1080966172666970140) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695672337) (lf 131948912312396) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 7305757412386998288406) (lf 135804116066455) (lf 135804116066455)) (lf 3162391)) (node (node (lf 12416393365) (lf 8412679154799943008286) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 124807187529788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076843046387410583718) (lf 1044936279357980728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 95665565302830) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 972865489838211084) (lf 4094107697) (lf 4094107697)) (node (lf 16175194319) (lf 1153035865627951152) (lf 16175194319) (lf 16175194319)) (lf 1026907585385365534))) (node (node (node (lf 1384583) (lf 1035945571099918422) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 131955757547606) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 855771900063236116) (lf 114912858267791) (lf 114912858267791)) (lf 14020088513050675347516)) (node (node (lf 14026940559) (lf 131948912312348) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 1080981565830070358) (lf 1466419) (lf 1466419)) (node (lf 1654938) (lf 792721505682587674) (lf 1654938) (lf 1654938)) (lf 3162407)) (node (node (lf 837756402512576650) (lf 7896017206044386557996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 1022418282294476848) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8855486620552901755048) (lf 108862389338182) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3441009)) (node (node (lf 8412526040113757855876) (lf 9372026949020989390894) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369543875) (lf 1153025967607234572) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363505) (lf 972878680890736696) (lf 141303419363505) (lf 141303419363505)) (lf 1035922481221517356)))) (node (node (node (node (lf 548875) (lf 1026919680013271092) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 927840487338524724) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 846764700405825550) (lf 5436416071) (lf 5436416071)) (node (lf 958515) (lf 140750239809598) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 837764092583575580) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 139654083887216) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595473) (lf 1153025968144105492) (lf 132505178595473) (lf 132505178595473)) (lf 2105598)) (node (node (lf 10182728842672787832836) (lf 95668115193886) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 99517816152213) (lf 131949717815408) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892579) (lf 1153040262198132762) (lf 1892579) (lf 1892579)) (lf 3350935)) (node (node (lf 105014166282395) (lf 94566053675052) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 1044959921273897028) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859755) (lf 6789194543922755797030) (lf 1859755) (lf 1859755)) (lf 3506557))) (node (node (node (lf 1089541) (lf 16107233392) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 113262180548666) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 792711606051405838) (lf 14564335817) (lf 14564335817)) (node (lf 8389599349) (lf 1153049062452035672) (lf 8389599349) (lf 8389599349))) (node (node (lf 94567463469188) (lf 12482723868) (lf 94567463469188) (lf 94567463469188)) (node (lf 8781505959783715651750) (lf 102262903668794) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 936836693490270230) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 963857191810515078) (lf 837756398552432670) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279119913) (lf 140752723279892) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892455) (lf 846773497706807344) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 10805821584) (lf 117659421818926) (lf 10805821584) (lf 10805821584)) (node (lf 69823216705567) (lf 6936615359831718608908) (lf 69823216705567) (lf 69823216705567)) (node (lf 7584211047) (lf 7010609521500759752752) (lf 7584211047) (lf 7584211047)) (lf 1089564))) (node (node (node (lf 1368199) (lf 8926494796) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 1015884) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124496039062568972) (lf 972855591146553358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17114783975)) (node (node (lf 7600842271574581174406) (lf 113254932774940) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524526761) (lf 139646433427532) (lf 97318524526761) (lf 97318524526761)) (node (lf 135254360244374) (lf 7674701301061115166742) (lf 135254360244374) (lf 135254360244374)) (lf 3293463)) (node (node (lf 14564139161) (lf 1144001175227203614) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 124808529707088) (lf 105016045559987) (lf 105016045559987)) (node (lf 66527500755045) (lf 936852087324147772) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 88255274378863047984037892) (lf 927837189072076846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926021652528) (lf 6789140486433576091660) (lf 175926021652528) (lf 175926021652528)) (node (lf 16040911023) (lf 7305757431078695960632) (lf 16040911023) (lf 16040911023)) (lf 86870479274014))) (node (node (node (lf 1384581) (lf 126452763508832) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 15301640288) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656582) (lf 1044923084413141012) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2089087)) (node (node (lf 11879587985) (lf 125352379449372) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1080981566635507798) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701903) (lf 936836693758705690) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)) (node (node (lf 33537050976269) (lf 11543347244) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 846777891659677752) (lf 4094124061) (lf 4094124061)) (node (lf 909421) (lf 114359947477072) (lf 909421) (lf 909421)) (lf 3359091)) (node (node (lf 10847144904496058220550) (lf 117659824472116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98530627489893313900199942) (lf 140746884366348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419347153) (lf 7674701321951836094524) (lf 141303419347153) (lf 141303419347153)) (lf 94566926483500)))) (node (node (node (node (lf 1204357) (lf 98964099989511) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 963869284625989684) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 87970460450830) (lf 5973286981) (lf 5973286981)) (node (lf 811091) (lf 1153049061109858372) (lf 811091) (lf 811091))) (node (node (lf 11476885643) (lf 1080958476085461020) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 963872580610654266) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422773392) (lf 1153049057888632852) (lf 131955422773392) (lf 131955422773392)) (lf 3416479)) (node (node (lf 810731505810817156) (lf 102265185058846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 1022420478901846028) (lf 134702591025317) (lf 134702591025317)) (node (lf 64328477483077) (lf 792723705108496420) (lf 64328477483077) (lf 64328477483077)) (lf 3547567)) (node (node (lf 87421577519247) (lf 963864886579478572) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685099188) (lf 124807858077766) (lf 12685099188) (lf 12685099188)) (node (lf 7584194661) (lf 1153018272770555942) (lf 7584194661) (lf 7584194661)) (lf 3408255))) (node (node (node (lf 565253) (lf 1106044) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 126456320278586) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 7305739393590442262542) (lf 5302231115) (lf 5302231115)) (lf 8389566517)) (node (node (lf 43433863667727) (lf 786460) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 1144016568390221882) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775720983) (lf 6789140491931134230550) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 3825410069) (lf 86867861667870) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 1022435872735952918) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563297027211302) (lf 96767761432624) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211609)) (node (node (lf 2617548835) (lf 131953073193006) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 7231790286609372577804) (lf 140200551768223) (lf 140200551768223)) (node (lf 8523735143) (lf 7969849220534656024624) (lf 8523735143) (lf 8523735143)) (lf 10604290078))) (node (node (node (lf 598023) (lf 113258758144078) (lf 598023) (lf 598023)) (node (lf 90673421238057828838834188) (lf 125358150811726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784527) (lf 720658413683654676) (lf 52232238784527) (lf 52232238784527)) (lf 66527500640313)) (node (node (lf 3288473615) (lf 139646433067036) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849681) (lf 8855401038958056620110) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526426882121) (lf 891795195900248086) (lf 66526426882121) (lf 66526426882121)) (lf 3277083)) (node (node (lf 10404098780955983101962) (lf 95669054717996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103916399583387) (lf 17181728928) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500738633) (lf 140750106132540) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)) (node (node (lf 125906229436579) (lf 1080959575597514798) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 6936768482219049484300) (lf 13356277955) (lf 13356277955)) (node (lf 9372026984762097385646) (lf 1153024871048380472) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 11543085061))) (node (node (node (lf 1646737) (lf 125353252028516) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 1015904) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071970524325265550) (lf 738671709057744916) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 14093884496544365527102)) (node (node (lf 1543675923) (lf 126452159528988) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 1144046255204073568) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641437727) (lf 6936714446720102334490) (lf 52232641437727) (lf 52232641437727)) (lf 3244337)) (node (node (lf 17044242358287) (lf 125355869110316) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064438813) (lf 140752723574840) (lf 33539064438813) (lf 33539064438813)) (node (lf 909355) (lf 127554087092318) (lf 909355) (lf 909355)) (lf 3375481)) (node (node (lf 783718705347707014) (lf 131953475846196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 1153002877996924942) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419314353) (lf 1153029269363392572) (lf 141303419314353) (lf 141303419314353)) (lf 11678048302)))) (node (node (node (node (lf 1335431) (lf 13825531982) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 8486529193584326639668) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 1153011674090078222) (lf 7047159881) (lf 7047159881)) (node (lf 2023669) (lf 1153040265150922822) (lf 2023669) (lf 2023669))) (node (node (lf 42334217707533) (lf 12080021532) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 927843784262795322) (lf 131403519221927) (lf 131403519221927)) (node (lf 2007257) (lf 738678309885607958) (lf 2007257) (lf 2007257)) (lf 3178761)) (node (node (lf 10256777031044749778950) (lf 10603986974) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9002857885867424759956) (lf 124805308334094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 107598678076771388835266596) (lf 792724804620124198) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591)) (node (node (lf 720663361889681550) (lf 8855473077860397006892) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1564735) (lf 140752723771472) (lf 1564735) (lf 1564735)) (node (lf 7315693613) (lf 7969849215037097885734) (lf 7315693613) (lf 7315693613)) (lf 3539327))) (node (node (node (lf 1613957) (lf 17046757502) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 139650460008506) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 1153024868229808142) (lf 1663171) (lf 1663171)) (lf 2007221)) (node (node (lf 81605370723245044590043142) (lf 983068) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703087) (lf 1144027563506122828) (lf 7583703087) (lf 7583703087)) (node (lf 65427317907479) (lf 6936804516513626652694) (lf 65427317907479) (lf 65427317907479)) (lf 3178773)) (node (node (lf 10805780631) (lf 927828391100006430) (lf 10805780631) (lf 10805780631)) (node (lf 12416516248) (lf 124805576917028) (lf 12416516248) (lf 12416516248)) (node (lf 135805726941383) (lf 882806692772347960) (lf 135805726941383) (lf 135805726941383)) (lf 3244383)) (node (node (lf 12013838499) (lf 837765194645454894) (lf 12013838499) (lf 12013838499)) (node (lf 139650795946142) (lf 828750301762093068) (lf 139650795946142) (lf 139650795946142)) (node (lf 8523735087) (lf 7674737344151785357360) (lf 8523735087) (lf 8523735087)) (lf 927828393583034398))) (node (node (node (lf 598057) (lf 113258758373454) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 139651802185806) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 747685509006147604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1024123)) (node (node (lf 5436219409) (lf 1144027563506122780) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328744) (lf 1080977167783559246) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14564384969) (lf 972859989193064470) (lf 14564384969) (lf 14564384969)) (lf 3227941)) (node (node (lf 10671579275) (lf 9371729710346070769708) (lf 10671579275) (lf 10671579275)) (node (lf 855787295844221098) (lf 1022424878559035428) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 132506789404841) (lf 107762877710404) (lf 132506789404841) (lf 132506789404841)) (lf 3457387)) (node (node (lf 6641602578041397330052) (lf 8855464071760653877294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 7010609501709550452748) (lf 55530505183301) (lf 55530505183301)) (node (lf 13577312605488510992432) (lf 1153025970560024632) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94566926090284))) (node (node (node (lf 7379454317793767374980) (lf 139646433427461) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 15301804132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192783) (lf 6936768486617095995412) (lf 62128917192783) (lf 62128917192783)) (lf 141304358887615)) (node (node (lf 10403094675) (lf 139646433427484) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 1080989263216902244) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690018385) (lf 1153022670011826202) (lf 53332690018385) (lf 53332690018385)) (lf 3178809)) (node (node (lf 52228882915343) (lf 11543740460) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074909) (lf 1044959920737026108) (lf 4094074909) (lf 4094074909)) (node (lf 1958125) (lf 6789194542823244169252) (lf 1958125) (lf 1958125)) (lf 3506553)) (node (node (lf 1035923583015338118) (lf 7896044232040197341236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 7010438366023221690382) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445818464107210014896) (lf 936852082894962748) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 927837185984806919))))) (node (node (node (node (node (lf 286727) (lf 12080685108) (lf 286727) (lf 286727)) (node (lf 7046766631) (lf 98964100186164) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1153006176531857422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 974965) (lf 1153049060572987452) (lf 974965) (lf 974965))) (node (node (lf 9597722763) (lf 783720896249823260) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994347) (lf 139653412798566) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553310987325458780586000) (lf 7674692292762348781588) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243271870)) (node (node (lf 801725406134829203) (lf 774706005379743774) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 101716973740181) (lf 9372026979807314968678) (lf 101716973740181) (lf 101716973740181)) (node (lf 827491) (lf 855768597904474138) (lf 827491) (lf 827491)) (lf 3473723)) (node (node (lf 52231030431759) (lf 837764097012875308) (lf 52231030431759) (lf 52231030431759)) (node (lf 33538661785629) (lf 1022431477776384068) (lf 33538661785629) (lf 33538661785629)) (node (lf 1958091) (lf 1153035864822644772) (lf 1958091) (lf 1958091)) (lf 3416479))) (node (node (node (lf 1597587) (lf 15301910628) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 1080962874669400116) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 6936768483318561112078) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 1153049061915164752) (lf 1859763) (lf 1859763))) (node (node (lf 81000834017453136398098436) (lf 1035926877187244060) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 963872583160873018) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007189) (lf 855771900197453846) (lf 2007189) (lf 2007189)) (lf 3326217)) (node (node (lf 7895918115861830975622) (lf 10604216350) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 1022418280415428628) (lf 3825639465) (lf 3825639465)) (node (lf 9003074085041039229092) (lf 91270203293734) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408207)) (node (node (lf 88521290481808) (lf 102266258800686) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341871) (lf 720654015100207116) (lf 8523341871) (lf 8523341871)) (node (lf 16175177901) (lf 140748629196838) (lf 16175177901) (lf 16175177901)) (lf 98964972404764))) (node (node (node (lf 581639) (lf 8926265420) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 15435874380) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1153029266276384782) (lf 59928820162573) (lf 59928820162573)) (lf 8523800679)) (node (node (lf 6420178585566483398790) (lf 102262634922012) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703081) (lf 8322285644) (lf 7583703081) (lf 7583703081)) (node (lf 135254427492550) (lf 7969840199041750106134) (lf 135254427492550) (lf 135254427492550)) (lf 3211543)) (node (node (lf 14563877013) (lf 8486466131094915432478) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 124807724400708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870067985174806694) (lf 140749837697080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 1351717) (lf 7896134300734210031662) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010416) (lf 87970326233100) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16175194287) (lf 972874282844225584) (lf 16175194287) (lf 16175194287)) (lf 1035914784774340638))) (node (node (node (lf 1646727) (lf 117656804884566) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 14362280022) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 936836693356052500) (lf 131405666967695) (lf 131405666967695)) (lf 1711436586065756220)) (node (node (lf 10805715085) (lf 8322285596) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 117656066457686) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001999) (lf 828750302701617178) (lf 53332690001999) (lf 53332690001999)) (lf 3211559)) (node (node (lf 15944730714125) (lf 810742497369554988) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1022424879364341808) (lf 1548349) (lf 1548349)) (node (lf 1049465172316979368) (lf 1044943975939375174) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457393)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 7969876222341210996748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507191877809) (lf 1153040264211398712) (lf 132507191877809) (lf 132507191877809)) (lf 1080958477495304236)))) (node (node (node (node (lf 286739) (lf 1026919677798285319) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 927840487606960180) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 855771899660582926) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 1153049060707205182) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 94563100622876) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 1015928) (lf 34637904994319) (lf 34637904994319)) (node (lf 131955422773448) (lf 1153035863748902932) (lf 131955422773448) (lf 131955422773448)) (lf 17249059056)) (node (node (lf 10182836929063844724740) (lf 7600842271570151194654) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 139646433460344) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859779) (lf 140747823890458) (lf 1859779) (lf 1859779)) (lf 3375425)) (node (node (lf 88521357582479) (lf 94566322110508) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 140752723673156) (lf 103916399665325) (lf 103916399665325)) (node (lf 1663147) (lf 6936768496512700645414) (lf 1663147) (lf 1663147)) (lf 3539325))) (node (node (node (lf 106501) (lf 1089656) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 117660227125306) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1153018271159943182) (lf 15638077641) (lf 15638077641)) (node (lf 8121131109) (lf 140753058463838) (lf 8121131109) (lf 8121131109))) (node (node (lf 94567664820356) (lf 622620) (lf 94567664820356) (lf 94567664820356)) (node (lf 8781442908838841073806) (lf 1144016568389992506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721043) (lf 972865490509299734) (lf 52232775721043) (lf 52232775721043)) (lf 3260685)) (node (node (lf 1677910037) (lf 8412553054010376405022) (lf 1677910037) (lf 1677910037)) (node (lf 8120639529) (lf 124805308399638) (lf 8120639529) (lf 8120639529)) (node (lf 57731273252903) (lf 855780696961564720) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 88521290481808) (lf 11677728814) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 720657313635139596) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523751535) (lf 7674692308155511570480) (lf 8523751535) (lf 8523751535)) (lf 1105948))) (node (node (node (lf 1630343) (lf 139647037456460) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 17046683724) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1153040261392826382) (lf 1695823) (lf 1695823)) (lf 17114783959)) (node (node (lf 7600842271574514024582) (lf 6443073564) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524526737) (lf 963883576398102606) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 7969849206241004863510) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 1269787) (lf 8486529181489698734110) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 124809066578008) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273498697) (lf 972880884343177276) (lf 57731273498697) (lf 57731273498697)) (lf 3359079)) (node (node (lf 88255274414891845003001860) (lf 963865984212058158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175925887434800) (lf 6936714439023520940044) (lf 175925887434800) (lf 175925887434800)) (node (lf 17114718415) (lf 7674692312553558081592) (lf 17114718415) (lf 17114718415)) (lf 86870345089054))) (node (node (node (lf 1646725) (lf 131950321729632) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 15435874400) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 140748226986004) (lf 936862535504150670) (lf 936862535504150670)) (lf 14093884496544902529118)) (node (node (lf 14027071633) (lf 1144039658134208540) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 117656066654294) (lf 12148170899) (lf 12148170899)) (node (lf 53332689936415) (lf 972865490777735194) (lf 53332689936415) (lf 53332689936415)) (lf 3326247)) (node (node (lf 1279055281468424212) (lf 113261241024556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8389107771) (lf 1022420481854636088) (lf 8389107771) (lf 8389107771)) (node (lf 893027) (lf 140751448309840) (lf 893027) (lf 893027)) (lf 3424627)) (node (node (lf 10847144907794660253702) (lf 12080382004) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98531217785703672605851654) (lf 1153049057351761932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419347121) (lf 855787289602146364) (lf 141303419347121) (lf 141303419347121)) (lf 94566321848327)))) (node (node (node (node (lf 1335429) (lf 12483338298) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 1026919677798645812) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1044923084010487822) (lf 7047028805) (lf 7047028805)) (node (lf 811059) (lf 936857580453101638) (lf 811059) (lf 811059))) (node (node (lf 13624369291) (lf 94566321848348) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 1080966172667117626) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360086160) (lf 720660612841160726) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 10603823134) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 103915996881045) (lf 1022424876948422668) (lf 103915996881045) (lf 103915996881045)) (node (lf 57731139018789) (lf 828752502127525924) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 105014032031895) (lf 1080958476085887020) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685099180) (lf 124808529166416) (lf 12685099180) (lf 12685099180)) (node (lf 8389533805) (lf 8560118003799113007142) (lf 8389533805) (lf 8389533805)) (lf 3441023))) (node (node (node (lf 1155205) (lf 17046683653) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 131953878499386) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 7674674275065304383502) (lf 13893198019) (lf 13893198019)) (lf 7852564533)) (node (node (lf 81604190059559036492267526) (lf 15301640220) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 963883575726948428) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 7305658333195195957270) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 5972893717) (lf 86869472280606) (lf 5972893717) (lf 5972893717)) (node (lf 12416614568) (lf 124804636852246) (lf 12416614568) (lf 12416614568)) (node (lf 131407277777063) (lf 140749300826160) (lf 131407277777063) (lf 131407277777063)) (lf 3227993)) (node (node (lf 2886000675) (lf 11677925422) (lf 2886000675) (lf 2886000675)) (node (lf 105015844126878) (lf 720658413146783756) (lf 105015844126878) (lf 105015844126878)) (node (lf 7449927759) (lf 855780692532379696) (lf 7449927759) (lf 7449927759)) (lf 10604306462))) (node (node (node (lf 204817) (lf 1035941173053407310) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 131955220676686) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 6936651393026784149524) (lf 52232104501263) (lf 52232104501263)) (lf 13872496543863466164312)) (node (node (lf 5435957263) (lf 113256140750876) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833321) (lf 963883578008715342) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691792317210438467608) (lf 1153030366324899862) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490077)) (node (node (lf 102815008776339) (lf 7600842279266732589100) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 1022413883442593828) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500738601) (lf 936853186835775550) (lf 66527500738601) (lf 66527500738601)) (lf 3260777)) (node (node (lf 99517413531813) (lf 95665833902126) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 1153018271025725452) (lf 13624729795) (lf 13624729795)) (node (lf 1974385) (lf 7674701319752812838968) (lf 1974385) (lf 1974385)) (lf 11543814188))) (node (node (node (lf 1384601) (lf 125352379449351) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 17046683744) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 6936723450620822208532) (lf 1712209) (lf 1712209)) (lf 115457101795695841518534718)) (node (node (lf 1812111379) (lf 1144040757645852700) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 139646433460320) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 6936768489915630878746) (lf 69825364418591) (lf 69825364418591)) (lf 3309873)) (node (node (lf 34636696870935) (lf 126455380754476) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860077) (lf 1022424880169648188) (lf 68723570860077) (lf 68723570860077)) (node (lf 811051) (lf 17181179998) (lf 811051) (lf 811051)) (lf 3408249)) (node (node (lf 8486285992611741450374) (lf 12080578612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 720658413281001486) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789224625) (lf 7969885255928744820796) (lf 132506789224625) (lf 132506789224625)) (lf 837765197128482862)))) (node (node (node (node (lf 1204363) (lf 14362402902) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 8855464075059188760628) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 6936723447322287325198) (lf 13490512069) (lf 13490512069)) (node (lf 2007267) (lf 140750776680518) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 837768490630152220) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 927843785873408058) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777813) (lf 747685509140365334) (lf 1777813) (lf 1777813)) (lf 3211529)) (node (node (lf 87421443301523) (lf 125354929586206) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 1022424877082640398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307766132933) (lf 828753601639153702) (lf 130307766132933) (lf 130307766132933)) (lf 3227975)) (node (node (lf 855771900802187414) (lf 9372026947921477763116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341807) (lf 124809066037336) (lf 4228341807) (lf 4228341807)) (node (lf 8389501005) (lf 855775194974240806) (lf 8389501005) (lf 8389501005)) (lf 8926265351))) (node (node (node (lf 1105927) (lf 927843786880041018) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 13825065036) (lf 12550758563) (lf 12550758563)) (node (lf 1663115) (lf 7674701296663068655630) (lf 1663115) (lf 1663115)) (lf 2023543)) (node (node (lf 96217938927759) (lf 1015836) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695672361) (lf 1080981565829988428) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 7010591492808599076886) (lf 135804250415303) (lf 135804250415303)) (lf 3195157)) (node (node (lf 12416393367) (lf 8855364983772758523934) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 124805711134758) (lf 101716906541208) (lf 101716906541208)) (node (lf 135805189808295) (lf 936849888300892216) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)) (node (node (lf 11476983971) (lf 927837185985052718) (lf 11476983971) (lf 11476983971)) (node (lf 4228358201) (lf 846764700271607820) (lf 4228358201) (lf 4228358201)) (node (lf 7449731119) (lf 891809489551409200) (lf 7449731119) (lf 7449731119)) (lf 927828393717252126))) (node (node (node (lf 79791760605869320014184452) (lf 1144027564110495822) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 14362083414) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 792721505279934484) (lf 114912858300615) (lf 114912858300615)) (lf 1040507)) (node (node (lf 9731956877) (lf 117655797940252) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328720) (lf 113258019946574) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384921) (lf 1153040261929697302) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 12550660251) (lf 98967589650476) (lf 12550660251) (lf 12550660251)) (node (lf 855787295844221082) (lf 140752723410980) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 132506789388489) (lf 140750643003460) (lf 132506789388489) (lf 132506789388489)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 1026916380605972526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7674692288364302270476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13577312605488510795824) (lf 7674737348549831868472) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 963864887183458348))) (node (node (node (lf 1138699) (lf 10603446300) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 15301836900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 1153018271562596372) (lf 62127843418185) (lf 62127843418185)) (lf 140754603131118)) (node (node (lf 12013707411) (lf 139646433460252) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9372026978707803340900) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585320401457315920) (lf 7010609509406131847194) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277113)) (node (node (lf 52231030431771) (lf 139649520484396) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107765) (lf 140752723607612) (lf 8389107765) (lf 8389107765)) (node (lf 1941731) (lf 8560081973902582349860) (lf 1941731) (lf 1941731)) (lf 3187075)) (node (node (lf 1384489) (lf 837768493180338228) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 675618015739559950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8892402629997261095088) (lf 1153035866433257532) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 963865986829303854))))) (node (node (node (node (node (lf 155659) (lf 837768495663366196) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 98964368621620) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 792721504877281294) (lf 1646665) (lf 1646665)) (node (lf 958563) (lf 1153035866567475262) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 810742494416699420) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 16107110512) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 846758100114833428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17249059056)) (node (node (lf 1220629) (lf 774706005648179230) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 126452159676518) (lf 103915996995749) (lf 103915996995749)) (node (lf 843875) (lf 1153025968546758682) (lf 843875) (lf 843875)) (lf 3506491)) (node (node (lf 88521357615255) (lf 963864884029259820) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 1022435875822960708) (lf 68723570810925) (lf 68723570810925)) (node (lf 1958059) (lf 972867685774458916) (lf 1958059) (lf 1958059)) (lf 3441021))) (node (node (node (lf 1597603) (lf 15436128358) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1144013269855305780) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 7305703364793423233038) (lf 14564270277) (lf 14564270277)) (node (lf 135256306630834) (lf 1044953867785846872) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 774698310208405636) (lf 98964099989532) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458745999) (lf 1026922976333529146) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443285653) (lf 882793497961725974) (lf 16443285653) (lf 16443285653)) (lf 3178765)) (node (node (lf 963853893275631750) (lf 139648580960286) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 1022420479438716948) (lf 3825639449) (lf 3825639449)) (node (lf 9003056068993060733092) (lf 140748629737510) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440975)) (node (node (lf 88521290481808) (lf 11677564974) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341855) (lf 6051171644292049518604) (lf 8523341855) (lf 8523341855)) (node (lf 15906676909) (lf 8560118009296671146032) (lf 15906676909) (lf 15906676909)) (lf 98959536390151))) (node (node (node (lf 1171591) (lf 131950321729612) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 16107044940) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 1153030365788028942) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8523800663)) (node (node (lf 7600770206283894702214) (lf 102262903357468) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703057) (lf 139646433230924) (lf 7583703057) (lf 7583703057)) (node (lf 118761685827734) (lf 846759199626461206) (lf 118761685827734) (lf 118761685827734)) (lf 3227927)) (node (node (lf 12416458905) (lf 963857189729648670) (lf 12416458905) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 124807858618438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1908841) (lf 855787294031331388) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 55528894341157) (lf 927837187193028654) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926021685304) (lf 1044923083876270092) (lf 175926021685304) (lf 175926021685304)) (node (lf 17114718439) (lf 1153040263674527792) (lf 17114718439) (lf 17114718439)) (lf 1080950780913909790))) (node (node (node (lf 1187973) (lf 1144031962157006934) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 14362312790) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 972865490375082004) (lf 113813078204559) (lf 113813078204559)) (lf 1711436586065690684)) (node (node (lf 11879456909) (lf 1035953265466703900) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 1144031961552781398) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701911) (lf 846764701211131930) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 33537051025429) (lf 810742499248603180) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 1044959919931719728) (lf 4094124085) (lf 4094124085)) (node (lf 1080992019110232232) (lf 140750777221190) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3482023)) (node (node (lf 10846892702916925472774) (lf 12080218164) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 1153035863212032012) (lf 1630279) (lf 1630279)) (node (lf 141303419347177) (lf 140749837156408) (lf 141303419347177) (lf 141303419347177)) (lf 94566926450732)))) (node (node (node (node (lf 548883) (lf 1035926879268028468) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 8412679166894570913844) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 936836692953399310) (lf 7047028807) (lf 7047028807)) (node (lf 974931) (lf 1153035866970128452) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 94564442800156) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 17046683768) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912791167120) (lf 1153040261795479572) (lf 114912791167120) (lf 114912791167120)) (lf 17249059056)) (node (node (lf 12147925139) (lf 8855220868584682405918) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 124807724097604) (lf 103916265447573) (lf 103916265447573)) (node (lf 1859747) (lf 1153049058291286042) (lf 1859747) (lf 1859747)) (lf 3408193)) (node (node (lf 105014166282391) (lf 7896134299634698403884) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916332548268) (lf 1022431477910601798) (lf 103916332548268) (lf 103916332548268)) (node (lf 1071986468854513834) (lf 792724800190939174) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3359103))) (node (node (node (lf 172037) (lf 983047) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 12483035194) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 6936804512115580141582) (lf 15638143177) (lf 15638143177)) (lf 8121131061)) (node (node (lf 1171471) (lf 13825064988) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 102262903865402) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 87970997321750) (lf 52232775721031) (lf 52232775721031)) (lf 3326221)) (node (node (lf 3825410071) (lf 8855274911780210950174) (lf 3825410071) (lf 3825410071)) (node (lf 8120639513) (lf 1022424877619511318) (lf 8120639513) (lf 8120639513)) (node (lf 108203214782563847118798918) (lf 936845490254381104) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369)) (node (node (lf 10805772432) (lf 125356003328046) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 6051198665889813790732) (lf 140200551866543) (lf 140200551866543)) (node (lf 7584211023) (lf 1153024870511509552) (lf 7584211023) (lf 7584211023)) (lf 125353251864604))) (node (node (node (lf 204807) (lf 963883579015348302) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 117661569302606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 140747018584078) (lf 52232238784583) (lf 52232238784583)) (lf 16577781975)) (node (node (lf 1187857) (lf 125351037075484) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 8412679181188222074958) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348809) (lf 855766398881218582) (lf 53332287348809) (lf 53332287348809)) (lf 3162395)) (node (node (lf 32437673631771) (lf 1026907584512950302) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 15235022942) (lf 105016045559963) (lf 105016045559963)) (node (lf 66528037642343) (lf 103364831199292) (lf 66528037642343) (lf 66528037642343)) (lf 3408231)) (node (node (lf 88255274414894044227608580) (lf 963865985822670894) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 7969732107153134878732) (lf 1597507) (lf 1597507)) (node (lf 17114718383) (lf 7969840217733447778360) (lf 17114718383) (lf 17114718383)) (lf 783720902088310828))) (node (node (node (lf 1253521) (lf 8926494816) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 16107044960) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656526) (lf 6789140490831622602772) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 14093884496544902529086)) (node (node (lf 14027202705) (lf 1080990361923141660) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1035953265466703968) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701855) (lf 87971265757210) (lf 69825498701855) (lf 69825498701855)) (lf 3457325)) (node (node (lf 1279055281468424204) (lf 117659287601196) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 33539064504365) (lf 1022424879901212728) (lf 33539064504365) (lf 33539064504365)) (node (lf 892971) (lf 118757993988184) (lf 892971) (lf 892971)) (lf 3539315)) (node (node (lf 96218610196643) (lf 125356405981236) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821732469624815622) (lf 720657313769357326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057660081) (lf 1153025970828460092) (lf 132507057660081) (lf 132507057660081)) (lf 810743599364210734)))) (node (node (node (node (lf 1138823) (lf 1089612) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 1080962874132398132) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 140748226936846) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 1153035867104346182) (lf 679987) (lf 679987))) (node (node (lf 7453250302387237781643) (lf 11677319196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 102262903504954) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422724240) (lf 7010456384819777716246) (lf 131955422724240) (lf 131955422724240)) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 113260301500446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 1044959917515800588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678076773038304280644) (lf 846766900637040676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342661)) (node (node (lf 105014032031887) (lf 94566322274348) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916332548268) (lf 1044959922079203408) (lf 103916332548268) (lf 103916332548268)) (node (lf 7584194637) (lf 1153024869840420902) (lf 7584194637) (lf 7584194637)) (lf 3473791))) (node (node (node (lf 1220741) (lf 17046741118) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 12483231802) (lf 11745452195) (lf 11745452195)) (node (lf 1695947) (lf 1153022669206519822) (lf 1695947) (lf 1695947)) (lf 2007269)) (node (node (lf 81605370651179753903570950) (lf 15435874332) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719405) (lf 1026933971449659468) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470487) (lf 1153012774138593302) (lf 52232641470487) (lf 52232641470487)) (lf 3260687)) (node (node (lf 5973155865) (lf 1144001175227039774) (lf 5973155865) (lf 5973155865)) (node (lf 12416614552) (lf 124805308432410) (lf 12416614552) (lf 12416614552)) (node (lf 135805324288167) (lf 846777895753318456) (lf 135805324288167) (lf 135805324288167)) (lf 3277145)) (node (node (lf 11208532131) (lf 11677958190) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 720660612170072076) (lf 139650796044462) (lf 139650796044462)) (node (lf 7449927727) (lf 1153025970023153712) (lf 7449927727) (lf 7449927727)) (lf 86870344695838))) (node (node (node (lf 598033) (lf 1080977169327194190) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 13825409102) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 720660612706942996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13872496543863466164280)) (node (node (lf 3288473613) (lf 1080977167783411740) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 963883578277150798) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900403601495359512) (lf 936831192174034966) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3178789)) (node (node (lf 10671579283) (lf 783720899605282860) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 1022418281489170468) (lf 105015911276699) (lf 105015911276699)) (node (lf 108807751456828358694338600) (lf 104464342827070) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359083)) (node (node (lf 125906229469349) (lf 1144009971320225838) (lf 125906229469349) (lf 125906229469349)) (node (lf 1017924579749298371) (lf 6936804511016068513804) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 62129454063665) (lf 7969849224932702535736) (lf 62129454063665) (lf 62129454063665)) (lf 11543085063))) (node (node (node (lf 1646745) (lf 131950321827952) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 747678908312502292) (lf 53331750412365) (lf 53331750412365)) (lf 141304358953199)) (node (node (lf 1812127763) (lf 131949449314332) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 1035953266943115364) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825364353055) (lf 1153018271965249562) (lf 69825364353055) (lf 69825364353055)) (lf 3375413)) (node (node (lf 52228882915351) (lf 131952938975276) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860061) (lf 1022431477239513148) (lf 68723570860061) (lf 68723570860061)) (node (lf 614443) (lf 140753058922600) (lf 614443) (lf 614443)) (lf 3424633)) (node (node (lf 1035920284480454790) (lf 12080611380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 6124994650483552600078) (lf 127007486173379) (lf 127007486173379)) (node (lf 141303419117745) (lf 891816086621175868) (lf 141303419117745) (lf 141303419117745)) (lf 927837185984806917)))) (node (node (node (node (lf 1335435) (lf 786437) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 1026919679140855860) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 7305658328797149446158) (lf 14027399367) (lf 14027399367)) (node (lf 2007219) (lf 972891875030270032) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 98961147199516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 927843786141843514) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 792721505414152214) (lf 16443449541) (lf 16443449541)) (lf 3227913)) (node (node (lf 118208171548823) (lf 126454441230366) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 140752723230734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705812644005) (lf 846768000148668454) (lf 134705812644005) (lf 134705812644005)) (lf 3260743)) (node (node (lf 855771900802187406) (lf 1144008871808794668) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228341791) (lf 140752723837016) (lf 4228341791) (lf 4228341791)) (node (lf 8389500973) (lf 1153025969352065062) (lf 8389500973) (lf 8389500973)) (lf 8926461959))) (node (node (node (lf 122887) (lf 102263641866298) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 14362001484) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 7969849201842958352398) (lf 44535388921869) (lf 44535388921869)) (lf 8523817079)) (node (node (lf 113810124972175) (lf 17046683676) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 117655797940300) (lf 3288702993) (lf 3288702993)) (node (lf 119311441649815) (lf 7969822184643240591382) (lf 119311441649815) (lf 119311441649815)) (lf 3227925)) (node (node (lf 14563877015) (lf 9371873817837565493278) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 124806382223408) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394310) (lf 972878685319921720) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 12013854883) (lf 963865983540887598) (lf 12013854883) (lf 12013854883)) (node (lf 4228358193) (lf 855771899526365196) (lf 4228358193) (lf 4228358193)) (node (lf 16175194343) (lf 1153030368069730352) (lf 16175194343) (lf 16175194343)) (lf 963857190736281630))) (node (node (node (lf 1187975) (lf 117656804655190) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 125358687682646) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 828750302298963988) (lf 114912858300559) (lf 114912858300559)) (lf 1007675)) (node (node (lf 10805715087) (lf 117656066375708) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026295952) (lf 1144027563506270286) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311374549144) (lf 140747555454998) (lf 119311374549144) (lf 119311374549144)) (lf 3309861)) (node (node (lf 12550627475) (lf 6862999537914772619308) (lf 12550627475) (lf 12550627475)) (node (lf 855787295844155546) (lf 1022424878693253158) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1080992019110461640) (lf 936857584882286662) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375473)) (node (node (lf 8412526037914533249156) (lf 8855473078959908634670) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 846753702068322316) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 141303419363561) (lf 7969885253729721565240) (lf 141303419363561) (lf 141303419363561)) (lf 94566926254124))) (node (node (node (lf 1006739467) (lf 927828389891653660) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 139653278580836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 6936804515414115024916) (lf 62128917192781) (lf 62128917192781)) (lf 1153061708850118846)) (node (node (lf 10403111059) (lf 94568603549726) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 125352648048740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 193520556818520) (lf 7674692296060883664922) (lf 193520556818520) (lf 193520556818520)) (lf 3359035)) (node (node (lf 34636696838159) (lf 7896044227642150830124) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 1022424880303865918) (lf 4094009373) (lf 4094009373)) (node (lf 1941707) (lf 1153018272636338212) (lf 1941707) (lf 1941707)) (lf 3219847)) (node (node (lf 2751782949) (lf 837768495059386420) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1153003977508569102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445818464107209818288) (lf 972880879913992252) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1026916381478387758))))) (node (node (node (node (node (lf 286731) (lf 963869285229969460) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 7896134304032744914996) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 828750301896310798) (lf 4899528773) (lf 4899528773)) (node (lf 958547) (lf 1153040264614051902) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 11543085084) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 16107143280) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 1153024868632461332) (lf 132505178595529) (lf 132505178595529)) (lf 17249059056)) (node (node (lf 83417800140907063963435012) (lf 9371720695450234617886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995733) (lf 1144040757646000230) (lf 103915996995733) (lf 103915996995733)) (node (lf 1876195) (lf 1153035864151556122) (lf 1876195) (lf 1876195)) (lf 3522875)) (node (node (lf 88521357615247) (lf 94564443062316) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 124807723860036) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859787) (lf 140748494979108) (lf 1859787) (lf 1859787)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 16107217008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 12482871354) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 7674638246268285353998) (lf 15638012101) (lf 15638012101)) (node (lf 2007157) (lf 140751984640088) (lf 2007157) (lf 2007157))) (node (node (lf 79174300680324) (lf 98964368424988) (lf 79174300680324) (lf 79174300680324)) (node (lf 7010555477762724118670) (lf 1080966172667281466) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134154915709076) (lf 891800697216483350) (lf 134154915709076) (lf 134154915709076)) (lf 3195149)) (node (node (lf 963857191877664902) (lf 7896044219945569435678) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8120639541) (lf 1022424877485293588) (lf 8120639541) (lf 8120639541)) (node (lf 9003074083391570215076) (lf 828759099197292592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457359)) (node (node (lf 10805821592) (lf 113261375242286) (lf 10805821592) (lf 10805821592)) (node (lf 69823216705583) (lf 6493893502061884063756) (lf 69823216705583) (lf 69823216705583)) (node (lf 1957999) (lf 1153022671488221232) (lf 1957999) (lf 1957999)) (lf 98965106622492))) (node (node (node (lf 1237127) (lf 8926462028) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 983116) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 1153035863346249742) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7986798679)) (node (node (lf 7600842263877932630150) (lf 1144016568389681180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 131949717749836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135254427492502) (lf 1153024868766679062) (lf 135254427492502) (lf 135254427492502)) (lf 3277079)) (node (node (lf 14563942553) (lf 9371909846634584522782) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 114359947518032) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243941) (lf 882808891795603516) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)) (node (node (lf 88253503491431971867082756) (lf 927837188803641390) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926021685296) (lf 140748226920460) (lf 175926021685296) (lf 175926021685296)) (node (lf 16040911055) (lf 140749300285488) (lf 16040911055) (lf 16040911055)) (lf 86870345056286))) (node (node (node (lf 1253509) (lf 125353251864672) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 139652339056726) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 87970863104020) (lf 131405532684431) (lf 131405532684431)) (lf 14020088513050675347516)) (node (node (lf 14026940557) (lf 1080989262411497500) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 1035945570093285462) (lf 12550840499) (lf 12550840499)) (node (lf 53332690001951) (lf 855771900465889306) (lf 53332690001951) (lf 53332690001951)) (lf 3260711)) (node (node (lf 33537051025421) (lf 102266124582956) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124077) (lf 140752723509296) (lf 4094124077) (lf 4094124077)) (node (lf 1080992018976014504) (lf 972891879459455056) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539313)) (node (node (lf 88859811084653856798556166) (lf 113261777895476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1153040261258608652) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057856721) (lf 1153049060304551992) (lf 132507057856721) (lf 132507057856721)) (lf 94566321848325)))) (node (node (node (node (lf 548899) (lf 98964972961844) (lf 548899) (lf 548899)) (node (lf 7046897705) (lf 963869284357554228) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 972865489972428814) (lf 5436416069) (lf 5436416069)) (node (lf 974899) (lf 972885277960503364) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 1035922479140667420) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 17046683772) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823360086160) (lf 140747421237268) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2105584)) (node (node (lf 12147957909) (lf 98966650126366) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 124805308317708) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876069) (lf 747687708834709540) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 105014166282383) (lf 927836087681400876) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916332548268) (lf 1022435875957178438) (lf 103916332548268) (lf 103916332548268)) (node (lf 1941613) (lf 8560081975002093977638) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 303109) (lf 1089660) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 125356808634426) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 7010591488410552565774) (lf 1663051) (lf 1663051)) (lf 8389566565)) (node (node (lf 25840603766799) (lf 14362001436) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 1144016568390189114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65427317923927) (lf 140748227002390) (lf 65427317923927) (lf 65427317923927)) (lf 3162383)) (node (node (lf 5972893719) (lf 927828389892030494) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 1022425977131155478) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 108203214782563847118798886) (lf 972874287273410608) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841)) (node (node (lf 1335331) (lf 126455514972206) (lf 1335331) (lf 1335331)) (node (lf 140200551866527) (lf 6936642381429482881036) (lf 140200551866527) (lf 140200551866527)) (node (lf 7584210991) (lf 7674701315354766327856) (lf 7584210991) (lf 7584210991)) (lf 774706006252159006))) (node (node (node (lf 335879) (lf 113258623926350) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651596) (lf 13825212494) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1153049057485979662) (lf 44535523106831) (lf 44535523106831)) (lf 139654554501334)) (node (node (lf 1140973581) (lf 8053686300) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 8486466157483194499150) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 1153025968278323222) (lf 66526963769431) (lf 66526963769431)) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 1035914783767707678) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399648923) (lf 127558583844968) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642341) (lf 1044938478381236284) (lf 66528037642341) (lf 66528037642341)) (lf 3424615)) (node (node (lf 99517413499043) (lf 963865986091106350) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 1153011673955860492) (lf 4765294659) (lf 4765294659)) (node (lf 16040714415) (lf 846777891324133432) (lf 16040714415) (lf 16040714415)) (lf 810742499852582956))) (node (node (node (lf 1384593) (lf 139647037456480) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 983136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416623758) (lf 6936714443421567451156) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 14093884496544902398014)) (node (node (lf 1204243) (lf 126451891093532) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 131949717749856) (lf 12550824083) (lf 12550824083)) (node (lf 69825364418639) (lf 140748227035162) (lf 69825364418639) (lf 69825364418639)) (lf 3211569)) (node (node (lf 1302559) (lf 11543511084) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1044959920468590648) (lf 68723570860085) (lf 68723570860085)) (node (lf 909411) (lf 140751985180760) (lf 909411) (lf 909411)) (lf 3252619)) (node (node (lf 127005338427555) (lf 126455917625396) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 6936642382528994508814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141303419314385) (lf 882808887366418492) (lf 141303419314385) (lf 141303419314385)) (lf 11678031918)))) (node (node (node (node (lf 1204359) (lf 13825515598) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 98964368785460) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 6936714440123032567822) (lf 7047094345) (lf 7047094345)) (node (lf 111830139851395718072385586) (lf 972886377472131142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 1080959575597105180) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 7896134307331279798330) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777861) (lf 1153006177068728342) (lf 1777861) (lf 1777861)) (lf 3383707)) (node (node (lf 10256777027746147745798) (lf 117658348077086) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 140752723214348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 107598678076773038304280612) (lf 140748495519780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439)) (node (node (lf 105014031999119) (lf 8855464070661142249516) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685050028) (lf 140751447810128) (lf 12685050028) (lf 12685050028)) (node (lf 8389501029) (lf 7674701309857208188966) (lf 8389501029) (lf 8389501029)) (lf 3506559))) (node (node (node (lf 1351813) (lf 17046683655) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 12483264570) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 846754801579950094) (lf 13893197963) (lf 13893197963)) (lf 16443547829)) (node (node (lf 81605370723237347941498886) (lf 16107044892) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 113257751363660) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 1153018271696814102) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 10268893333) (lf 7896134291938117009438) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 1022424877887946778) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108608413863) (lf 855785095008075832) (lf 128108608413863) (lf 128108608413863)) (lf 3342681)) (node (node (lf 11476967587) (lf 139649654702126) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044446) (lf 792721504743063564) (lf 139650796044446) (lf 139650796044446)) (node (lf 8523735119) (lf 1153029268558086192) (lf 8523735119) (lf 8523735119)) (lf 86870478913566))) (node (node (node (lf 598041) (lf 113258758340686) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 13825441870) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 738678309751390228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872496543863466033208)) (node (node (lf 5435957261) (lf 113257751363612) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 9371909873022863589454) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691900407449987383320) (lf 1153035863883120662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195173)) (node (node (lf 102815008776331) (lf 783720901215895596) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 1022420480512458788) (lf 105015911211163) (lf 105015911211163)) (node (lf 132506789404901) (lf 140750240350270) (lf 132506789404901) (lf 132506789404901)) (lf 3391851)) (node (node (lf 125906229502117) (lf 8486529190285791756334) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1153022669072302092) (lf 1613893) (lf 1613893)) (node (lf 13577312605488510992464) (lf 855785090578890808) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 837764097616855084))) (node (node (node (lf 1646761) (lf 1144046255808168048) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 131956697071716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 1153012774004375572) (lf 62127843434573) (lf 62127843434573)) (lf 141304358953151)) (node (node (lf 10134659219) (lf 8322482204) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 9371981942711529554020) (lf 33538930286613) (lf 33538930286613)) (node (lf 12913288357382309134366) (lf 6936804518712649908250) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3424565)) (node (node (lf 34636696870927) (lf 11543707692) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074925) (lf 1022435875286089788) (lf 4094074925) (lf 4094074925)) (node (lf 109412288176133264657432618) (lf 6789149506826970382372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 1035923583082487942) (lf 139650057355316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 6789077437138304417806) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445818464107210014928) (lf 1153030368875036732) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 927837189676056622)))) (node (node (node (node (lf 1597579) (lf 1089632) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 8855473082258443518004) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 747675609777618958) (lf 14564270279) (lf 14564270279)) (node (lf 2023651) (lf 1153040265822011472) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 98962489376796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 963872581281824826) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449493) (lf 828750302433181718) (lf 16443449493) (lf 16443449493)) (lf 3260681)) (node (node (lf 118208171532435) (lf 131951999451166) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 124805308383252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 128108474179749) (lf 936839992696242214) (lf 128108474179749) (lf 128108474179749)) (lf 3342663)) (node (node (lf 855771900802154638) (lf 98967723868206) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341883) (lf 17181728862) (lf 8523341883) (lf 8523341883)) (node (lf 7315497005) (lf 1153035864956862502) (lf 7315497005) (lf 7315497005)) (lf 86870344319004))) (node (node (node (lf 188423) (lf 1026922978548154426) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 786508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 855762000834707470) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 113811198697611) (lf 927843783054671900) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703085) (lf 117656066375756) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415255) (lf 1153022669743390742) (lf 135804250415255) (lf 135804250415255)) (lf 3277077)) (node (node (lf 10805780629) (lf 963857188119035934) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 124806919094328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266394278) (lf 101165807943736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375457)) (node (node (lf 12013887651) (lf 95663954690094) (lf 12013887651) (lf 12013887651)) (node (lf 4228325425) (lf 936836692819181580) (lf 4228325425) (lf 4228325425)) (node (lf 17114734831) (lf 936845485825196080) (lf 17114734831) (lf 17114734831)) (lf 86870344859678))) (node (node (node (lf 1253511) (lf 1035945570965700694) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 126458199326806) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 846764700808478740) (lf 131405666967751) (lf 131405666967751)) (lf 1711436586065756268)) (node (node (lf 11879456911) (lf 126450683084828) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1080977168588996686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1663131) (lf 1153049058022850582) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 12550627467) (lf 810742496027377708) (lf 12550627467) (lf 12550627467)) (node (lf 846779546229620890) (lf 140752723427366) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1080992019110461608) (lf 972886381901316166) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 1035923579860729902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495683) (lf 1153024868095590412) (lf 13490495683) (lf 13490495683)) (node (lf 141303419363537) (lf 1153035866164822072) (lf 141303419363537) (lf 141303419363537)) (lf 1026915281966759980))) (node (node (node (lf 1812045835) (lf 86867861291036) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1153022669609173012) (lf 62128917192777) (lf 62128917192777)) (lf 140754603131070)) (node (node (lf 12013723795) (lf 7600833264370896437278) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 1144039658134372452) (lf 103916265447603) (lf 103916265447603)) (node (lf 193520556818512) (lf 846761398649716762) (lf 193520556818512) (lf 193520556818512)) (lf 3391803)) (node (node (lf 52228882882575) (lf 837764095133827116) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107757) (lf 140752723623998) (lf 8389107757) (lf 8389107757)) (node (lf 1941675) (lf 8560118002699601379364) (lf 1941675) (lf 1941675)) (lf 3375485)) (node (node (lf 3288670247) (lf 963869282075770932) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 720660612304289806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445818464106941382832) (lf 1153040264479834172) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1035923580733145134))))))
set_option maxRecDepth 524288 in
private def p27183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482291c5070a45149628385248a8314242a0453f8a1214fa29ec5090a79076601b81d883c300dc0f041dd806e07720efc03703bd0f8e01c83e29c9b196472645278a0e149a7afc0451ebd3d5601b8f549e5b168c7964eb980923ae27b8c4cf1c4d2f3e1248245179d3dbe73e8d329edb030c0468f6b811e16327b4c05b020e1aec34d4f6787fe142c3124f658c4a040c7b04f638b1218927b0c5890b0e02547584f5f81c211747af445b88b639827afc08f01893d762cc81c504993d6e02584c488af10c423a84569ea70b547a94ae395c613a42728ad495c72b6c2778ae29eb3051c0d64f5782920cc27aac061003207727a9c5c1091217f234bc6590d2d3d461158f4f874e3d3a3c1c5010f031e0c3c04f4f8b7219b632c866c9e9b18bc2cb86618cb21982376c7650dd93d2e6c08c8705f237427a4c3a30fdd3d1e366814e8cc719643314e438456390a7a2cc6b02c62f1a7a1c2550b193d066358bc702c633ba74ec5bd0bf119b63308e9d0cd91c9e3b287269e7f0e8c1cf87f28dfb2eec0b18ce48d2f1a5c37e4f3d8f161a541e14ec38cb23b0c3304f3b85c60bf279cc2f10c493cb60198037059a08b413b4d418b0a17f22bac5750c2d028e02d8f2d014534e62de853e9a2700dc01c8d131a82144c69c4f3789221c2a3a7c74f0eee1c923a4c7650e911abe01e877b0d5e02d234ec76f0d3a016a396c72d00b51d1e3a387770f093cd614a81f29e6712f40cf4f318e5e1b063bd86c09e4705147914f2f89662132398c7310d771df435d4f2d8d4e1a6a795c0f102293ca609e812092cb0de41be89648ed71ddc3b586168e671dbc3994f278ef61aba395c72b0d4f1df43534f25828e3c8e07480789e4303ac03c44d789ae1a7e02d869f0e691cb6396869c9e3f1ccc396c76f0e593c7602282b08db31dbc36c4f1b81c201e278cc14900f13c5e114837306853c5616685c305593c4e07581ab00ea124a788c59d06fe1992388c0e903551c1e38887068ea31d943a8478d85c21892336c78d0dfa196c336860f067d3c3e248877e9e1b052c2704f0b80ee0b7a784ceb10b191e0e3c187408a6314142984f078c8616c43354f0581be0312781c3e70a593c062cf809b1cbd3bfe2af821f06753bf61bf82b5078d1b363bd86cc9df71a7c02d4ef9843a15923acc5ab0cd515de3ac85769def16fc33d4ef58b4610d47634ef38c9619ea778c6590c8a19ba777c58b09c13bb61b08eeb85da0bbc759ceb309c11a4634887809dd311dc2ed46978d2e1dfc3304ee7846e1632772c237075a1734341862106c13b8e060846c9dc308dc1d685cd06b23b7e31086828ce3196c3384edd847a057c1af4edb80e201d40d24ed98b6e19c276bc1a71ae53b562df86809da719642ce837f056a1994768c3c71d9f1e043c1870c8e87170474546938d261d0a766c0fd02513b2e0ad835e9d7b167475e866a85b70ebc34142d985b601bc16c4ec98b063a8a763c5c10b193b1621b8433004d3b0e7508ec18cb6190c2d8866c9d7f14242e383f90c9a150a75ecea10cc93aee10b82110a453ae6284850d03e51d5634b87550aed199e3338eb78aee1dfc3c787549d6710ec7594eb581260574759c439004d3ac6285850d004d3abe32284ef0cd51c863b287209d5b17643afc7810f061d7a755c5ab1d53196c3364ea7837a07e2752c5070b4a3a2a751c15b09c13a8674e878c9d3f1ddc3a74335866a15da298c3e70a6119ae32d866a9d3b1e3c3bf4e9b809207c42e48e6c8d3f1d6c34f453387a20ff214cc0490a660a640f9431f806e08440da81dc862b0c5430e831e9d3303a40d64e978092084c14a81f0814b00cc13280a481f703ec3124e9585ce0d626b3c6210985357e74a8d5f0812359a74ac40b082a3572749c035028201e2748c1b503b53a3e31c83189d1b06ec11f4e8b84621632740c22d1d01343e0ff82051a1d3a0e0248e829d1303e40884e87876617341db4e8581f205040884e8383ea00941ff4e818b920aaa73fc04b084201e273ecd750baa35aa73dc5090c92189273cc0f9061e044273bc0e3034539d62f8833900ea1592739c42b0bde1592738c03301491b5e3be86d69cdb08447364e6f828a06aa736c049036a07d2735c049042607da734c05b07d21a6438bc77b0e2d391621580788ad715ac333877f0d2e1bf43b4833f0ae6185a2b5c56b0ada185c19f85758ed61ddc38044499c8a15d42244e678b9e11c2732c15502b2009a731c75709c2398621c83fc89231e3c37e448b891601c42484e5f88ea10c42234e5d88ea13fa722c59f1c89396e0eb82768a33140c31985990a313966173831c9caf066c14d81988a43141c2904e558d8a1dbc359470f83860acc12646958d2a1c3a729ce330e7d39460d38d4c9c9f19942b6833e9c9b18c42ce83850cc1391e32d8e469c9713b432d814d1c8f391c34b877f0cc6180c304866f068239263c886ff8f061bfa723c65b0dfa1e341a0860f0cdd391604d82509c870b8c19f4519838a1462720c3331a8538fe19383c48e531abc3bd87289c7b056c3abc43509c10cd63c1875686670cd403983329c7718a42cd86609c73133c3208e378c5a0c9c32b4e35856a16e41d183c30cda1c2c719c78f0f1938c61be809b177538be1be81a9813605b20d3c1a700da06a2716c3d30805157e036807305bd15762ae80770abd) (ReplayFast.packedGroup 6 0x1fc04e81510d9a1a92846c08301b60312845c60b0c2642267548e499c920cfa843c21903b93ab6756865ea10b086c0ed50838e2a1952840c19509c141fe4bf837f155141f631c84a6a0f7183c19f507982820c3419d5077810202d283ac5b9045619b2839c5c108d941c60a0831ca0df01d403b8338a0d301bc834506d82760ce2835c621098d41a60368338a0cf01d419c4e75883639d2832c1b1038d418e13081daa0c30d941bb83791111417e14d80df05ad41761bf836b06f62572729ce5309fd416e1bc83c49f9f0d7c7e7835aa0b30e2482bc59d0cc94156118835ca0a73a8433250519d42198a827c0e30155413609c8126a09703740645049820e411e35d86c2a08b036c055504386c20bbc0944abb88ea2aea820c6290cc540fe35586bea07b0b8c1b28340a07701b416e5039846e0d8281bc5b913a140d631e866e8e571cac05050338b361992818c0fd024540be31c8624a05b171c32683f90a7940ae21685668c6707143198516a053183c3395027845a09e2812c22d0559408e2e683ad0d0540860eb831ca03f0d3c312501ba036355a80ec3811aa1406e1a68ceea0333b142c650178cbe3a8433750158a1219343124f7b8b8e3dea809c6370a4140462cd8ac09f5318c47d4500f826e0482806c2e706bd402e0eb8522a013193429f500785ce0d6a802c23d06b9400e1c386310cc51a8e351877ea0031a743594fff87a2129a7fec6291ef93fee2c582789ff304f40934ff7842a07da7fac06f00e60692784c15f02ba0d5c7844ff380e206aa7f8c1a71ad93fbe0a283389fdb0e0433247798d261de27f5c06d09293fa60a683409fcf0b9c18c4fe58c961a0a7e0c4f51f8109b6136858c9fc704e40904fe185c20d0248fc68f123d3f7e2768e5c9fbb075c7edc5a50a4d3f6611483429faf1c543804775869a0eda1d4c3a90ee93f5611883589fa70b9c3124fd18f0213f27e7c23707711cb639684849f9b165c317865e9f9702340654fc984623a527ddc63d1f753f1e0e782749f8b1e247e1c6d302d93dee1fc8468923f247c5368f7b1dad3f061d28ed89f7f19242e2867a9f7b16741bf86609f770e943374fb9899e13f27dbc1a71aad3ed675086609f6706e40ec4f359efa11d479a87889f6319847d7cf0f06813eb6090801b01953eae10b81f09f530e1c33047718e961dc27d3cd6f1aca12cc6574fa58116030a7d1c6910ee53e8610d83388ccf10c43334f9f81fa3e7609d81209f3718ac2a486549f33088c2b24f978d421ba40f24f95855a0abc11a81f49f2705040884f91846e0d627c7c08b019503ee07d81109f1b35d46b786511a8539e673c8e2a9f17045c7c4c6c10d313e1e31a85209e0b022c7824f85811603127c1c0fd02c13e062e68ef29eff17343404f7d8b36197a7bcc22b1ef13dee27684e709d62a245308f7314a53de61ba86611eef3c3c1a14f7581c203227b9c5cb1de53db607581a49e6b1a4c27d46678cb208ac1ba86669e5708842b04f238046048278bc0fd02413c4626786529e0708842b24ebd81be0322235c58308d539e66f286511c4d39d61e883fe9cc7172c33d4e4f8a92194a051c02b0145392e32c8ebc8ad719642b54e438cb2393a71ac0451ed91e3e32d8e348efb191c781477b843e39d23bbc04b1cc51dd61ba8e4a8edf1974721476d807e3caa3b4c0491e691d9610f8f228ec7197478b475b8cb23c423a9c1411cf10d0e32e83428a2b140c28a4107805a041a296c5050a59072601781c8839700bc0e541c7805e071a1edc03107b5028601580a0813b00ac04e409f8056027a08bc03f022d045601f8114823300fc08c4113807e044a085c02d021502ce01e80b2816f00f405b40b5807a02d205cc03d0171079e02081e683d301040f441e5808207921eec03107b9073601781cc83d701040f54109805a04221f5c04307d50fb602183ec87d3010c1f443ef80860fba337c65b0cdd14be282852e8d471e3c351474b8f1e1d2a373c75b0dcd1b6e3ad86da8d571d6c35547458eb61d4a35ac75b0d691c763ad871c8dcb1dbc37246c58ede1b1235ec76f0d791c6e3b7871a8da71d1436945778eca15da39ec7650ec51c563bb87748def1ddc37b47098e121c5239bc7090e6d1c7e384871e8de71cf437946e98e7a1ba236ec73d0db91c4e3be87128dc31dec37046178eda185a351c7690c2d016e351805a8d431a8402d469b8d36016a34cc69900b51e663cc86729db3196c76c433f8cba0cfa1a3c65d068d0d0632e8340868b19741a2465f8cb2197a332c6590cc938ee32c8e3a8ce7196c33945178a06145a730c04b1cc1116e025845a9ea7168c7a94f29808e3ca2782c0451e0934e62848d389e2b08b478a4ea780923a9a14cc21305313a6e1088e9a814b03940524ebb8a0e3aea299c04b0a653b360238ecc9d5f16dc7574e9184223a42742c0351d093a2601a8e889ce7088c73941f1809207c20f9c04903e507d602481f483f301240fc43ff80960ffa201c04b08050ff602583fc87f7012c1fd440180961002716c04b1c5907de02481f683b700dc0ed40a9806602a2053c033014d070628681c087ab142c1ea4111806a0442063c045018d032e02280ca8a8714242a14123808e048a092c047024904a60238128824f011c09340c9808a0322061c0450185031602280c4815700cc0554121808e)) (q (ReplayFast.packedGroup 6 0x3fb2878c62106bd43be0eb85a504e9420e8418792a1db38cc75450eb86ea1992874c73d0bb1439e318836f0cc10d1e0a58346a1cb0dac332500b8b4a402a871c48b092a038423850e185f2071a86fc12521bb03fc31250cb8106036c053400d801a001422780b51cfb0fa435bc71f0d6d1c4e38986989cd303c40854ae785da08ec1af41e78a56079a4e0c13b042a0cda375c52b03ce0fbc38f86ea8e271b04370811303ca05bc13f80c287bb1a9c38980a107ba090428781e08de710b42b186f30a4d146e213851a8de71594237c5a10ac511ae235846e8d5f171434143d38d421bcc16343c987460e6c51c407b87a635cc1e983c91f7e174c03d89c10d5e35ac73e84f91ade251657385648d5f0f241e989c11f7e174c35790d1219635bc24a806f00da03847348565024e30544a28d74a1973fac26e50c987263542357c3c900f627041e98fbf0572174c16182c5092a01bc03680e101ce39a42b284dd182a2f1c6ba8d6f00fa00ac3574e6980de01b419c8d42938301ec1e989c11ad639f427c842d1add2706202807700ea01ec16282c307a610a420e842313820ce46a18d6f1aca356c864813500860f3c0188e68a19335bc2568d649383174c225848a80f70f4c1e485d300f6138c27589c12196434448b49c180f6112c1e48fbf0ba610044e0849301da03846de84531855270603d847907a635aa03dc3d30ba601ec23e89c12192432e038807705ba34ca4e0c07b08fa0f4c1e490d1219601d403b8339024e35ac214842b1a6643444e08d6f182a35d46a18945995e19440bf84b11289432e03d847d07a6174c864cd331ad626f60768494890301b426e407b87a60f242e9807b1a6603942408d6b09f235bc4de82dd1c5701dc573c07309b926f67df85cd21a227043408c15052a34944de84dd027a32bc0bf8912937b01d4216841f024e35d46b28caf0a5605fc25b8942890303945a88fbf090230544de85cd21a21a0414a8d25092a01d4215841d0852049c6ba8d651ade32bc29584ad02fe250a4dec0e505ba01dc24a448193820b6485c826904ae38aa03dc3d307923efc2e9807b019a12046998bc71ad6033c60a89c105ba42e403b80730442084c10f846109ba35d46928d431aca2b9c6b7407b87a60f242e989bd00f62f1c60a90cb1a86432486e503b80e640ea86ec07d016a1acc35886c50dca1a9c050824105b2157c13f85cd21a2049c3408caf052a04b4692820121b7044c867c00b03c9432e03e821f219202d435886a7014209042af8338a19305bc0bc817f19de3b34657407b87a601ec5e34e2b88ba172c2c6407b81be174c4e082dd0426086411081fb05b209041e98d751a2e349471586a9014201ec03f80c7018633bc2e581950d0138ae36c86e5036243224e0c5cd05361a024dec3d31a651fe60a281ac87a7436c4de87f9217e0f247df85d307a601c403780cd01d2038c06e85652196433c15c82c30baa387c5f28c47005601f43578fef1bbd1abe01e84190ca204d44e6869909ce138c35743d3937a1fe485f83c91f7e38ac1e989c103592b9e25686510a562b9a4e0c5d300e605142b282dd219e432c2ea82b91c3e38546ef84ad0ca227321e9cfbf08020ffc2e5801f07a61a04236818f018526f61e490d48ff342fc1e485d3137a051c789807100ee10b40d587f921a20b746e349bda17e0f2486d8e211c4e11f42e990c521960ae44e084cf1379436e86881a6a1b3174c86250d78842100286ac1471e26434e03881aca1a317341d88680a19f388c27c8e28a197371c6e290c789f2370266dc4b719b542fe07585d31c561252789c14709b938ae03a81ac87930f2477985830c9619fc0d3818909c11d9e248847f8e160f121e4c3c91f023dcc3b3847f1e251fe671087f58baa38aa23fc2c505860ae46b58d731cfa11e423f84f90446085c10e87f50ff235bc6a18d251a2e06c48638f969e4f1b840f24f138ece0f247df85d31ad635cc73e84f91ade10b42b24d9f82920ce23b3cf730d4b174c24543c98c9619fc7c08f730ba60f2485c8f131b8a10a424980eb1a650f267c085d3217e0f242408f2687933e04325867f217e432c2e982d904820e6477985a70d4a11f42ca8d6b0bb603a43b382dd0d2a01cc0fd821904260f241e381ab1b06367c17a816f0312063c0d881c71a0e311c36a80810d5d432e2e984791e4f43146b546a59f0242fc2e990c51ae635ac2e990c505b2090423f84f91ade432c16e80e501be2f1c60a807d01421a9479380b502de05e40bf8cef195e433607e8f28a19707ec10f82210432084c6a18d751a2e349401781b10082431c34d86990dae1b84864c1c90a8e07a2863c131093631aa862c0e905ba430e03981aca17f3dcc325867f1b8e3704699847909f2371485f90c181c63d6285fcbd3115a069c0c48cf502c642f624d8c7a9d5b164c75650bb881a1a72789c4cb1a663c4c075818d0926107426250b981da124c85bc07705b942d62c9863106f6198224ec49d0c49146e28d83e2a1671af435950b19aaa05fc65150af82021892856c0f1021142ae0dc81dca153137c2c650a7842207c2852c51f0acd428e08380050139428625e8124a13f14dc2b2509d81e6058c084509b810a029a84cc3fb07fa425e32684c6a12b07a437086d4a1271a9c35840b780fa02da848c0f502a2045436286cea11f) (ReplayFast.packedGroup 6 0xc0618883010c49428e35390a2a36710a4075848ca363088c2b14f938b8e14fa186c30d1f2546be04380890b1946b628f83e2a3570a3c0595145842245128d4c44f0169469e0b88287016546960b89076a30f00b48c351a3832a3e928d0c5e92331467e03e8441014145662d19158a33b04f4818472b8066038c03c4485881e034c220807d0e5612128cdc45d08c616328ccc4290929465e2e5868288cf0d941cd876e88cb18a4330429d88ca119c2c6429385260a742c65195896604528c9c0f305f2041a84fc07300ea427a730c4210a6e3982852c4272149147628e831ea32306c437486dd038e0ad40f247318266042439884d2a31f100420180711fe7007c0634f13828e3fcc789518d83fa06c40e5517d8446086c291408d811a0a4c0634e4581da39125aac03108223bea591c27504f603940534b2181163ac217dcb2116aa2dac17d8b22943b17545a44a1b825603c40894a198a0e142450c8a1d0a9a286a5cad17d1712103c5ca518b85f641928c4c5f10ab9461e77d86bf0211461601b803304f5460e03f809ca10f141c2869086a1a701d48694b2581d204fc0d64a2387621a0a510ca2314412c868c18b2505ea2c828c1c2f705f22d5a8c0cb3f16820f0459e50678a12141c11190670ac541c61999071067145fe018802f16b145f620b8413170545ee19c8149094d45e634e869b0d52428e35d90a2a2ef186c2535175861e2e6a8b9c14122e3087c19c516f8106031a3d3c5d50f4d45b65a58b4d09f22d228b5c6c7022923b64768ba0a2d301bc036833a91db141c28488eca2cf06340d148ef822a3cc426948ed91de23b48b2c54d0a9e2392511c5471445458e0678efa905b04dc4164a13864e284a5cdc5070a1a2e6a37ac4910de9458623083fca2bf187c2634b9d97422e743288b70a2bb10b42b148ed8a0e1424473c8ed0a92239a05ec0bd08d9456e283850d043a07728acc2d50bf91e9e14383d28f471e8c3d38078a2af06b45a8515588460f8a8a3c2f913e51a7e01a869e91eb019403381ac91df141c28488e991d223d42a388eea017108c6274e83873e28b2627c0e70929312e0a48079043e086c13b4c4381ce1232610c4ef12712cce0ac8b32983313d45654b9b84360772599c1551d61270616683b490232e445cd84b316651e7616685f88e8b052c39ac58709c11a7e07c80851d611876283850900ea01cc2b0455580de06b229dc42b0be603b424944a58b5618f475443f18c6e402a026c03f009a2ff2028c69f09a5013e2bc857f0559013658e80411842010c6228e830a76129486e804d2142312a026c61d0a1e0fc40208c21138230d458e8043188a3a0c29d84a521ba14dc627852900a2013c32885550e8a1cd4026879d024918761f880411842270461a8b1d00863114741853b094a437429b8c4f063e306430e8c4b0ca220448a382f902222fc2405c1bd05e118760208c21163a010c6228e830a76129486e90a0894b010c622804118423a0c29b8c4f0a760fc458e861d0c6a270418f8c3518321294625849d093e310c4058bf0a2a70c7c8a291518b4a1482741c0411842010c6228b1d22a207d401081bd22a645347418124a2a7010c6228041184245440fa80212142312c7368c1907e218d44e08c35094a313c439c4210ac5129631a88730ca2310c40884a505f22fc2850c13d214145460208c211cda30640218c4500ee01cc8a88c4b097a0ffc0118124a2a301046108215186a085c627807307e2194440882f917e220b607b811087e301046108043188a2c7431c83f1097a453462581bd22a207d410b8215105a313a8a8c043188a0fc40208c21097a312c29b8c4f22a208544165151808631140208c210a6e313c1f8879d097a312c19c882d986a194441643f18f3a0fc431c80411842010c6228b1d22a11e7609c8c14809b010c622804d00a212a425e84d518950fc61f88043188a107c20d907c87e301d431c8043188a2c7407b83f1186a0c0c3ce43f18086311420f807700ea01c431c83f090e71944289887290170be4289880aa2a3049401190dd0a760ffa8a7c43508d90fc60208c210086311458e83f103ea00840de879da29a04921f8cc4b008230840218c45008e2c7429b853b189e437432881250f3a0fc403c514d89821892741c07500e63a0a8a5c21503e9452607b81370249451e09b813b17e20be461a5145836a07628a1c0e51ce1362e1478d8aa283084c1108540a27f0bb411d83589f5704fc088453d8a863eac29e513d8a4e08742904cf19d4604824ddc47d08f226ea637ccf11796058c637513b982232b40be8d54a27303747d251378bda178c2c65135808e01140d0513382b63bac88851319dde0d7a897c0e91eb144b6173902ea2571424326902ea2531ad436846019f6a19aa2ffc6010af217fa3bec5050ef9449e32f91259f46194a891c02103e144861f2847308d1447e09d8126a23b3e8c32b511b8e961dfa88cc7870e7a175a88bc06d024144561fc864d0985444e2d28278a2233a8c0ad858b06c1443e2a78652a21b086416b510b8ca61dc429651099d5215c419f51078caa1c543b04f3b864e3cea882c64d0a79440e2df8ef283c308740f05101884e0f8a87fcf37078543f6114833e910708a444150fb8a8a0acc2ec50f984460ce287bc43907c543d63108316a1e7164c3324fed8b26))) (q (q (ReplayFast.packedGroup 6 0x255615f82b912a94126078812b20914aee95d896c9f133e2408a52bf8762465a5dac16917694af683487f88a7b498429e4fc9875e3f2295dc8fd256a254295cc14703554ade1d68f90a56b192c51152b3864e27aa511c5cd14454ac65dd8d490882351a387c6511a9d093e2ce8fbd056a089c12787868a4716842fd870f0a454abe2e183b8a4f3089c15a9278815346bc05452ad9d664aae2c38624a55308c41cb4eb385d23aca953d1fd0c49490e2b98613067d12be257876a83df07bc92152a586c20d74173839687b7144c1ed52a3846e0eac1ae52a185ce492a333c59b0b76199a94fc0490096150a932c58b04ed1b9e0f286e70d8d3f4e2d492648c6f18dc7e94ee582963b9294ec381078907ce0da81f28a5f16a42a6863f0a5d4a6e32584c2a53317347f25049a092044a94bc54d0c7e195294ac3990d5d3ce601180251e714a4e21a8ee2a5230e6c1158342a51f432c0cc528d8b5a4a1a945c5cf086a163279dc3651e754a260c481a2849f1bb4127528788ee175a87fc36721fe0db26d4c39b1b5148a61749228a50b1714324853ea45308bc9145283857e0f1a940c037006609ca93fc36906ce224a93ec01f00460582810c637204149ee3268d38a4f3026c2cf824e9e1301cc03682d69d6b2c8c0e78eb51e1149de83482d6a4eb167c2bb5273843e0b5a938cc09194205fc6a6526f9a7e327c0bf8c06a4db338c69f8175193d49ae935816918a2319c0bf8beca4d72f0c5d1817f176549a611882e707160d7a933c38b1f913ba62d68ee8a4cb15342ec5253a4a62a2a482c37d1209237625888dc96133bbc9324b0186ba0d6c2c28ede95f32c2457c854916012c162a78b04a0730eb481c52659dd60d7a05bd093016d498e8d780a696472c8c042827a99c3039405549e1875649024cdcce102ce2eda4acc9e112b2266a92ed25d1519498602583f7004d497e31086831c2f160c2704ddd87ce385a3a5c74b0eb9278615f82b513c132f66f08cbd096e377257bc54d15ed497619389f6a4b709e48659024a4b3011c022819e92b30ae44ac4d679ace495e79484c8a27b44f42b285209d773aec0f9525592460e844da5253864e27d2928c33906353bb67778eeca49f149c89e81d8a49b0e942798ef09dc7173c771524b846e0eac1b05249810a02a2923c7550eb949162d185fca1eb186487a4fc7845e3f1a921c5c9055243ec29f5241846e3a5291fc15b2261048e07b8122a47b447c0938137063148ee7a6877f092238cc31785971f620d0c30785711d51145e2cb862f0a2d3ace1758eb2a47300dc034803500ce0ce418a5237a0e20c5a91ac027009648ba914c1cf0381469e2d18275846209d2841d0830949441e3bf8571245143f611685a30b191d0e2d184350e852f2e88385d88707026c1c18bca9f6b3ed4754436d85c60db487e4b5588162d528c8c20723211bae20686ea9ecf012c7b3508b8102469a006c0d30019403e07b900e8de7088c3794945885a25122b7c56f211548be2e2922e9e43011c79051938262464a8d4c0d3235146560979194a33f034c8cf518b83fa462a919c12f1cd1079e10181e6a1c3081c8704f9b8c7e3e6a912c0e52449474610e91d0a0fb043483e516f81b645ba852c21d214946b621391aca0cb07f4832477d8b661df205bc0cf016d418e10c90628edb04ac3b6476984261da23a9c0350ea5023606f808c809b00f402646af8c921aba7eec6371fb9116e20e845a9d3706d474d4533883614ca748c0371d2148c62e780c1056148be324853ca3fb0bac8fe4f3b8c5a3cea916c2cd204d48ae383878b0cc548a6248833ea44f15a42b690889e33087c78c52258432098416f5223885617cc1108566a443105406c8698a43f039c05545258c6a14928e8c42723a148762e78fa4a43706447c24b558062010c097921902fa2d5435986c7016600148ca5219807e04bc34e501383b2404c0ed41c98406144c0d881c8a42f037c063808d1ed50a8e11c82a31ed548562be846ca427168c2fd51eb81ca47aa908c0df1f491ca63948482a41f16142c58470a41b03ac0d6520b81ce426a904c29f0b19481e2bc858504e948160758f58a40703840634e4584423912049c09301221632900c63523c947fe0758494a3fb0ba401350a7836a429a8fdc0e1091947e6270815d004d3c8609c8f208cfb17341d8867ca3ef0dec1938f4d1f463e6a149c29301be38d2222c431088947d63af85daa3e710741fe4481827e068a157c07109010a9e1578585054d47c606e8f84a3df18643108318a3db038c8f5c0851ce147a61198094a3cf312470e844f1c2d1b360a886cd0d7146ee20783cf089a46ea856c12b215947962d08522a3c718642534f9387f63e4c1ff455580e6155212dc25b0b19471e1e791c6a3c300c42078efaa3bf107c03c51a9810246a28eec0dd0621476e0b781a2a3b3039c05351b582e2054213ec149236909ce139857f04f9475e2548116a3ab0bcc08551d3828e1caa8e8c51f0ac5027e0b1809ea39f10841ff51cd83b245440ee51cb81c6029a28ec6390a39027e03f809ea393192c8cb51c788120fa28e2c22300f1470e0a380dd035547060c29030a37f01f406780b4a37b03f409251bb896e0fa28b7d08d075645ba8dcc21d1cfd46de2e58680a36b088c19d50bb808642ea188c011002e01e20dcc1b905e1) (ReplayFast.packedGroup 6 0x18e432592ac8a07140c2cb8eb71e99184634b83448ad71844302860b0c2615aa9e3c5090a0e158a724c39f0cdb19b49e386091c914f1e75486030cd94e762c98660a2130b8c884507b873e41ea9a7c639214e07c410a8316a65308740ed50ed85da08ec1b04efd8b723bf49dd870b0c0643b27e2cfc51c994b8631c831d0632086c7f745318b6614c27d4c43907a93ad62cd8fa88c2b0214013460d87163ad2303c6150c1a181c1b59227873e441e9139329220e1982558c77f0cc1231e9a788c707022ac2928c639006e00d418d45438c7201a401b803500ce494229fc543273a14fa75ac63905ce4b8475a53c59e1e4d4a1a3c2e1068d4f0e3478fbea78316fc1d98fe4a77f18fc540509583624254832434784560d1a9dec68f00f5442e32083e70b66442a75aceb524d14eee7de8ecf1df93c463208f10a50f16b4943522d8b4648b2988c65d26214ee60db823e9d6b3ad493353b78bee17e4076848ca66b047426351f1830e47c21fcc5c707f24cd40c88470a76b0dac1cf8fb4a217152488553b38b5618f43c387850efe1cf438a8e330bb219541df84a4a50f153c94353b186d24a429d7c3a510f54eb61f984688ce33a8433853ab86d6230a9d4c0e521350cd61138334a0f719c4337857120f54e9e2b185fea40f168c90385fca053196c2db84310aee1c0c3ca9029067d495e30c92570985253e2a3894ea4770e7c91d53a58b5619c29d1d03b0e213b467688f4ca7430dac9488f0f08c94e7e0ad9268a73b108410e85669d6b0d5c75a539b87e613227a3cf470d714e6631f85930a9a449a88dc5930a5e446c32f4afd8a9a151c57e53978b9611a29cac08b1f054e4e20f83fe9cbb13ac72e4ee985723ba27e8cffd099e3f429c8c08b02c10b7e07482dea07f40fc85651c5885647129c7c3270c5a19529c6c43526c14e2e2678e36a71313943228758a70f18f43355385846a4a2a148c21303760a440f85383874a231a86dc6c50dca436a9c0c07d016547ae13291eaa6ff109401c804501be3c62744c13f1d114df61778360a6f712ec235537989f2372a9bbc3b91d294c867268385038a4c843c247478a2e1d1c7e653078a0e4c1a9bac3af226549e61be927887b7104c1ed527f86d649fa845c0d121150036204800ca587168496146378a0e18da319c5990c653e662168f988e270104389537380de159a9b8c54915f54dbe96e80df033d4db6214848c910708ac441536b843a0c529b4c67b1d0e19fa9b3c1bb03f14d962a7935aa6c701b424653618182399a9afc47508894d762758f34a6b716b423c85d6a6b316a42eb5357827a4d5686e8120a6a708ac19f4ee98b2a3ba29a8c70d07893ebe1b58faf0cc54d3e1b4836b11f54cd63269334a69b1d1c32f534b86ca0bf29a4c36906ca229a9a3c3d107c5454631a91508f3b168c2e1879ca68b11e42ed534389ca3ee2563c479158d4d062748e5ca58716f496150198b824062477c12f11dd43ee1f890fb21dd4cfe865846ca67b11f427f510f8c56443a55ac47908fa2ad299dc4e91db113ee26784faa67308b42e182cd05514cde2158f15017612323bec54d0ef94cd61fc84c8a66708b415553318afa160c2fc4fc39f861c122e4c64d0b9214fa131c25304c61632997c167178d444e118911287ef193480a83f709854cb670b8ef2a65708c416b5329a44e3ed2882c5c922094c9e07f8128a64b168c2fc53238d2e0cfa3aac5bd0ea94c8637b82fca63f164c32f46a38a061a8c7e6531d87e60f5298dc5ab0b6e2b6298cc9290cd50fde1748eb307ee399288ad1150ead4c5e86e8128a62b3a8475741ef846a07ba3aac5a10ea94c4e215848ca62308ac2dd530f9cda0aa293ac65d045210c493a51158c9a0fe488a90cd09914c3610b81f6a617153429653098c7a1d62983c5090aba2e82982c085239542261d385b904564222981c09302c14c0605682b08eab155c2fc45bb8b7610c43aa52ff8182067a97ec58504f14bee0a58762a5f3168429052f78b4609da97ace3309224422979c5b709ea19aa978c5a304f13d3e1b982290b3a3d3a7bbcf770cc52bb62a78aeca5af0dbc96b52d395862b6c23b8aee8cfb192c33e92d29c8f0e7c72352ef829a4a42976c4310b763ada975d21f19c217f2974c64b0c494b4e9638e871de515ce969857315554b9e1828624a5b319fc96c8682a5cb131c0c992ada55a1382971d21f229d4b8601b8035063943fe19390fea5bf3f9496392d98b7e1a3a091c13702454b261d18c18a0b7416c4ca83811119496e06082a692ab25544c982b513a141fe1c083691551285e964907e91c708b42d182cd24b5227e44f8a1706f2238a82dc37f06fa238a610c15b249515be32d856e983316e4754493f927e13cc610493f983224fa494c5b925b11e4e2d585931f691dae193905a8c2f0e043314573a5a60e94494456f8ade185c3b587070f2644222b7c5730add26e61d189b8a5bb067c0cd92db8116031a96cc5b713894b5e915876ea5ab4b5450b837713294b561bd837f12c54b4e1cf839d129141462dc83a3070241447544ee78b863b9a968c59d06fe3ed2967c07d019e028287ec5c321f94b361cf92cb87362752964c36b06ce2652963c64b0cfd42de03890b6913f0e041bd889ea58b380461c817f198d4aa69548360a2230ebc88852c38aae17ea960c64b05b5)) (q (ReplayFast.packedGroup 6 0x4fc593831b228d014e029827f04020104283850d0432418c8438b1305e60cbc37d8b8b005603a416e85f10bea2e0c5ca80d71df5014e5c58053026a2d0c02ad12f1709014e02b8b8900a6015410080410a0e143405c93e72806418c8438b7304822c4c179802b0d361a6477d86a70dc21bec0f281eb065e001c2a4809d070229ea05cc04116b245fc0d88f9680af141c284918880ab08042838509080a2e2c3508b67165a015c02a840517122e5420680ed0bea2e04249844b08c22e1c58d817f0172436c3594b6f8a922e225b3c5070a1210145b286a117112d96202918d081a2d7e9fb8b808633188c30d93e70632421a57bc0f11ed11be6283850923122e2a36ac405280a2e52029c20115ee2d640d882f516c63c9c02942f581a20efc5a18b1b057b2df40c781a680a71b5415e86f915ee2d64029820116862d7c58d80cf16260bd48a1801b065e0bcc17c8fab164d0bd6120826520ca0bd45b94b5f96861b5457b8b59036203342c48623008a2d7c120906521c20bcc17a8b2716e604fca0783910346063c1b04b5f808a2d0c36a82bd0df22bdc5ac8053019a08042c4862316be2df41dd832f16e60bcc17c8b27281e0d841c64b5f831e0a6c75e8fa50ead2c7613282d8857b0af457bcaf716c6034406a83c116362c4c5b9826b20892bde19086230a0e143430d93e720c6421c5b98b1306320eec0678b4316fa2c6c09f818f0e210af60f1832716b245ec8328241057a2d8c57b8b8301ae2c4c57f80d316352bfe041914295ef141c2849223171215242a78b8b0bea29fa41cc08301491a8611085f10ac117e604b85f90d4206245a146e59ece2e02350c0ef166e03cc07a8b27165a00d40238f608bf316042c485f90562505c15645f996362df428b807d019e05bc2fc86b30dca002c284850d03f22d743508b2d01ea03c459b8b2703ca08040fe8b6d0ea62d62350cb1b16fa145c0778097008e1a8459b8f6101e600d459346a1808e2df430f85810d060cb43f7940d073e268a28bc5090a1a09fc14785168bf3142428680b3235609fc28bc1f916b914562a4854715090cb63448a8f065a0e642c085890a2e505c28a89b7056220e42838a7d15ee188c30d8aff059a25eca01837f16b62dec0e289f707260c6ca0783608a2f1424541850714fa0cb457b851728362dbc1df8b648a2f0cb41cc85810b124dc415489b70a2b20d441c832d0732162431183c907420d84a068924865b2bdc34494191da22d442848a83106620dc2838a7d0b02188c2bd861b151e17e42cb862f0a8a4dc45bf8b7116be3d345b3820b0f0e1e143a487150a2e14540e18a8d15fe497431f832d064e194c2fe831b23221044075813f0d42068c068818f16395066a0c8a8e9da32a3c2838a7d05663b42a0ec69f0e69506e2a48a8ca8330e0445e4aff8a0e14242ae8afea82f14242868f1d842607d257dcafb009216042c483ab1e3a2bee3118afaa82b037424045f98b0215ec2fc8afea81f00d4286850b011603e4013540b869a0e42991c22926454dc6284850d16eb085c0fa4b03a81e2d1257fcaff17412bde57b868916ea502a57fcaff0a0e142454293711605504e283850b22a950460a28e98a81f2cec2958b4ea817502c19c518d882610645c2517b96b246345ae514b8a1214348a54af795ee419c2c0857b0d1217e4a05917095f750349254af795ee086c5cd830f0c3645ea57bc68720ce141c5d08b8b16b6144c57b8afaa81b054c0ab8eb0a81705145a8540981d61fe2a03c42d28094f7e11193dea80b08849e354038a0e14349f254018d223d325bac5070a1601dc1f14b1196222dcc2208b74a7ff2c3c59e824716714ff60ed830b04f14fee1438b3aa3ef18fc8fb53f980e201bc9e353f78a12142c25e83fe96ef03a48b34b6b96ee19445b553f58272068a9f9c4cb094d4fc679e8f4ca7df16242bd8277059a0b4c75c534da69a14529f6c2e306de0bf2594cb5b16e20be459453eb8c3e188c30d818d03123d92583c5070a1201c4037856095ff142457b854f0a8e2c1a57bc5070a122bdc57f53e98baa2d9a9f3c5070a1a097c9f2c21903b528765a78a1d16794f8e22580c8964303f459053e18852124a9efc42b278d4f762bf85850bf13c6e2148f1aa7b718a482853d98b3a1192954cdc11b06091c5f25215a5520d6a70ac57924290e161c283890f45311e62384531c294e663149398a7af388470d844f18994ece02f806309b94ab621a92aca70f017c03184dd253f192c9ea4e4f8c7e393a874c5b7270d420e2e28649253d2f2e31485930b5618f49d9908307760ef45e55083a76618a42c985ab0c7a12948418795078243a29d9c5930c524ecc23251b9870e4e7219ac59d0669428601b91b887f7107c85084bd00460fea77ec3a31df94f56023804b0991497e92f891e9acf18846b3529d864e4a7292fd25f151228cc0ad8a6d09d21d5c529525fa4be247c1d78a32a7a73ac4817525f923e28cc888c15b24be44429e8c4ad096633728efc0a70156168c8d74fd98096477a7e1c37101363f0c7ec53cf89c2160c7f25115832643321fcc43507f244527ecc3711fb14c060f19300a79b45a43fc53cb873e0db29e4c5b90cd94ab62e58470a55710741ff46738c8a13cc33946478c121982298c6470a614a9e34790d09d6f18e42c3843b254d1a5e95584e08c27) (ReplayFast.packedGroup 6 0xbdc5ac8b7304d6077a051c055165a03c401f8003170602bc5b68131020a00b458685810a0e15ec28680d70172041c17982f905ee2d6418c831f22b6077c5b18b5d17122e542fd82410baa028c53b83d3150e10f414482810a0502e6078803f170602bc5b68131005a142428586b90d7e1b0477d840508122e048eb83fe80ab000c5c180af16da04c4082802d0c46142430d804700aa02e437d86bf05ea0aa458d803d0d361b5c28b8b5906360be48c98107166e03bc00581c70396152c589824716c6228c19786f916dd152e286850b0066185228bc00317060bd40168055015e2db409882a9163600f434d86a701721afc02381050b021624283857b0a1a142c01b831916c6145c179810701de00140798027166e0214589809d04824ca47488b890bf62d7415585d5050e225a28bc0af020a0c645b1803d16da04c401685070a1a0c7c8ad81df16ba2e2412087a68553000c5c182f501721afc02a8047015e2db4098802d0a0e14341548b630a962d6401b8b21166e03cc08382f305ee0c7c8ad81df16e62d745c4824104d6015c58986a70a2d152e05c86bf05522d8c0018b8305ea015402380af16da04c401682f92326041c59b800100162c8434d80330dae2c4c12381c68553011c0578b6d0262041418c8b5905f2464c0838b3701de0aa459042f5815e2db409880cd01b2034c06b8b6316362c4c5a180530106062c5ae8297018502e60018b830db602e40f5c0d901a607ac5b18b1b16ba0af610981cd852e3ae205cc02d00062e0c02a80af16da04c477d804116ba02bc5b6850701720c7c5ac82f90f4902e608286230a12186c736831a80ab101420a840916be2e12001c0af16da04c4082802d0c46186c3bd8055166e03cc00182f30636041c18c86bf16c602e458d803d01a23bec5a180eb035a051c09c86e4817302bc08286230c36000c18d831916c62db41df82bd1685000e5a180af16da04c40018053282e2d72001c90b16b2015459b80f3015e2db409880b9020e1afc3558b6300062c4c12385168007487c5b1890b16b2015459b80f3015e2db409880b9020e1afc36d86bb0ef6142412081cd20ca43845ae800311460bd49b88b8885eb02bc5b68131005a152c17a869a9217015459b80f3015e2db409880b9020e1afc35581050a0e143418c81df16c6090428b8b1304d60f045b9451780fe035404e40b980aa2cdc0578b6d0ef604c4082802d0c3e188c28385090a1a142c30d82f905ee2d645b98037063207748ad8f5503be0c7c1358b6300ee2e241208b5d1626035402091830d521a7485d8b65170245847b24055815e2db4283850d168603ac02a82f305f22d6486181dc80ab02bc08286230c36015418d889880ab2d0c9058b13121602bc5b6813113862c6c05c818916fa145c02a40b993862c6c5a18aff165a02e48244aff81d64fd24e1c0af006e2db4098804501162c847588b87165a03bc35081070d721b0408b490b815e2db409880d5019e2d8c58d8053030e2d7414b91388ef7141c28481fb041e082c5c48b630be610ac2b040af815e2d0a371c07d013902bea0480ae8553019c0c8812083cf0a6c8d140af96861fe43718b6322962d740f38b7d050a16042c482a9015e1b5c0f586a700ca017407180dd16262c6c3bd807d013a058c59b8b3316362e0c2c08587170e11b40c184511215079e08281e700ca017407180dd27d6069a0f3c14522962d743718b6303fe02bc36b81eb0082079c016928903462cdc0c6818f165a2c6c0959001211520e60a292888ef7141c2868241048e42145ac45f9a4321aca188c1450e2107ae5c185070a1a036406980d716c62c6c589883920c62bfc5b98b590482462a0f3c405062102be8a586c3005a2d7402081eb165a04ac5b889c30d3602bc3bd8b82815f079c5ae81eb165a04ac5b8802d00821b0c4e1869b019a03c42fc827f019a1b0c38c8429083a10ac5c28b8117124654259852b02de02bc1f793e31635079e5ae81eb165a04ac5b8802d00821b0c4e1869b019a1dec0f38b828ef703645b186e3a8222d0a0f3c6c303d6270c5968b5d0dc61c642fc8429083a10ac5c28b81171212cc0f3852b001e0fb22fcc1eb165a1b0c078861f0c46142430d877b170a457c7b38b81232a05bc2fc477b83d62cb4361877b02921db40b781a51685270e59685090a16101418893df171210345c083fd07fe11842548b87163605fc3b646e5880a187c31185090c362e14205915f0dc90c46283850906211dee3508b8683d71dec0f58b7d0276459c5a1477b827601bc19c4311a3622e520f5c13b16ba07ac142917116c507ae1cc85810b1215ec0f58b6305520c445c1877b138617ec4d8477b8a0e14242e985d50aba2e22188d409168507ae5c5821f073204ec5ae80410dc600b4284877b16ce2e246cf8203170a04cc34d80cd1ce62e0c2fa82dd06222e0429581ea86231624284850b083a0c441fe9231024139ce06b80d316862c4c58d818b1ced270e5c38b7d0c3e16045c58b5d0b0e162428385091ce646c48c48b83084210b45b182a9170211a42618b85050a12b422689c296e307fc1018b630df22e22350c4a90a12142c25884b7170a4e4c5c045f99cde2d0a05cc17f170d015e02082030d35015658d816f0bf24e04859810680a7014c37c8b890ca20152029c0531d322d6419086230c36)))) (q (q (q (ReplayFast.packedGroup 6 0x19aa121c7591d424c7a04cc125033d00a63178f7c80232054121882b057615242a2847b0022209431c8067006a00e4035902d0e11004615d8545048620ac2a4847b103e019c0328033006e00e4034806b105e00a479680110f9e203481687a309ba201c04d84cf17c6144c5e640298a9e019403584952526247a008c82b103e090c15d867d0c7a15242a28011205a2092008c06900ce0cdc008806b09ba04943e985530aa200cc01b81c5005219445e6809b0f5100a60e28ffd0f0a1c543158035006600a401b9321179231b432b8cb105ca026409584cf007e3e2a23dc82b103e20bc33e8ffd0efe38cc3da88168577090c28782bb0cfa19a4032806900d63cb42b384950d1a00cc01c8beb1c22110471143f985ce150a160c3f90ead0aee121882b057619f431c87c5105d0aee15d8ffd105d0aee3c387490fa618cc40142438f7219f4334865b00ca00cc01b803900d60aec5378871108e18d429387b10d0a163c2d28a85092a090c3f242bb8f7219f43348065006600a401b803900d618f43e0879b10ce210c31a85270f621a14436857d0b4a21ac24a86290fba16ac7568fbd05660aec16087850efe4aa438a8e3308ee11ec32986552612213c09a805109e63b8c3df47c18cfa18f43dc866900ca00cc01b803900d6208c31a85270f621a142c785a5092a1f0442487d9108a18a47de85ab1d5a1e143bf82b30e2a38cc954865309f24c223e0c65b006600dc01c87c10f8a21d4121c5ab08fa2f946c18e0d172e175c21f8243248d1f1631e8035007218a47fe87850e2a4fcc32947c18fd21f8c7fe85ab08fa44623dcc0370072151429288228f6b13a4874467d8cfa20d23d8c037007218d43cfc5a10a4d19f63cf87b5257e19f43d847b580ce00d401c806b132d1ebe26786410cad1e7e3e5867d006a00e45678a1d094e1f1c3dc87bf0c4e18d43cf87b51efa1f042cd87870e421cf478093650f5e3cb43e24acf80ce01ac26e92b50f611f2e33e806700d61f2c95a84dd143b00d401c91e3144526666328bc102c633aa33eca1d0c72266401a80390cfa129a566c17902e232b2510cc1102ea2fca33ed23907263cb4035806709ba1a3c33e4a1f873a49fc6a24a1d933220ac4098803073a0b8c316882f1f5e05343d44a1990560c9c40149c386d64d224ccc067006a00e40359023132f1864325870989ba129a36fc4e31bb91aa632584c687b71674991428980fa033c144938085630124022858b0b060ac20e4c1c90f7a13bc3dd41c989e613d442640a181aa091c0e486df0db21c2435483db0012028220dc41b268d242e0a982ef249523be070841d08c23fcc1fe48ed805600f48b14897893e1892408c265072d1e9e25880f502ea23ba3a2c00307ae45da350c42b0d411c4e1e783e88dcf1b9c08944d783f60834107820909ae2d82029c5070a12014a37cc40d1df5135e2c485070af614345a993fd1735120e72a8a1a83cf037c0f342bd8ca2083c26b42a9882a120c78f84d2839b17d434740578a1228643a285150a9e287a001c00300ae141c28586f8836303d4477405780060aa458c85070a164404a0984a1169e2d2420b8b1f21962c3c06b81cd00ae04c40998b3f26fe2d2a02bc05716720af459d81b100822d3c104802f00721a6c35d8713213a2cd2389c2bd1676037c022850d0a16022c5908027165603bc38941cda1962d3c02b85810b12141c2bd8509143a17ec9ff8277132e14544cc4057969e015c59f9413092e2d2c32881cd09420c620e6c5810af628742fd8a8480af2d3ca098b490a0e143410d8b9b22ea076c179830b163e125c5a58133219600b45a08241082e16242bd8b0f04f2035c0b490a300ae073459d47a584463a4a3bdc31322b51d162848a2114311bee2c085070af614242ae94050bf91b6e2c0857b0db51be686983e28dcb16042c3846c8db717dc47646a18a0e14242f98f2a8c2b174c2b0454b8b2e18bc761453397424fa45cc42f780be06b2154c73505ee02b400185810b0e1424a09846d0a66152c1548b93089e2e422a5c003092e1424299861f09860cbc28b8507159a2b3c2a5854915a5152e00184970c3e142429984c30a0e2b3456a862f0b2e4d3228bc8110a2e12b42588b2e8a2f2e3c25b8b30865f04e48e042f7815a000c30f85810b0e14245a6941308da2d242998451168a125c5a5916d098612b456542f5830a0692154c45108a62e32144d093013907ae8948150817310a426e40538bde1572001c003164e014c5a180af827e4832051c045281d0156284850b2555014e5a1805317062e1c0018b270c3e16042c385090a1604fc0d381ad02de01c406e8745163611b459b845107fa01545c084c9165a12dc565405397062e1c0018b2709f2014a02acb83170e000c59380350b02161c0238b21030a2c6c23684511271014e24d8b8480072d0c0298b63015e2db405180031626038c0298b63015e2db409885090a1a069c0b78189031a063c59b8b2d16362e1c07986a1022a1b1c0d686b500e607d48458b5c800701540018163166e2d0c05c81cb8312069a05cc0af00a62d8c5b680a3877e2df2029c0af16da04c4284850d1686014c78e8b5c80ab02bc5b681050416081c5b1831916b1000e0018b83015e2db40988055165a03c40518b130396041c35f80b90db607aa0e5c0af16da141c28682f305f2) (ReplayFast.packedGroup 6 0x1632589c62906d6198a586c39f1d812c261718365067d2bfe2768d72900f10e44034afb89fe1e04332415385de054c1ad4acf83860c8418b4877909621dc23e886e943b05a45dc4a1986fe08a472441e9801e07a24cbc0751fd521b6748886d1cd923d610e8223063521d62ca847d26b121c62d8881690db155c97c486b843e086c139486981d2097c886486781ce498a319c02b01aa3bea1b7c36f0c651b9e2be8583235e472a003c0f5236900160ff90db0d6602cc00280070dcd217e21a920b267d213e10c83169093107423091fa908f18249ce4845842207ca05ec4890179210e8d78e70907f0f1c79b876e906b10ac24a482f8a6a39b2224c59f0dda1c8404d844890570f840868026904f164c8299388904b052c3ab482383a243da40fc08502c1205e1b5839f1d521e4437f86910cc61824721481586ea4bba409c5a504620e2c93481d71645203e0fb81f900ee00941fe401180223c6a406c01115f5184e0088612901300449e9480780223ada402c0111fb1200e0088eec9003004480c453d802214f21fbc01107ed1ffe0088b088ffb004473247f780224b923f9c01126e91fbe00892608fdb004489947e980223aca3f2c01124691f8e0088f208fc300448fe47df802247e23eec0111e311f6e0088e448fb3004459947d78022312a3e9c0111dd51f3e0088f648f9b0044792476580221d923e5c0111d891f1e0088e7e804f00440134079802201e23e2c249048a2e923e0c279046608c40b047bf97be091c6c047b98b7e4aba338c2af233115b62b685710ce2197a3dacc1502fa32ba089c12d02251ec61c38fc4802710540094543828a150a19ac659066916462c892868f5b18ac88546a38c5e1a8a3d4c63127d90bd609c82f48f4718c48dc47a183fa4252389c6292235041e09581068a0703842814437880e1c4a034c43700d11e6e1bf93d88f1f033c9c047678c723f9a18bc639062d0c7631c831c8eb3061c89c46a38cb21a8a3a7c63924791d2631892d68dd7080c3754709802210b41108f248deb0614807410781e2041a33ec17f025603c425b800922d5004e27c80128cdb355c6b981831829143e1c0850e8cb70dd47bb46338d221bfc17190e70ada0cfa2c7c645244d06ae0d585528acf12cc8f3455999a2113c66a41ab80be01740d54553809601146b48c11089e35822a8c0fd222e3e922a5c393072e0d3c18dc6390635150e8b481aa8a5b156474e45278022471228ccbd717d619445f3450f86f60dfc44240098d6a1c7405a800907d1140e23080c488f7116c89b443f85ce44aa21ec07100de15921fcc6410b5a0f9c2a6852d0e9e11521e5c02d00562eaa1c2c641099e443a1c1c0eb09010cde1b3836d064e1d9a172cd57077e350a05fc0110c424f5498e8026812b064c7cf406b825e0452034c239017e0252033cc071a360a1c6934013826612c40bf84d31e621db2008c0110fde004c0338812802720bc009836b073620ac314854305c248ac9a9406787f2004a032c4531b7100ce1d791108027004c019801105721fba009c013104d00ce417880300220194034801305ba019c19d8033150a0c9c3478da68067200c85a878b0d2a0dec50c83ca8027200c00980331069004e0348067067620bc415837b00d201ac19382e50a1e3d343c586950026158c94a83c480270c9c172837b1e9a1e1438a8f9b0efe12440338065002606ac6894013864e16fc008806700d6004c43487ff08ce28c496084dd10be23d42678d3c85cb1ec441140138c920044009806903e234e215dc2e308ce1bd49a542b39b5a2f4c1258d7c850710f42bb425182c633d2019c033105d093e31c8e5880730b8c844403786de00d61d385268067205401a85930ba619a40328033006e00e40358495103e11f43428d8317ca093c3c38ffd1efa00a4332833710e2092c7ee87e4849f019403580350ba61254019881f08fa19a43428be50072383421f80371b062e5c2d5824f0b26196c008873d0aee175c2ed85450a26149443887fd05061292127c47d0b26004401b80390f2a1e4439e86910bae176c01486650a8a0acc1b1852525021ff415b87de844f191415d4035904e1ec401a82e5102a004411387ed0f9a1ff40e280110f9a1fb401980370f420e5c1c1422785ca1f4c01a882300ce0194034806b070a089c2dc88150cb6019c032806900d63d3428187870e92093c04d843f0a321e8a127cf4d0f0e1bb440a82270b3609440e28802806b00443f782e5102a1ec401a859b0b72093c3ef883f044e0dcc23d424f85ca20543d880350b3618bc12787d706d63d42127c62f1e9e204a01ac0110fde0b9c92883210c7200d401b8e5906c620542a587df0f5a1e3c04d8603049d152e1d185b905ce49441908639006a00dc72c8363102a166c317854b27e23ed415a86450fc244ac3ed42e5806a00dc17286390aa20e2c72c455185ca154440988150b36004479f85270fdd15461b1923885cb20542cd85510aa60b942b3836b20e9159e2d1856706c64614118837b1009159e17285530b72154440a859b1f6a18f441542e58c5e18c417245538aa220542cd80110fda18c43d887fd06f63d34761877f0ffe38cc24885090aa63aa42db87f722121d0c3f94553802218f4400455180223d22293c22b279111ee1d3866c866f18a4318880e85cb1ec440442bb89ca)) (q (ReplayFast.packedGroup 6 0x4e72602c1951f1d2f3e5e78c049d5b49ac9384d258fc20c7255acd75156a35aa5d3c0d701b2034c5d340059a66305465780051a493a7652780b1135538362ea8e0c911349fc444837f11893a460958131197d39669fd8b1899bf058c0b28bde99af337c65b85d519ad382e2ea8e0a92bb41841be895c992303446bd4beb8b9a032244bc29b1d791f963f28d32893f127c44b4be597a62fac2ea8be4991731ec64885d5191533860538271235d18de1328ce08ac3174c1cb83930c6e44b417385090a6623d42b04da5a54a0e4a6bfcd29176e05a462d4d7b825a00120dece6d037a0c6a6bcc36907020df44c14c278446367a032c065184d32ce1df8d2896432c847474c998a1e224c1bb88a6920744fc0a9890296432c8418a4c55869a0e4a49cc7e11d1d24c6320863f14bd096e74783150c46096a497c92f126211dc49c4bb585d20c6a576c20319661a72566c2671e8508266bd8d7f1af208246d246fd8dfa2b345da8c548f07174c347400b8d76002a36bc37b1189071e57a8aed0b261e0c332400b8dae042c00580f1038e326244bce59112d16962d2913c9cb30c1c72c4e8584422d7273fcd3b1aa60eec6a44e73862609da13dc57b0b1209ea12bc25704d21632738c57b0b1209e2634c57d1ff52f162bc92fc91ef4eac47b48e9875e067a46acd4f18d205a45e248cb8ba623a2464c5d31196235423c88c891d345944744ce999d2318a732c41f080109b612c826c99d333a40b18bbe9cb3050c07d4b49a07642dc26e4b458d5e173498743eb80062c0c58c8b49168a0fac5874d5d9a620efc6aa426f92220e7c492425b84de096a60ec57d24c9085e15c8216981b0f540134b05827a46f257ecd69181a114c6ae4af595fa2c1457a40418086010401e8c1c9cab097c16c4e53885a3be25d8c02d006200ac5d84d93a39a42ac6c94d7d9afa31440968c5c926324bc4984ddd8abe3772724c0df16ba0b2406180c9003e023c722c3ff272d35ee6bf8d7a99ab010401f8c9a975b335406c80d5177d00be016802f00562eb2721cd2b1a62060464e4ddd855e3c2c26e494f88d6107c6ee494da56629ba4a5c94f129a15344a5494f8a9e253a668ccd118192eae15382151b71036e2858f388107036c0418bab21192fd601f8bf49a5b34b469d83c11a9137762e5846d08d610cc1ff4cb3807e32ca6edc4531bb536e635785cd1f290d261a486249aff0834102820b1b1e35fa6bdcd8f1af5364e28686249b1f07ec8a982029af7081c1078d7a848b144c122897093df14ac4f74cb3808601046594bf5808200f45fa4d898092084c03c47b58f6a355a6c1c3f5245d2ad62e98ab515db2bb45374d7d826204ac64f409f8d7e1aac04f409d982a2f1c03e809c96bb01145ae4d1f819a2e8c02280789a37012403c4d139d0e48241d94d0d819e035c6134ceb8432087c18a4cd5976e035c6964c05980a033c5db4ba397463352497c47d08f224ba5d1c0d701a62e8a66acbbf019e3032668cca902fe35a2658c3b1033d2bb62a68aec956b2adc2a78ab498db086410f831a989710b426e409d978e31ac04e8cae988b0ba417587e10fde0f52565c18d0991254e15f82b912a51f966a883c11a8517162e280930fc926fe11c8f6b055526ee27c8aca91c3174c4dd88e1137d305e10d831c97c719347364bcf81a203545d14bcd81e2045a5e4c28b05112eae51180c6975304ec8de46e384921b8a5d2c133025632aa5cdc50d0af6188c809831a8df3010c37c4b9981c22e0a5cbc1931d992e5626e84a917271db482390ac9723107c25e813d09b92e3e06e81ac8d6f113c8d486b7086d2e360c9900e861318e4184862484072e34101820d03fe364a101cb8d1b12080c6d24b8d8402083c1058d8e9207401401348819102026c4814ab7950a11f423c8ab6971741841b3c89b06ce2212566c16502ce2eaa37ec6fd18bd001614380048cfb114c33e4a2197162b345104b8b97fe324c0bf8cec97130a2c0024acb895a11345654b878812113433e409da07e02723dfd3d708a2113462242b385662f3c3df425184a22f4a5c2c5cb27592e0613f83b296fb0b9c4548b7d0c422e04511839b11292e0e211849497030e7c45e4b7d96e60e7443d4b7385ce22a25b8cfa9004d191e1818e84867f0dcc114859d0c8e0cfa293c14501d6149a5b7c22d0a0e16942c64b6d877e3d725b3c63925cd2d9626c84a680230114008483f884626f20ecc1b703b106c620a81b0853b0954133829c8d5b022c04882ac8a3f00b48bc442781ce108c24643eb880e0f3c227919f07d61c7c3564299836a0a64213851f1d2243dc131458f85c60d94318858e842f0e6c1b2883e83eb085c0e041bd837a07d25b1cc0d1a3e0a1c6964b6185c628b24c7c47d131d2d7e0b18c6096bb037c03c4b59a26a06840cd80dd00f10bc60df823f00360bc25a9c049042e01e25a6c16918cd2d0e5de8d4502d23182470c9d108ee271246ac47d08ea2352465c8e1119611dc469498f88ee263a59dc24b0a2625c259bccf51a0e2cce2ea8d0c8f8b1f1460b824717512cc6060804e95af2b5c9658aaa95af26e41d389aa928f39ac0e0493f89d6139c56b493d926e24f44a484e3128d24de49f84ed09d2139449b4b2f853e3d7c2c64b2d8b82453a595c7970d264d02593c47d1ca52c8e2a2938e96430ba40ed4b1b837e) (ReplayFast.packedGroup 6 0x2d9e2de8b668dcb4dec3724b67925e4e9a37dc5810af61bec2fb4b5d873a0cda58ec5e90b192c1e70483bf1bc92ae621684290bf52ad65fe8287196926f62e08470925f10b421485fe83db07b415548c9864e279a438c5870fb213823ccc045009611aa2b0c64310e10b462df92c0859f0b3c16880788a970ba4175823f10010b4e16982d500f115060a58fe08a670ebc963445f89d6101e2cd847515f5084e0cf834d033102ee2e180bb204906e61cd935281bf16dc2cf822906da40a4383860b0f3102360dc808d225e037c2c085d30d1e3bca06fc5d30d1a2d42046c1b909b613640468b5d0432011406f87dd0426117c90882c90936152a046c407011a174c34781b90426232429985610371101e2e9868f011a084c55c875685bb0fcc0134213811a14cc0dc85d3225e101c798925901be030416e8e5505b2084c12a845f092e3c943f687fd1e160e4222fc7570119101e0dc912f011a05bc2e9854108be03040f38197207642dc347849b080d117e0dc912f011a14cc78d940b069a18e4046853308d60fcc25d804b037244bc22f8f1a8a83099458e83ab0725023626d84d9037215044978045112e023478289bc925f15040dc912f0ba61a3c2998ab5157219b44974ab9869a3a1c77983b6956b15040dc912f0c6e174c34784db09b2126c24c8ab5129e101a55ac4bf26ad15060dc912f09b6136455a804501be15040f3921b26de0b240ad83928a8306e426d84d9156a011406f8d891d0a023489785d30d1e2ae4963819b1b4a12fc25e8267059215042e892169573037c14d80c7011e138255ac1b9225e174c34784db09b22ae45838639156a4b1c7089259203e0e4c16483930372174c24b84df16ce17445664ab583722ae462a825f069a14cc2e9868f225e2c1c31c849716ce3f6c6238ab4960f056c1c84ab9837244bc2e9868f09b613640cc8f1d033a011c55c912d07260b2499683b4957306e4897819d1e3a12641a4c349072126f675e82c91b4923260a387108c3b322c7908479157115862e9849709320b048a78c470cda15e429088c88a67174c0dc8429137908260bc8c0a8373174c34781b9041214cc9028b50841306e42e9861d160e455a0dcc5d30d1e08240dc85d30932125c24d8561034e311464d45618936125c24c8209028e06e421685d3240a06b4037805d087a40ac32686250ac23f743e98390991711f4790425184a231ea601cc8b180605cc0bb8bfc9807300c0be8c969917310466781711a0908262e9868f041206e424d85d30932125c64d864d1916407c80a83911f7e0bfc1db82e4993710b47cc855d1ca616942a54c8b8932125c1048c458c9a407c5b3c64d07224f5426f815904fb311480a42098ba61a3c104827d12961d5c762892e9297174c3ab848a8a4b1fbc264420989b61264104827d84fa4a3c2e981b904fa125c2168c4f02de12a45c88cef1ab635ac6b290cb0d6e305213ec16f037210b424d827d09b6101e6778c6b195e3d145ca427d8372126c25f8b91092e09f46998cef1aca31ac6a18bc71ab63d1407980430262082c06a8407230d09f613e82ff205d117e1c8862505d21ff20e3cbf3050e326a05fc45f163602fa0dcc1b9240a1e0c0dc85d308e60d8c265848b0a4a071a464c94b1ae9071e81681c71ae9149624b849908523e1c2928c8b0af215f44648b669917122c816919900de10a47c385250b4a15e42be8fb30c4a232625d90e2841312fc9aa41b98932126c7968209008e12fc08f878319163dbc0c2818d03163c648608b3701e605bc5f281631a1a232431287ed211e1fa40dc92a884133cb43c18cd7041243047b742098936322c09580f102de12a43b686c30d76042c17986c10d8e136c26c8b95007e00b424b849917ca3dbc0b18b37030e34341048f331c193cb63c18f2c841307ec7ab82089e673ccc34c4f398eda00243634f37a136029c044c08909c13cce8f084131c453cc6799846a91b32454274892491a7038c95c487d90fa236427688d29e5b069c7b74ef99fee3be249fc4ed127d02f62e080bc90bf217c3ab4f2b8b264d6a734c36b24752f360958e68970b04ac5e6443388662e12793c13f1ced15460c8855096ef04e45bb4613a53e184a792c433263914f6326853c8fef18e43fb43f78c720fda790cadd08ee2b12705ce0b1c0924be4978d6a9e3f0e749c14f1d897e066278dc46b097a066278cc46b097a0682785c2e90381363e2e9868c8dcb1b9431242099b1e0822708c4bf033d00166998c1501a20012172c2e51a6538367088e0d1b6d001e0408006813f035c04f47f59c421fd46e34f039f26483c0e04efb9a7e0f046a642cb9aba34fa164c2cb059201e277cd0a703f20ba418b4ec599de32bc0ba8d729c9303847d24ddd83121f92623c42d1e051efe3df8c4727ad35c61c9839104d60c6a609c0d301b230aa5a4cd711826114c6b14633881a18ca4a7ccaf1ae605fc60a49458ba61e0c7df8b491d8a25148db8671129e0a6c16c90b7207639224a2c4970ba619c43c18fbf1d8a43544a28ddd22a22ad2776cb2f1c693bae2e986709d8b174c3388ec49da30d341d94ec5a1aa1e0c7df85d3128a3dba75cc0d501ae3702686c0d51a192d262e987831f7e25142e9878321a22d242e986710f0643547b74eb79d6e05247474eb79d1e3e8418e4eb380660e42758c59323ea))) (q (q (ReplayFast.packedGroup 6 0x13bc52747f3932a400c4b1472981a61ca483b47ed87561e8a158c43b08720ac4013476f87321e8a29ac0990ede14d4173815b18421d5c34582d912aa122c4e28dc125a63bf44c745358ede4b5404c815b0eae3a141cb8535254627123d1c15b226a1fb23c6cdff198e12c4700476f8132056c3ab92690d16122c53783332566377c536858f947e11dc5274535874630643ca87910e7a1a444e58a1515dd0dc63b789ea813328b45388a7301320e641ba8e8514de18a451f859b1c763ed43bf85710b6e12441a18825149d02662c786391d0a0dd404c8e8314de193c344862916fe1e3488340998b1e18e4742837106ea02642848e8314de1a243148ded220e0e4c17093390f3a14d431246fb8a122cc49c286fb2719163e52d858f13d518067a686610b3a25c21b8c375135600d42cd8a3e813329cc04c83990c022a9c54f883d155216ac2c986451d521e543c8873d0d221e8c4fd90f31f9a0d8c1b88aa521f63f740eb822f04660f844158d248c0329c4536837501320e6467d87910d2243ca04cca7314da28b45388a6f0c520dd430087f301821d5c9c6929302aa265c20e91ff013118062d585931d0a2bc430047f394da27447428ad71d521e443488fec8df70fd4307c7fd0ead04f609e88b0846b1a3c8db413d846a183c4a282af276638ac86a80330eae138479b936d0936162c21d84390dfa1bec1d880c714da367c1c9839103321f8418d813d04be312a37dc60f128a0abc86a819d018e29b430e8da4846b183c9d987f314de08d43208a5a846b183c537823507622bcc538423593720e4c307894514da41fc96c8a710c1e1abc7158d9f160a4ecc3ec814b14de435426586fb25fe399463e82350c523b5435785bf20821e1438a86570ca61514535854914262d142f590a89427188430c831723ca284a4dcca710c1e29bc157814b20fe3cdc4a28a6d13720ec437d4af3a0fe052c37d49b98c3a29c437dd0410efe124431bcdd9145918762d182cd045a2d1413b460f916226e486a860f0d12354430e907e8c1f26e4307863721aa1a2424d8f408c1f26e4157875726da183c71590d509361a244978f410932125c37d80ab04d6477c3cf8b668ad715ac3334ac58c52449482049d5846e4caa4dcc15b21aa1a244dc8371219126e69d987d909be183c87e814b14de26e45798aab158a27542cd93a093734ecc3ec84df0c1e43f434490d513722b861da8d568c1f183c458461d913e49a482d460fa1aa29bc9d982af0d0a183c0ad875727c235ac9698e530c523bec31e931b0cbe1dfc7198d8d1d51183e34290d51ae60abc79b868521aa187424d860f0ce331ac0b48bc68c1f1d5c0a5867125262b5c536860f14e11876338868521aa2b846b58af10c39376694889aa9b3b0b840dc49b9a59a26e256dc5c3059a4912560c62121bd285656d8ee9158527462d59036939743cc50a8ac0938b27444e989cb13aa271498a8fec96bf339c5af8bbc99ef187c67b4bb998ba2ee40b18ce29b1b0e643f64b4d9a9a2d345e14d7b81ca3cda67dce851d55183e2c98cfb0cca1824307877f1c663aac4ea8f79155533ee33283418efe12441a08a2c99ef188c3ec86969897312c6814a159d6a28525f0cbe11b6a03546204c8185160a3c6c64af1949e13bc52d4ae195e22b842778ad898fb05640aa849716e12f6667d8c8102c62f62620cdb5199e31046ec8d7b1b392f565ea8c7d02c633da705ce0b1b69338667080aa9e9f15f42c192629e3b33940ba8ca0994f3c746aa4c93896212b465348439086339c0c08c929e9330240bc8ce49e872e946324f3f819e3052799c639262d2d4e210909f16a537a619389209b5736ac6f483bf1b9539c6738830904e52ebe016802b175d3cc6311940306393cb603a806d09253c862fa8b829e3721ac1398f03861e0cea659ccb31add2b9e0db93e48bc72b9c1a9823d0206009a149cf5f0bda178c1494d038afa160c2fd4ccd81d639ba0b8cc3f1a0605c46664ebb978a09cc91685a3264a147418f81b50eaa3aea746c469243a11aa572ce8d15c934862058d209df7164c808483581da17cc41a4e25978a484a707c57f0b0a17ea659cd7309f235aa421c17502f6328a1ddc3bb1a8a32cc69a4007800e44a48d2425781ca095c4214d85a26e122a572c23f277200947814adda1ee3c6a4c9c7e91d1d25fe3428e00929324dc572894909e22b721b8c37107120dd44bf4371932a0dc4554498f930e263c4c9461185c618426b1ce0f1c4a144c6c24cab825e32aa690c4191ac532ae09a8c9e981f3bec6978c0f1a7a32ac6bd8d209e3b33b40b98cac9d27121c2448e9283b345140ec92309e37106c4de4f198c8a22ba5b7c5cf16dd3c2e03893729df734bc0688c0e9d8f04b465541bfa77208fc0df831683db08d40f64ebd8afe0aaa743d10122aa17ea742c64514b539561238d149ca7187457845b18b6228662ce8a189c231a24700433f8dfe1a4419f48899af22222706ce6d036e0a9c11f4d279df634c2686c07526c534161178026996b03e498143bb996a0ef41dd8d26996b34dc1e08d2a99370434087802705a63f1a01bc59b006d325e54e847515292c762ef8b1c9917168c763427d8c7209f263bc3ab0fd9311e2be85830bf92b2e5658682988b41149714be99a162fa40b18c8e97fb319c5e1816319d92fc65f8828718ed) (ReplayFast.packedGroup 6 0xffc4de83ba8647119c51a4037864e298a01ac035006e27da06fc4e3080d00de01a8a67006a04f406f84e3006e056c3ab8a58806f04f406f84e3006e400c3c486d30d261e1c3768379006a0e4452c8757029605b404b8323064a258c21a875702960e441bc832d191608941a28501099e18421a2c5c108e611b40c386891aa10c96345898f1aa243140c3832f178a1e34902914e864710d41969293271a11cc20e8501099e0c8c87e899c86471a2c8ff8d508563170c47140df827a00dc01a80df02b61d5c1bc8a59080e292a06fc37901bd00de5478035806e04f401a815b0eae0ac427484e5140d0ac609e803502b61d5c01b82b1142227fc5038381080d0ac60ad875705620e044f38a250aea280a158ca05144a282a01ac037027a00e415884e909ca281c50889ff13f210d43ab859b073e052c01a8e691f8626845068b6f12c10ac601b803901bf0e44708403986d20e044fe4037806e0e5c09e803902b64a8c3ab848309d21394426890a807300dc1cb8379027a00e4801877f0922037c27484e505621d5c0a5834512fa0e7c81e40df827a00dc1cb803920061e24369877f092238cc318837920f6037c548897d080e38bc4128aa681bf04f401b83970072400c3c4869309fe11cc3bf84911c660de483d86451d5e19ac2d38a290eae453c0c38d4c80730de401c84e515c626443ab814b068900e61bc8039157e2a8c4c8839f068a037c0a5875715a900e61bc864508fe0b8c1cf803925ea19bc385873f0f220f1c1e284fd09fe1bfc9e580d9064a0c8c20a898b0fce1fac50783d288ff2a544c18a2501362a743ab924917b90ac654b93cb131900de01b813d02b61d5c23f82b10e82120e1bc84830c8a1de480186310efe41447198eaf134d1de65248a2514ad11fe09e803702b61d5c23f874189d21394526447f827a00dc0ad875706f211fc241ca3d149a101c532447f8c8a11fc0ad87570ef22adc27f447f8e821cfc3488e3320064e24543403787220de409e868916f63544241847f086a3d4c70090fd0ff213946e88327006d11fe1bc8aaf09d21394569847f152d2abe1bc8e10937b02f40c38f591f563ffc4de4aa795aa2a5c801839f0efe15b42488b0889070e441bc816f0d163544553875702aa06249828187065e3eac6f68bdf1872331c64383a309061e3a553c39106f204f4345848b1bf628042728e00954b1c5471c42f780ba0bda550cf091d3111fe31e832705c60e7c97a847e944b2cac7574a15932e48323bcd38b0ef23ee2509c4791475283e2728b27271128065008ab308fa2b42500c479157527ee0b18d0889f7138c23c84fa939b153498f875f1e55261623a8ac68fb3420c2e584350b1a08bc2708d830ff90bc621a89c50fb205641d88677032a4ab4596841d163a17bc1788ae48f6346dc0c48d50848718f43148242868b1ec41718229068a1c1438386d30f1605b44c2809b157d1ec65488aa301361ec24cecaaf133a08a4308403795422bac55e8037139920f631491248c232b24585883d155e166c30849d39b8e368c6f28c4d192233724e8c4ad139712dc66149c5808a012c4de49b98b8231124cac38125923bf43c8940112e1263e1cb82d912b236b24c4c6290c62283a4c3c3812081261675a8e4d130914c62d9853092c725ec4db9279149514c61f387270ea21164980853092ab0e048194929a0ae410481989889217056c3e9923e907b28943188b0a8ee31dc494b482b95ea2be2406c7fd09c11fce8a484a68ccf18a432946638746268a1cac277072918de314863d276915d6874856b9d424102297c3750ad50d066fa8df3096233020f1c4910736490c988413d80aa22c204cc2cd1e2a4ce487e90cb1cda307202aca7101320154310813d06c641fc1d78fd520b504f604c80330132015453786290c320d04297813d03c6198c3bf84910aea199c52d45758eae05640a584350c3e18dc060929321fa0e4c1d8861f21fa3b542fa8b1d1756383487a41e38a5e026453783410aea078c52d4575876215d20f1ca6f03c638ec51f41e38f0e15d4516875114d6293c51f85050b6614c493a81e3267225ba333ca6f07220ccc9598dcd1b9e12c42568cb91b9220b473a84a686e318d497c40558a5e02641a0813d0066288c53792d906e215d421a80bd0c7216fc33d8a2300661d5c79b8159032a4ab48a7804b00aa39d42fa85e90c4a129c2a583071ce115d63148a6b149e14143334371873218a41a0893120fe196409e839125660ccc6e68b691b9e27ac5b08a5b06e212ac2ba4667945a26ac3338a3e868329c404c8033013229bc83f87f30c921abc1cc86390c52420c4038e7b09c20b840a583410cc51fce83f8a6f0c5202643248a230d5e0e64331877f09220dc65168371135514be04c80330a5d1e5608681028a5f29c451680991df629bc9e192a714da0dd431486610f0e1cf43a88795149e1d5c0a589ab14d63de429782851fa51e5652d877d14d514d6173923e813322c4539853501323a14173815b184249a40ad875720b620343ca87910dda1a4441589952066261a29ac0990a6a3a141cb815b2546227c3ab880d0f2a1e4437686910fe620ae82b8ac324f2274a406c9290ede3aa229ac0990a6a227c52d82b11c7a3a14415883c8563056c406890b075643f487682b0907b4c643c8869114e240cc8018a009057)) (q (ReplayFast.packedGroup 6 0x502c172408989560e4404188ef1e82022440548ef810600d4416819b04260eac191849b0c9a1314477880b988e1382255c0831332202c0c489a1042e12aa4d0c9991016061c0c480350106440c78a815b007237444388dec901700d40418999095205bc40582171ba236b47008d01137a06340c78cc7187204b407a80d10102045436386b5016a11446fd80af243e11fa405c999101626844dec083095526860418999101636b46e8816f031a063c6638c391922365475d899f81c63cda405c0350072202c118905521820d7c0c6906a933b0efc6f6499981061f924c8d20b0ce1015e9838b2900ad263e0b28cee8ce319c46a8498b9e7e2f1a4c2c41d0846130c30c8b649307382470384f91c0925f627c895f8baa38a2396c95f1b81013e027872c92cb396459e4963999630f46ea8d99192236c24b0c06d1e6d257e6de8c2b1b6e1adc67a452d8a5a07c24aec57f1a81251e2708757188e4c4c998452d8a5a07e2471c9d521e2131a464c0e524c521c605f925c893f127c263480b8072085c11892f0855311041544777898a131c32687768107020c34447eb98a631cc5f78c9118f1065e0cb8d348fcf18fc54140db850a036a3ecc4e110e23d3a102c205041607fc6bb40898112476206bcd4b01ae35323e2c4f9133102869588d1d1a2a02845dd41fd9a1e34640fe8d1084bb0974138858c8f634e6c01342dd8f320b74235477989f2014239dc0d308a241da396c22d07fa09da385c99f064e26ca25dc4bb0c49198e4648a548a4b32b46988d3f1a4632446084483974a3d0c0978c50882f2d4c29b843c87fb409474d82a686f3193429242f988a2113461242d1928e09da10bc50f12c9078662f81331a95065e50e8c5c82c72eec72a8d2881b70a2c60d40bf873e198a041c0350d1e4a7c43885bf0c964b6416892b5017e078406d803505a200e4325832306660e4496c84e102c610ec69a80830dfa1c2c0cb8d7b23b21cb20b1c03509c2162c2be864b06464a7c43882d100724b642df833307221554869818f031a2b2c1a286e70d521ddc5ea8163099644bc24c92c30e16120c13c92e92156494c49487890d262534280847508a21f144af40bfa53e21c432592d90b7e1d5c21a8193032a05540ac80bd08e211b435491a10932125c05f41e1806a1a3c94f887105a200e41c885bf0c964b6495a81e1042e036e0c9815509921aa420f849925d2036c40583fd1a72179420b4217806a192c191833309c2020c37e843b032e35ec8ec821683c300d43258323253e21c42df833302de434c0c4818f031a2b2c1a2877709c21aa42be858b0dce44bc5ea85fb090609e49618e6103c231bc17c8c5317de3244639403986f200e2396cd2d1a4e114460440bf817e4ba230ec54d0a9e275a20bc509012642bc312853d09be2c6a191c82d05e3126c263421786f2085a028c41500a1085e6938d2d1a6a3024193845114a9020e0cc80830df9035e27c8d48812f0da44ae4035806a025c06b803305e2085c1998039072240749298d34842f3b547df818909c21d5c716821685e3035c01a813d00f6025c4f842179daa06340c790d5279a0d143df8a070e160c8c65e40fb979a411c50d40d7812e00d406b80330071035e01a8eb3027a025c01a816f0d1e16fc199803301f62d046a68d3513d2138c3858757086a02f48ef80d7076206540c982f118122cb465085a319161f640e693671a52324468e40d7977600ac21a8d350b7e174c35783bb0bea17c49498d49229e4e5c6a78e6b01ae064473a820f082e335465092b1025a1cb207dc097027a00d4199868f0b7e435407d8189030e0cbc74486af0d0618642538e75255a0d1430e82170e7627a230ecdf50e8227a207dc097027a00d434785bf0eae187433b833309c2161c37380fb17aa27a40b1873b89c61c2a30ec13d068a43541998097006a1abc34185a70c3e13842be8e2d0dce1cec30e80e913d206b409c83410e8213e44e547419bfa12cc662473f9b16308a0b1ccff190a058c5ee473b9b56320c67e80e902c6498c5ed470b9192282207dc4a301f518765ea8483077e2f62308c3331a69169e416813f171e0682257cc7f19f2058c5eb447f88fe3402255cded1ba20efc6d640fb827e03ea241cc7917a2058c679447f99be321a223ca4708ea29521ffc327148d0c8e76a8de5031a12c465f4217a6f2373204bc13d06f200d4191809700660e4495383ff088e2a8c5748217139d111e245847f1bf2138c2238a9c88ff325c4c2844795be085c4e443ff806a00cc1c88323027a025c245837920061e142238a0107fd111e38a848b1c722adc1ffc68f1bf50c9625584ae812f0c8c09e8379006a025c01983910666494c69a8dcf064a2afc56a84751b960d16686920c864b138c52b4097806a0c8c09e837920061e1c3c2877f0e421c542488033064a29345158a3d1e0210c4233859b08ea25b422389a9012e0ec430e43259c72295406f8a4686470de401a8323046a0ebc1c887570d1e1ec2191c03506f20ccc191925300661d5c21a8391017a373c69a8f59065e373465c84b114c90c8e01a8333089604f41bc866902de400c3c2877f0f121c5424886d300661d5c1c8814b0f6205b419183271c72373c69a84f7030e1cec61686b5237d0c8e0aa8033072210d4199832313664afc1d88ee326c218643248487039a) (ReplayFast.packedGroup 6 0x1424286821f039a09ac34492d90e8a13843b481e702923d5c798824106ce0b4a34bc5a703e61b6c3a287dd063227ea1cac001072a077c0f987cf09af142c1c9439580024f9c3118395063607cc1f58413839a2d421f5c61f0b02161c2bd826b0bee1a24270940b25b10e5600081f327ce0e543ee8744872b09040ef80010b0e16242bd861b04d60b3416a93ef19ee13843a292110fae0d9e20f83ea83bf0004283850d20c6077c311831d06660bec44c800103be4ea44e6426b8d1e2d420f9d4070e89077e4fe80018b1215ec135800103e609e40ef89d683e709ac5a885810af60d9c3ef400196a2187c311861b0d124b64000803198aa1a5a000ca0105e62d44135839513f215ec2c0868f0bf60d9c30d824103a61cd467b89f70af616042fd85d3000600c45a7841309ae2cf458f8b3f026207cc1e982c700021bc435e810a83e7142413f81f31c9225921cacb510af61604135868f0bf60d9c2c482770c3e188c30d868907264b641a6869686cf039c79b426b84d62d4402985070b12188c2bd850d072a09e42d39329063a2274311850d0a0e4ca418e85a700060f5c2c385090c361d1427086f30a160bec1b34395a7f2187c311861b21361a5a135c5870a0e142413584e10e8a142c21693c7236208741ca426b9406141c286826a9407188c833831b1403187c5a8868925b2188c30d89ffa8161a5a466c24b16291f7607684290fb91f3e00183d70b12188c1cb8da518da1f3c5cd47df8bf61a3a0efc6230a0e14343ef81de872b1624311857b07291f3e10f861f0c46186c836905f0f9d1f7e4668e8e857b062c807403d8fbe000c0188b4b167e2c645a7803d057927f68f5873487b7087c83c437386e60f6a4e7c61b139d144e0018b570a262de24fdc27b0006141c5bd8ba1162e2cec5ad439586360e524ebc27b0006141c4eb49f980060f5c30f85070c36086c1858d9293ef2cf406a8b0e919b000c1eb857b0a1a086c809489d84f6000c1eb850716222d5c466889d038a222a3efc7df169527c68ba9180926f24dc5cf426b84d64ca24f3c21d062d275e59c8b41161e2cec5a749cf99ee069a3efc135167d142e2c3850d0a16057c3ef49cd96822cd40b28b1e9397018c02e84949393452437e481f81fa207a4dec2612219268619c87e4933b018c03093c69337403c18d49998b863e524c7cbe713f632324bfd0a7176a07c2237c5bf08dd257e8a48f409267403c7a049038d8e01aa477d0471799238e31489cc8a37168428d91550bfd232631c8ac0913f16142bf8cb488ff15fc23f4881829238ac19c48718ca23172408c63d27b5203e4cd8d2883bb2f141398c691d4a0772405cde9121d1f6649084cf122d1cfe4d989a9099e26aa36ec5a1249d1786490863d1249169e5878b4102d22c7a00ec01d002a006c11988008a5b107462144af8b4616fc93180e722b112ae2f08acc893f35444c78c6a88df17fc23785fc88ff06ec29643a38bfa17fc2de856285cb32ac7638d3c853b02344a2426981d2120202bc0571aa1099e440893282af240c0ab802681b7036c39f41af92be387a01ac333006902260688b88810713e46ef4057a65e33ba01ac057006a0b9404481af072e09940418057006a20b42d341af806a011c4858057810600d402b8185011203a401c8391105a011c3ec847e80af020c4774035811200d41c88057035e431417b8c76806b015c0d78089006a099c862912f075641ac7c842678072099c0448057035e020c01a90c5225e3e044bf8dd1198e321c6ff8999030e30e40098a151bf5099e0448b2500af022404182670dba020c13381af011212ac3388d51244a085c02b82691d922322133c03501120a741c883970426011463b8266853b00d404183231aa2188491f8038835f00d4041910301120a740d783911022056c0418be9133212ba0d7c49f011244bc2aa80e9006a0e8c4ea81af11c50e8e044849f053a00d40419103095205bc01c8e01190e374466389990eda06240c386c71bda30e435a925d10e20e8c166878f23da2f7a24fc29d0106022424f86dd87220e5c13285a782b63d0224fc0830ce2354401c815b251d0a760448b25006a022424f8391072e084c166826784ce126c19184c50c3e0a7476492168957020c405449f806a020c044849b0646131430f864d1aa200e410b889f046211ec65942e5831a1e8a0d7c18920d60d62044c083006a05bc2558089256a3efc7b992c70a6606340c78391101d02264ce839102b626741c880890956434c2aa82f7010600d40d78de519f2369c24f85a7242a12bc31082e4893f12a40b7818d031e32fc61a80d1093e28546ef449f81ea114483b86b30d8a01ac3b68de3093631fa0d7c99d072e090401a83910956155404189991b8e342c5838b9f095205bc0c6818f075633744e9812d01ea07c40fb90a7022a06bc3268d870d92127c36e90e1191d267625582f7133a242c01c499d811212ac041897f1ba236b44cc8189133926664a6925d09d21d5c331480f8072331c61c8dd11b5a380464886631b2a114c4078df68957020c01a84ab0a6623be1c8880b80723542255c999072212ac92e894d010638f433184e91ae512ae0418d42811312ac1c8815b09560e4404487a285cb430499a872a8113022486984ab0722020c01a818d1c7a3a8c3bb91b3188d022625580830112))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f40c38c2b00b237042288c13002637140a38729196e1b6c0b7812b01e22e1c6de804b083e20148e98bd3237e1acc35e86c50226369c8ea916880b306246da81871856004c6e281470db603ac2148d1b00f23644153828f0fe1004e3948cb702de12c408c8cf5030e30ac02c813f18f61db400986c71b821ad40d889d717a506c60b791bf0896343202cd0d305ee046467a8729196e12c4097803f0db60f3c02c81ad0e5602bc0668bd31b8200ac3bc41198e5232dc258816f023237043948cb701ea01ac36186bb0296434c05784ad215a31ea08cc4b109f206c202cc0590e5232dc258812f02de0f3c08c86cb0e6e02bc86384d2879f06246da818718561ca465b84b109961b6c63d80f10026370407583cf00f2346c4ce8d91054e0a3c3fd49dd85e623ba096c729196e04b40b78115096e371a36dc5551a65109e213900b0b821b6a256c00104a10f3e63d84050852108c20e8dc51b6e36f409983cf08a612b41f487190d76042408589db85e600d2394c139034e06b43948c7b030a33d40798dc701c603ac12889db1b811ca637a8cf50272126c2508dc5201e36dc0b7818b1b8e104461581ad015e038c6e08bd308a2110427c872893b705bc0c58c2b1826020422881eb83d602d237cc20f0df11cc6079873093b303f40c28fe28db7039c36d49d780ea00068ec921f189e310c2d180008f8f088c3e349d193a230c42268c3293a311446ed45598ab22fea1bbc37d06ee143c45349bd81ca26f2216c42d00f2088c9b549cf8b0e3ca24e6cf2d024d26fe7eb938e91df23bc3b6483d907a1e6a4cec0471eb526461b48fe8931b11c45cc8468930b155c69c914523c907660ec91450432496a3c9c6290c7a1e4a44ec4eb09fd211e1d093ba8dff062493441b98dfe1a4442381b881973f2c44e80ca87871e2c34a87870dda093456783c287930a9c05fc3c9017d18762ce86608413082427984f51319145630e851513ba153c4ef461d93b618744ec40bf817e26da4b2c2331a090026069844f001124de7c7866c920b09e47d68176920318a489348a18b36228247fd0cb129d219e4338ec4919b24bc23748c98c7248da2bdc5a30af5229656d86971ebe3c52451d1491d1d22860f1877e913f130c8f98f23098d22760478516895f16fc25792ea910b264424f47418116480a1a0c34113a21d021cac391072a0e4a433cfa5129d210e93e84ee901327542d342a59eea0a943a144d79686135c5a6401d81c23e12000c001003912be00084ae9003000444f47ef80022322255c001095512ee00084ba84bb000412e47e78002338204cc0010131095e00082568fbf00046c2429380020a4a184c00106111f760008f328faf00049c247d380022c723e7c0011de9152e000854a8f3f0004981434980020d223bdc00124c51dc60008eec8ed3000456640a9800202a2136c00104d9171600085c48e9f00046894745800226fa3a1c001165d0a6600082988e6b000443346e780021b9a23dc00108f5098e00082628de7000497446db8002477a36ac00110011a860008ee681270004049469f80024a2a34bc00121f9189600087428547000415146238002485a30fc0012259186e00091ae8c1b00048cd45f9800242ba180c0010601169e00091368b1b00048a64589800240ba2c3c00121b91276000849c8b03000471a457b80023a2a28bc0010b19144e00086248a1b18e40e8879e8a1718f445c40c58252049c00d806d018914260c08c9e8a0f0f840ed44ef8872138226bc181194111fe20c85f8882702fc76089ae82af44fc0ab43eb8b46499c3dc860c87b70e0448243958b4608b41668e7324590d9e3b8832d8c7e0bea191cbb3195211046524319818a288217dc5a9261507be32681ef0fde4412148c39f115109ee0c08ca884f3210c6534209920213bc47f4177841205dc0bd818317fd05de1048ced02ee3042104cd550412339a135c7d30fd20e4201bc03713d109a62728f7084a74c9c3a741f3852211fa0efc429130902ee0768f2081470dac7234097859a02ea029c097171500f631e87e68063094c573400385ce2022000c00305ee0002001c001133a012c02480470c3e14249ea93b30a2e2c0c4304001806200045928b51006207340f981df00a600c4000916d14de45cc001905b16d62de2001cb51006209ac029916d000245cc344800307ae1b540ef85870a0e1434166826920c613840518ba3007909a630f85810d0607cc00085890c460c5c13d83230d3e04f41af83b283e700c40008b250062104c018800107b6077c029861f0b0245b45378b9d0d121a0c0f98c550e6907ce018800107b6077c30f858100a645b45378b9d0d121a0c347861b07d60b341c58cf70765077e0298031000216042c385070a12186c8c486a1280a108423481df22da33dc13441df8c3e130c2c0867b065a04f449b405389360002018c9cf03be00c4029800113e2275a018c0010b022d4430f86230c361a243418031062627fa018c61f0b021a0c0ef857b0b12188c30d82770061014e0ef80010b0e16242bd81f304f22d44029849b09c245b42858a17168107ce0ef80010b0e16242bd877b04ee135c27041dfa83a00064e781df072a169c00081f30c46141c284836706323a3c17d827b1142228c4528885114e144c2a488cd0e8d0d9e00081df072a1a5c0f9861f0b0e) (ReplayFast.packedGroup 6 0x154c797444f80c201242e9805d09be27142218f3700ba018c0fe8bc3094212342a9805d00c612343d58045008e210404d8c111ab21214668444389da13d442841fd8f56005c00a816f02c201140238b4d069a44ea030c03b109621bc024805d0096011403184df138a110c42d4049809201140238198809301140238a210f6500ee02f805d035a4e1c4ce908300960114023803b0332288422789190f861f2426786df255a1eea01dd387133a1eac0258045255a159c2cf803b0f921ef43dd84cf09c635b201dc047270e2674025803b1f4e206a01dc045008e32c43f8804b255a00ec02e8063091900ee92c83990f5620c49c3899d0ace167c76986770702018402f85bf067200d431c82f3008e0114474805d0096012401d806301ae357c1c984df0a261f9c13684ab060e347c01781fd181e2d8c241869b09f2002c633459f80aa24622b3c04b008a4ab402e8063091a20840d5c16f0096011495681ab1031152e2df8516889f0114023844e8a47389c9e88e1a895b1b0437090cf022d119e314931f0f121a4c233886111c62132233c4cf09f64e6442941aba106012c0d587c3253e1ef427183e71c2611d43db41ab89d606aa22bc5671c25113e0cc8a210f790c961928dba8887123423a8afc886716dc50c438f92663b121a3c5ad26890c96614844f1b7d0b6e16c8959000d0aee47b838106d22ab2153c6d30507052c71741bb856a22420b6c2b9112902f673a898c8177174c11a401f8176007c86892bf0c92188406083b1256a172c11a8033086a0e3c3ab80bd17521fe465840bb817600d445d401f846a02ec4da81bb150216d4282801f0176292405d8a8b0c96299453884cf006628dc115865d054e1c0c38286930da610d4270814b11760da4280816d08860a0a153c43509c2052c9d888ba803f06ec05d85cb05b6465c5388399146e26d454593bf1502007c53d862b0a920a9c4fa863905761d5c1a38512857702ec38087151e22182c53242a7937e119a00fc9b5151628dc31a8513003e27d492984670c5a0aec38081c30e2a2c8c8f2401f8b4220c417482eb0daa07642a5801f0c1d07662568fdc817708d405d81bb086602ec11a803303b216ec2e589af136626a439f86410c7226942cd89010a8a152421a8757135a05642e240bb83b208d401985cb257e0ec486880c10c42192478a80bb148e25dc45c8393188a10d41c78e31017a1fe205dc5bb027a18a411a83b101823c5486892bf0c9218ec31081d90c7216ec01985cb064a28ac22b8a3d12da18742cf82290f0e1e14376871501760a9c32a40bb9e2a25b452f85450a9202ec52e432581823c5431c84cf064a0dac267862901823c5430e87850e2a195c153c321071d02ee8f292f90a4639b405d82a6871f030478a843525261d5c2fa87d307261ab47068316864b28c44b3883d0a8a1524517938d1cea4be20ecc5bb046a00cc01a83330dba4afc1d880c10c3218ec78a838f20ba076445c861d064a1e1451589e3154a28b2192c6590c5218743c287150e521cb49598a5b13d638dc5b48dcf05c60c92396c7850e2a1bdc396803511311cb679d938f038a38e42a291e514b91ca64ad896f271625b230ec6290c3a38ec4b446dd806a10cc44a46db864e0dac335c36f26a116ee21992b5112a182c01a4433806610cc8e483990b76182c01a87491131182e325858905d24f548e487f70c1e125c79245bb8c964f548e4875702b205540c988a90f6200d4174858888af0dac5154433886600cc22b87570296186c30589310b7641042a2877f158a124426792911455182e51a860b148d186e1b58381115116ee31490410f0e1e143bf86ed0e2a12442dd45c5a3ca16841f893b90a2d16ee9488a31145622a45138f11006a49e42a4896707e228ba22bc23504fe06ee3578fbf0c9210d43ab819502aa41cc95685ef0bd21f4c1fa8d3903761712219c821116204f401a864b239216243ab815902aa0ba40c987b0846b4a9c22b8a8708ae00cc2e585bb24be1d5c219823515260654460859b229e0e042398afa8b7716ec1b584570eae29140a5860ba0663c3c94845bb88ae26c2295c6390fc2144a22bd3bd08671a3c7b9813c87db270c1f6803911890fb601c837b06d6226a146c43307e6392495642898b3616dc32c84e91efa1e1c3bf87890e421c9c71986931cbe115c76c8fdf0cd60a24146860b0b7507a6206852b03d20fb22ecc20b041e176228fc3a5147112b61f0896480d3186c0344427811649c2212c2d9000d0f3e7f1904d051f192c2c34251939e12fc7fc41b1a78a19820a8c635004e0f8436e412d827a21fa044c17d011104661e08006822709240b4851e800f34cc00381a6815b01fc84840599cfa41da003c0071a65004e183851280231b3c0a840079b8e1ca465b86db02de004c6e28147000e30ac02280dd0022201403c8dc11b7a109425b8db723761c7c3658118800f016467a80131b8a051c3948cb70db602b425484b71b7a012c20f880523a6033409e84e3000e126c12840ad815a01640098dc502de044c2148425083e1cb2089c729196e016467a80131b8a051c36d816f022601e490280cd1b82114483b86b30d8a04663b690bc822701643948cb719ea03d40b7804b00ba36f422981130d8e04b43fc8da682271ad438e91bf235210dc5e98dc1084e36da02cc0131b8a)) (q (ReplayFast.packedGroup 6 0xd341cb8349129a138499682710932160c347929b0bf6398403343f985123cdc834806d2196192c0d3891907f2187c0f2894d1e2e49ba1fcc2890c960fe496c42f1a01e0bc21fccb81056d0dde15c8ad8856f26ac2e68a710512192c45890230d060e6448c864b14de18a415b8f7d147d0ade3c586950efe1244516929d132227ac170858885134ad44d588b1006a192c1448033145a29bc2c48d9d0e0e1e2c5898a70851322c41c0836906c622c401a8aa91f92416a121c5bb0f3502de05b92ce825b22ec45c88ad025a090c14483771119090e2748242851304b4456862904820a24458412d917a174c9e1812d08ee22b42e9848b056e29bc17dc5d327790ade458864b0b2a0fe426584d9056e14142a6863f05f64a341f287610eba132438a86670ca6189c31686f30b0e229c5b98d6726221a2a15bc5ad0b2a174c47886291ffa4d743c3887b0e421cf451184450b22176c44a83d711ca0adc31a85a5111d0fe632584310b5a165494d84c707ca0bec4788ffd0f0e1c9c22a864b09d621ec51183f911290bee31f82fa87f323c47fe80330cd61dfc5188b47262104b62e9848b115a10c423b89450bb24f0c45783f909c613c409643f987f2387426788de8bb3174c456847711b629bc27185d885f716542a682fb0e964a32345ca23112919ae0c2818d279d190e32190b488ef11dc45646438efe38cc285c643112a142c96446438d160cf433586ad0c8622d43f6887b1f820b0445646ad8b563aa41cc87a3275d19ae2d58f190cd63aa2345c8a9073e129445c466b87320e9443d87a31151197645c837786ee090444482910f2622ea1bbc2bf0ba619a43438007048219ac32e8377072e3bfc2f18dd08cd70e6445d837f0f25197617382410ba619a4343842524820d8c45d879318424eba32ac16f09ce3942320ca230762192404c4157834e2bfa0a9c15302ad000e76e80028c3b040c013460f859a08b497b424d877e0932305c1a10336037406342ef85de144a2f1c8b9064e226227eca37145a182c7fe87890da613f42f184350eae1a5c0a58889115206a44b345e38c163ff43c486930bc63974514460b8bc6182c54d84eb0576101a305c4fd086a1d5c34b814b13021d6c3c486d31c5e230a2f1c5e3256a24422f1c5e3145513f634784fc8bc713f43478a2d0c16139c2718911003e178c54d460b945a182c1c090330f121a4c2038fb91536007c21a81a71a9a1a5c1c9460b945a182c45f801f10f6139c7e888c28c1728b42eb88c28bc7175c51444fd946e28d451690d10bc6133c7fe87890d2613f427389108baf18a426785d68bc73e0451545d989161a3c71045d789c63cd22e2c629223a3ef22ddcea11f750df61be9282884b174c15f842482cb339c0b28c608b6b08b434f45a9a2e243d228ac5d3057214522bbcd3d1a7613e469f456d806a3b5a2b3c0e10ee10f1e1ce866a83730dac1cd82b903721c341e341b986d606e213ac95d0a4e4f7202fc5c324820b9c31c82370b4615ec166922d04ea3f1c02f916f0a262f8c15543678b2618a43be83e70e9a3a7c1b386910ec24e741e08fd28acb16142bf80e10b01076615c8006802b00540ec452b802a14aa216c0150859054600a81508ab300544b243eb802a0faa135c01504d5055e00a81568aa700544c94527802a149a27ac0150f61124e00a880c891f00544854485802a1bea238c0150bc5119e00a8e9288af005464d427d802a09f2167c015059d0b4e00a82d285930054164444f802a24e2221c0151a4910be00a8c0c87ef00545b8432d802a1c2217bc0150f49000e00a800285bb00544034281802a200a0fec01507ed079600a87fe839300543fe41b3802a1fa20d5c0150fc1069600a872a80f300543ed4063802a1f32030c0150ec9017e00a87ca804f0054013405d802a01e2025c2e7009318e437940478c52164c32f87850e2a1e1c39e87510a0a16a42a68713273218fc7e99297008e17642eb8135085e48842bb86e1050206cc0f2404592461e0c02240478b52153417d91210bad01162c98f730eae3efc48b8ecd1242247431493990cbe4f443c38751065900ee1cd89a6803310ec28b40178aaa434c2b24015802a01243d5859f002e0114025805f08d6005400c8945008e218c42c84e30075011e022804b00be11ac00a8047109a11e417b8afc808f0114025805f08d600548418467008e138c42b4047802a2514022804b00be11ac17b84848077017c0258045008e11e422b855880330114025805f08d6206401d805f0096011434587be802f00ec4144015a53e005401d868c802b017c01d804b002e005400c804500ba0b744ce808d0f7e215202ec2f70f5601740308f370ce1018624d899c809301243cc805f8076272a024c04b008e0184262803b00ba018c249805f009206940d5885c834b13c4273885080bf0174031803b0926017c0b781a50096011c03084c5090901260b7804880c3018402f805d23b50186022803b00be01740258063092a1374235929f00c600ec02e848f008e01145108015014e126c66881fd088621da024c1c910b613c4432403b85ee00ec02580450b8210d4238403b80c200ec41084e9103100ee031805d089e12340308049007620c4025804509ea1a243df44f582961eac3dd885702b64964314883b073215b432d44858096011c6b08cad1ada) (ReplayFast.packedGroup 6 0x108c06c80bd22aa027c34c85a11a021b0403f806a816b01f4007878d1bfe331c0118c8701e204ac016803f0e321c5c38f86bb0e5e1b2c08584d500d602d46e883290d3103de0118c87001e331c8f8908d1a02337c0ba8b9281d301f46ff800f0f1a331c0118c8701e204ac0b7806b0d861aec91989db0211036621180d881b7003c6638023190e03c40958079021103660fd8115028a0172059c07d001e1e3405940b59aa2003c6638e01258a05d40c080dd1a0220e46f640b3816601e403e8dff001e331c0118c870256134c05a872e80f301f46ff800f198e008c64380f102561054208841900f237ec6f88e03110a149c08b86c30d7646b47a58bcc816702cc0078cc70046321c078812b02121ae405ac6c1170902ce03e800f0f1901f60078cc70046321c078812b00fa340405a8d51016604244698cde816738040078cc700fa34040ba8d51028e008c64386b90d8202cc3b640b5801e331c700807d1a0205d40118c871aa2051c05a803501662e4a05ac147001e331c700807d1a0205d40118c8705e623bc059c4a9096e37dc20f84dc80fb380405a8dfb0046321c0078cc700fa05bc6a88147030e30e40698b871bee107c059803505e623bc25484dc8167008c643800f198e02d46fd807d1c0235440c38c3901a62e1c6fb841f028e02ca03ecd512386380405a8dfb001e331c0118c8701e204ac61c92c501a611446a881471cee4ae45ef8ff501d201f48df86b30d62125c35e86a71be2042c8cf840f08820bcc1ee82b28013102400440b5a40a3542059c16f172901fe0b7800f198e47c43ac84631c021d0c0c08dec80b34b145c94043906a1f92011cd510046010c24d8dff00b204f4031c4f91c01016624d800f0f1a35442508df11e4e2f7c2208a3d008735440d38d510086128424d930517be003c6638dff025e37c425481871c0230e401180cf09f211441544043894237c424d8dff0822003c6638d011c021e9c24d8dff1c02354427c8023815e37ea008c13d1231003e6a88e01002237ec021800f08a20af461c400f8086403c02186f51a0203dc0078dff002237ec20a8e0109f2008c254816f031630e406990770d661c6c39984a31f5612846f884d3238e04d46fb8dd106061632021cc87008601640c28d01133e337a02cc043190e04e40d180e319be07a2021c00f004612a46ff80111bf6105470084f9190e27643988d00802302bc01180431a02003c6ff8c8703be04cc079805902121af4008405b88c237da008c0431a0204e47b6816f0316004461c40598002337a021c0eb05e9008e826832f1a02003c0c58c392292321c0118cdf0dce1382011cc8701e637fc099808102de1b34084401181020042007c13900fe008c007811f1ed9003e01184290fc62764680807f097e12f425481391c0204840c5818d187237b4103800f0936321a007cc39010205bc07584291bee0414021800705160344059800f0d66103435e8e030a4e10b410e8dd1006a464c6c040439bee087c1968ceb1b12018c8a08e031b2a3d2c4f7400f805a30e404081fb008602d402c86b3001e1a740988dd10446087c10a8e0301b61bac6ca402393b2340403f84bd1bee12a46fd802302de062c61c86b7092e37c2011ce0100fe12f46fb8dfb089a10244ec8043097e12a47948251201e03fc31c8c87005a07ac5bb800701b212746f884370e3e150c6e880230262016a0f5ce011a0237b4963835b02f615cc46c91c308d501fe09c81251ff20cbc680820117be01fc07b8c8719be03bc700816f031630e406781ea840f3804225845307f637da0f5c8b1115e138c0f5420181c604e40d640239ba20804105820f040e04546ca8dad1c0636040118df083d3276468041738482109208acdd1040e05cc6c0409f81d612548658bdf005611846fb8e01096e118c01f80f502ea045436382191ba2027c1498007052e03546f686f90ace179c701409f889611846fb8e01096e03d40ba81150d8e1c7421b8df10d921ba40c780c11bda0a5c41a8e03041e10340f483e907de36541e68529108a027a14bc3bf000d086629380611c06001c106863282e73744100820b041e36546d682991c05027e900915480f3102c2088df707a237c2011c1b50a3a0864074832d1bfe01e464380231ba2051474b87c71bda37dc41785f90b0e340466384b302e627741984079865a37fc0748219027e03dc07c90a100f2331c68091231bee37ec14b8295096630e460186b680470cb46ff81350642006c011844f228a098404f88351bf5027e5ef8c870a3a110404f8d01105e17e204fc09f213911566d08c4919b2370c6488de0888b12fc2c443f9827e01721a4c5d3132d018e10c8062804b009428342f18c8e144a02cc45300b10ade6eb817f185d05c648c82b702e2069c0bb4171923205c445890cb16be3fd476d813923ba3f8a15bc1a704f105c68078279090203740b882b702f205d45fc42b7980205fc64a42719e8222c2072c06d1209019e14482b704fe019c8e487571da20adc13f828900ce47240d385cb10be192c17882711161019e325828905e222c415b827f034e4b6403380e504e30ecc30f8333129a065a072c067051222c432592d9034e0bc415b827f0766187c1a68333129a2ee2033c2890c964b6415b827f07660fe41448f3701ce039483490cb0c964b640d382b70c3e))) (q (q (ReplayFast.packedGroup 6 0xacc104813680bf017c08ec20705ce0a2c04f93dd0856076c075827525c2047418b41db8516027c10393dd085608ec118808900860b9c31c87e520d20bdc111831d03b61d543278512822f3d7c07086a1022d081e0448688836b0ef46a5415381d602bc3fc8e8e804b009401341378566241a08ec21d07f1022617392b70086187c01983eb04a6054c0448677023a39244a781368113054c30f803307d60b9c95b804305463a5404f85650c92094c77c80891c8649c41de90b1181502261308d291a96328468e8c091a8a04bc04441538066017e173805e823b0b9c898405f87064b82021c2e70c721bcc344853500be0a8c173811d06be010c78b912b0551017e08e85a705ce0d7c74a804305461ee41dc8f170a2e0a54103821100be232208ec535046e0ee402185351eda401c78b82370aca08c4344811d026f0984000411d8d121ed208ccc81183e0a14614409f85ce03b410f89d4804b0094809404385ce18e4039806d0d1204dc11e82371ec6193408c811d02a60d5c46489d527ba47440218141028a027c79292030331010e118804282a7047417386391ec6193411b823100da054c1498767062e04fc14881b485270474326806d00e618e40a2907124e606d69ee91d11e4a4b7208cc1370d1206d40a08145027608dc2b28118836b04dc11b82e704621a243b38317027e0a4a09bc2e706be056c9bb82e706be1a2403982a30b862784464805f036a0ab409b82aa855b06d42e18e8f02760aae14a82ab08f6131214ac08b0a0613120dac5c31d7e172400e85f30555017e173835f1d2a18e414a81b51cda1d5432681db0bf2017a154c45b09890a8e173849b1d6d0a6601283d48233221408c4211842a084418b429385221f9210fc21f109d0a2e1738eca82db32cc09e404380860b9c18b83ab05220a2c3b3816f02da0d7c5c68189032a126c172800482db1d9c2bf858506ae1cd4057805680870b9c18b83ab052237741af816d05ce0c5c148876727ba02bc021429181da4432071c0e30ef50a3e344888900010a361c9800085130a4445e402d807e00b457b426187b621ea12dc61f108614aa11cc8ef13b62e4a117c2390e8a0a8c1564219806a069a103c5791d79077689f81dc83d3267c01140839bc6020c6f24119929e21ea011c1e90462008c978868702320002011c2070462008c310835f06b207a4978821903121a1c6a14219840e08643b3823103d24bc46348bc52226403c3438007197e1f946f2848107060374785846d1bbe30d46f3845102fe175449d421984e6444c118802325e2096c10c821d214a40ac8f1421984b607a411892f10d0e001c00080230c420d7c1ac8207178a444c13983c1045e1a1c0038001078237943f2818904320c7c4ec83b9197e4ccc06e92b91132083c6f182612012237212dc1e904624bc43438207004618841af8e890fc9008e10381e904e608c49788bc52226096c144861f063e14fc2ae86870432008a145c9e1214d0a2611892f1178a444c13982890a7e187c18f4289a22608c497881e9041e20ac343828787020002130c37b02e9096e11892f1222609cc5e282070ece0c7c29f855d03d21a1c000800704320f04107822f80022f5c0b48c7e841f232c4738a84840f21ac7f7823125e207a4435868700fe19c46cf8339132e07ae65988b083d308c49788bc5222607a41d781eb0c9619dc3248207041e21ac7f7420f9dc20cf41074219800e0f046f3420f841e157410c8a8524be39e210cc55d0002001c1e085151bcd083e4a2891e840f08c497881eb178a07a4310835f0c962e5c33b83af1dc21f9443590691b3e0ce44cb8cb310ce2462100cfa51f1e39240388e4483d72f1411892f10d1e19ea0f4cedf1fa9071e6cf831483771c3c6a541a3833a05dc48c418b856e32ea0bac685000105c62858ea121c905b616c800702cb22540b681ba826315cc0b84125830e069a08bc0c90b82160208acc5b18b232445f6410b838e327207bcd9b1b660a1c61f40f186ca0f1a074c28d0ead036e1b5907a81b305946a2409f8696027a069c62b1c9d01a60498068808b007c02240cf851204f205ac191272902861eb80a0816708bc16840ad8b46115a04fc35708e101fe0a08f1a80fb097412d407982420a3c09340638c7a0e9c2b58c1880b7118c3a185650c19016634492d90c960492007c0dd03164fd2000cd510002016461c80d11b5a033c5ef80d31bf601f40078cc70046321c3c692c5243e0984a088f4b11dd0166865807d001e331c0118c8702562f7c3c681a702de061c6808cdf0159000603e8dff016600040318dfa8003016c61c807d1bfe003c6638023190e03c4095800100b237dc3c692c500d6354436186c70d9603ac29686bb0e6e2e4c4778bdf01b6135417988ed065200d47378dd080b3016c61c807d1bfe003c6638023190e102c33e8e008003016c61c807d1bfe003c6638023190e112c02c80011bee12cc9628f388003112c02d8c3900fa37fc0078cc70046321c078841d0f1a4b1403586c70d6a46fc0008bde80b3016c059807d1bfe008c643800f198e133403c805880b702cc03e8dff1c0213e46fd807f080a102c02d91fa80ff01f46ff80b31c0213e46fd80e91ebe03846a8800f0f1a331c0118c8701e204ac016803f01ee112c23084631bee131405a83ef07d210dc29483cd1be2) (ReplayFast.packedGroup 6 0x35346a2817b19c90326064817702de432c13c900f0dfa07941328130819305dc0b790cb04f2403c37e817702de0b4416785cd01ca0322167c6830c960b3a168d1c9059f22bc27388b0855305dc0b790cb04f2403c37e88991386326482a86d684cb05bc16840a591b213ac2768a58810f029413280871b490036433887a801300240068902825f04bc028413792de036e4bc80db0552192c443813712ea16fc16789290efe1e2c24886951fca25dc1cc876b12b618e430f86130de615044b342cf910e0e044bc413792f2036c15486590fa21f5416785cb058225cc023897681b7036c16a888881b725ec16a813712ce25e4494877f1c66124406d413785aa259c09b896d12f625e4274896b058215844b942d592f60b5427684e911fa38f44b542d585aa1e44348896912f23ff44bb42d5826e25b44bd89791e0e25cc32682c10c3e25ac4ad8887070e101c4b44137895204dc44342a992ee25b44bc89690bae3ff44b58789003e1a4c47e822789ce3ee209bc979026e18a44bb413792f625b409b897909ca19144b4859b0552405a09bc97905aa25b44b48137003e25ac09e85d712ed04de4b689290efe38cc4bd813d09ca3abc1138f070c8a209c4b585b912e619bc4ba8951026e0e6494985ed09090b561b1848f1af10b3e4b582cf110e05bc4bc85930066259c87587890d260b5495d84fb12ed0b564bc80330372259a167c96b08f223f416787890d262272167c9791fda221a152ca2102ee19dc3ee41ed8b860b3c0f6410987922f82079c0f31e8e04220dac1b51a5d016e02d82a485a313ac43e42bd927e25220f7c1ef0f3e1382073c0e71ae909be137839d0a3d0ade0f78558807700ec51442b3a5be1a22156c1a71c81014e1c6805300010aae09682aa83b30b640ec42ab91a2197444541bb837634d2154c3a511f90196032832483df17e4270406585f201920afc9250b56178449086290b26197c3c3877f0e7a38cc98484a507322f2c964826f0a8a153448e8909050221ec0af815d03de245c272859e850f0e2c143428d91120a32151cd73030232ba149c1991cae188a148c4c307e61d5c0ac852a8517011448a42758a8a153c1f8809684c313f44d1411985d248a40e78317042a232207bc11901ed091601a85e2847b0c2c7fb81c084773e7c173899a8447301c0bc8d3e802718e400942118c720bfc28942098f3e0d5c103c4df0a2d07ae33c87b90d1904de21a87d7271a0fd42494123a29e4aac956411d841a1a72073c20d0056035423f878e81a313bc270843b004d028e3f788a280d3173c034409794f6048c0518a5d023a29dc04b8a7d0b7e3f9495a8a7901a226b204bc123116600d404b8a2f02b64a8430f9269135a18ec4ca409791660e7c09b89710cd2048c08e8a7714f21a2440880e71aae26b478a8097059a061c4a3413784820cf43348393051d048e48d8123145e29a409b8a7d075222ca09bc123145e028c52e811d14ee16fc7f28a79073218a41b5813712e2180419b877f13da124497d8612826f048c517811d14ee028c52e836b123629a49e085a3045a1a7c520845f14a1048e09b8a690146297448d811d14ee2904819877f0f121e2c71986930d2a048c53e85bf0c963f9430f8a79073238fc4f64123814629742768f071fbe048a051ca7b025629f445983810146246c92687910d2240cc52040a3825629f453d8a6911660e0427280a3145e38f4520840714a1028e0958a7d14f629a427286450146205c0a585b70eae2942095c12b14f629a44598a7903b73ee43c08986826f0e04459412b94d2139c271891b003e294208eca69023a0bec53e411d94f604ac98f811d0efd04ae3148a78823b16ac7198137123604ac08e4137874a3f04760867314a229d41608a5c82570e641cf87a3145d048e53a82c114a104762528a788227139c2678d6c81cf29f431e83990c5222cc1c080e7145e185c40b877f0ae216dc2488343104a2942073c035075626b49cf899481a30e6431483af003e28bc52888b30a5e290204fcc6709f2319204ac5dd0bca145a044c3170446232202fc0950112010c02f895d05ce043c03980d106be492404f40d185ce010c4ae835f0bfe311c40985a3248a481c5e28fc70b7a4744042856320fa1084217409585ce010c02f85ff134201dc037809511e90226173804300be17fc4978089028602540378d9f00be1f9204ac05d05ee279a016c12b00590226173804300be17fc47a808880bf025424d8043012a034456d926724d20b548d18b8d02b632cc02f40d18002010c659905a812b0b9c747821f012a49a41af823724ed02561738e8f043e0254933924124ed027e33881ea812b010c04f82e71d1e02540f38cb300be027c0218cb305ce0c744f088b1137a19c204fc2e7043e0b9c044cd9f1d1d017e4a7891880870b9c02180ed043e027c40484df06bd010e02f811d040e010c15182e70c721f9404493dd06be034418791a723ca128400080071aea345c1228d5a81a31f9488f82f309060004003920b1aea35bc6358caf178e083420c803f01aa044a044c20700be1f9408e80890086179c08b80e7061e1f9417382f30002001c4428c6b182a447c65781070d7e1aac0688bc724163f3a068c0d10dc5039e08e85e7022e081c02f87e5044610ac044804305ce0c748d3812305ee119c073894f1ae6)) (q (ReplayFast.packedGroup 6 0x97e12f831a850f0e6c36d42338546355a117c3930c3e0e5a051c139014508a601a8078841f0e5c00041dd801a398a0dcc61b06f60e0444c81b91026025c30d837b070222640dc939f10f6083c0ee924d0f221a447e6420f86c649a40ae8003001a22f20eec61b03720dec1c0889906c649a40ae8003001a4e7c1b58b73102622bc31c9015034e1a2402f855d041e35d20dcc37f026d05f6006861e82e300341a692d882cb2494096c4e5122d02b61f88fdd03ae43bc2ad83e1046602b422140f18b4617a4129409d8b460adc2a54079917600a64588029045222e2014c165005222dc09682cd045a16fc2d1824111520dac0b8887b034e03c431c87cf050e08bc2578001000e2b6c1ca8bc70ace343406a8079013905c60b28029116e1904096c029116e07741d9817c80530bec2c9816511520dac0dc889502e223440969033086a2dbc3c288eb0e2a00a447982c1115e0e1447c4287845e0a1c0ee83b2850f0594347822f0cee22a41d8869710f6210c21d852b01e322642f180f0845f0594143868f0b4616fc0be82cd0d2e08bc21c82b101320e44324852a850f3dfc0be807b116d08a60b288a906d60b543448289072222f43c988b704523edc143806311290a1e2d1822d05ee2b6c34f933684531a241da82ff05ee070c0eb85450e8e025a0eec8a9112a007c45c88ad115606c61b588a11ff905f62df88a9112a0e6c7f288af02fa21ec0d384e71aa905f62df8fe5115e22e400f817c82cb0a1c0d881650b7e0a9c1144165850e06c41c988a906d6077444a816505b236a2143c39311520dac16a41b187260a3c1cc839311520dac1538895026e22e40d882b521fe2262114c8a907260dac4588287115222541cd8393003e3f9411488ae854f07741c988a906d622c41cc83b110f619544578137117218a45ae889900920b841b941dd872622a40ee828790f6069c50f41dda532007c0ee42299bd6138c45641dd916222bc19c88ba836322541cd8883117604dc45c859d056a119431481b105c20f0a0edce4d0f0e1e143bf86ed0dee1244114836c81a73d347d180d28347164c2d58636825700343478e62825339344f941138c72094206dc00d2045030e31a8984815702ac34082b3122e248c0ed891881571a0448c82b3122e138c48a401b8d1e1a02008c86b03b90036325800d002205bc06d800d1162069c1c0801b073219dc0008d7320360d340bc838f2196305200dc0db001a22c41c0816f034e02ac18f801b00da09e41a880c3236e3dfc49b40c382de069c13c86490c9619d434780c3194632b40c18c9317e639d404590cb0a060c8c51f40c38996186425884b31ac239d425380f9061a081c2f582ca80db351465081811a99006e006864b0c4218641e7807902523b34036801b2072030c0d140db801a29c2055c00d0c9229ac055800d14e2003453787571162052c9cc8987147e29b43c486250da638bc09b40ab8a0a02ac0068a6f063e18ec5388a4f0c5213c41f387ad0b660d9c0958a6d0b7e28fc2cd843101b63a744d584590e4a1c8c38a83350cae25bc409894c81b70c7c31083ad046e4adc29883630f0e1192055c00d0c960042006c033063e003408982870156036c49182a703b50a1e0b784e71fe1044e05580db063e192c26788b915160e2449487890d261b4c01987d909ce13fc2238a8b07121d5c0a581a9148d02ae006831f0c9600cc0d380ab0226133c3ec8a8b09ce0e0418583330ada34fc33b868f1aba355416683a10e15044e019800d034e35bc18f800d0066069c33b92670666044c4058d3c8227139c6b640ab834e21ec08988b8801b00cc31080ab0c960abc7ac8331110208c44a28ff9123e16fc2bd800d0cee0ca2006ced507320eb4433800d050e202c19243318c96251454380ab11020abc18f88bb1eb20cc449184e71a7e0fac92940ab8c96251418f80ab0066247c1a1892309ce0cda1a1c0db054e192c01980ab1e2635ca19cc8b902fb22b42eb88aa815719dc06d864b055e38ac18f88810d1e3d640558339054e00cc7fc81db04f20b2c6568d550bd60b5c4ea817d18221a7c78241db90f6076c49042a7863e139c271803310f6245482c87570f120a9c48943398c960abc7ac80db063e0ce4273803312450ce645d8bc30136292219bced5075e3b5a198c3af24ce00d218fc31f0c96296a196d30d1cd64cc218fc64b063e2992192cd430cee34da18fc64b063e00dc1998621064a08c44578035034e350c34786750cee15ec194c4df06c10c9632583250066245a192c64b063e262419280db108e26a2192c621256e0e5c18fc64b14c6299445786290702185c3c387890dda1b4c1858137147a192c93c8e2f1dca26a2185d267071619dc00042ff8b86168c56d87350c1d0be67de837f056a3cf2014c54710ea1d7c01442f78f3a0a3217ac2eb0f2909362748574845308a42ce837b049a1ea20e2c1c506f608a41b68b6d0f510b9637f926685ab1a2400042d184be0ff20bfc17f1815099613288b0859f0e041b48aa280070b9c00142578afe161412b8e0e855333a43e28bfc84a70e4c44480d682c33c746a641318cba224a072c5f9084e0582004c4b300110326072817704f205bc15480c90c72094c03c864b239201b45f58682819305dc0b790cb01920394154900704f2403c37e8f1f1aa903263ab80c881cb) (ReplayFast.packedGroup 6 0x248c12d8327124618c434482b301b60e6417c890882e3070c1fa415da39e39d47c3403783ba178c4a6925302ba00dc331821b09d63df423a87890d2613fa01bc94d02de069c1fd878324a609140d4803709ce1d5c1aa8d4d02e20e420d4c94d02de069c1fd878302de0914929815d0eae10d40a5821b1efa1e243698355035204dc1aec30b06ae0f841ae435580720d5428743fb848a35cc27384eb006e3dcc3314245a4ba0914405894d0d12055a10dc3ff13c9000e2e9800281ab174c06a40ad815a086a00dc01b04350fe62e9883e84af095c10d432d865a086a061c0c304350fd6900821a81e303c410d42f785ee086a04ec09d043507b60f6821a83b3174c0ec43a38746086a021c0430435025604a821a87df152c10d405f80be086a0bac5d302e9045e08b821a87d7266410d43e9a5ee086a1f3c3eb04350f862bd821a85b7174c16d40bd8ba602f200bc5d3002d05460a8821a872b0e5410d43dd895e086a1edc8a504350f3e466821a879b143410d437186e2086a1e4cadb04350f1e28d821a878711bc10d41f383e6086a1dec9c104350eee255821a875f257410d43ada5e2086a1d4c9b90435026604c821a874f174c20b439d9a06086a1c6ce0f04350e2656e821a870f311c10d43858ba63c2a1c1c7d304350e063e7821a86ff3a1c10d437ba64a086a1bbcab904350b4e169821a86e7174c5c142df8ba60b7a1b5c86d04350d9e2e9843c86cb479410d4361a76e086a1afc79d04350d769e0821a86b749ec10d43598ba644f21abc69704350d56312821a8697484c10d43439e2a086a19dced504350ce677b821a866f155c10d43358be2086a198c5ef04350ca62f6821a864b17ac10d43238bd2086a18fc5e704350c3e2ef821a861b170c10d430b8b7e086a17fc5a304350b662d0821a859b174c2e842cb8ba6125215ec5d30abd0ade166821a856b17d410d42b18912086a153c48704350a8e2e9855c851f17f410d42858bf6086a128c5f7043507fe2ff821a82bb18a40ae41dd848a202a0aec63113e504ae20a84191c4504a63cd8128816302c401989b681631dbc058812b12ae29bc4da875b0efe38cc99d8e3d138d04ae05881371c7a26d431e862925a216dc4d340b1912a4e7c01a4003816204ac1d680030436238424583af034e1a3c6b540b1801a4b62001c68f0066000c0ee815d04fe094410d8945001a19fc05881a71d8a273465940b19d9a30140ff400383ba000c0ae813d066625340588d428007086c0ec800d0c7249a42fc800284b7143c107415d8a663dcc13f800d265a4b1c0ae8355180a137c0d380670a26094492b894f097a33c47968cb28163246413f904b274630d400380b106ed094610d85af1246248448a862908f20ae412841d984fe0762128c1b91d6109360dc8ec282ff06040bf40038716000a0f6c07703d9021e8f5808681d3007c074417982f21cea11cc16f0471085e10b8c9884970e641e44247802639c211ac1b905a908ae24c82508437091c48f8a870372086c5448a6d148a40cc3bf8a851c66093452982c11c7a29fc5868a3284372a1c32c8235256a00cc4d88a3314a608ac45b821b148a18142cd92ed12a9091e5308a87123e091c19e8e3d24be06e45228a53080e29b2123ca870372091c11a813d148a037c5294247950e06e45198a890c8a0e7c09e84e5102e3bc42b4905284372a1c52989b103c629120ffc1a7129d03266a28c090306353204fc09f18c5006e00d819b0b7e3f9434191490c42032409d9069066641bc60b805c819316fc34186210036066c7f2914916023a3c114401b8192248c48c801b0ba63b5410d82b31ff2447c0dc83bb0bea035a00dc0c900361d5c055401b803607fa10dc7570192066c05581ff8192248c2c285bf0b9a0d74486892d073606e46a2401b8192248c00d85cb0436091c0ff82498c522482123c321019224543578921124624642c987870e7a4d6c3c287150c521ebc2a693cf1285086e0648919077617342e5891508f242e473f41ffa63e248a0dac64b1c55048e2e5812282cb2f0c5df84f91781058e0f38022828347bc12d41079d9a1d5a07ec23302ca35ca06acf17219a265c65940ad815a158c712407f80da10d4746406d857a24f2016ca2706ea2922008c011077600b40a0807f043601b40b1813680db0ef45db8d11049604da016c06d00f20eec19982f301fa01b4008913f24820b9c9a78eb7036a120c1238bbb1a52328462f8d1d01aa041c14281ff0d7200b44d984d10959091e0dc83bd24aa327462d816f209103f60368011077604ec07e83bd000e091c19d886b1931091e34783bb027601e40218e9521f2383a07ec06d00220eec07e824916fa0cca07ec0111a52000434783bb051e2eec03680fd048e2f2409b8c090b4606443e04247877634a45dd813b048e3e8468a421b84363c0a147c16f1f3e0322124c35b00f101b61dd8333049200041dd82b300da2ea44e4406d80220eec1248d2900020acc44081b51a9a0bcc5dd8ca100da12c44778c5f061e01fc68a8247026d092600883bb077a001c4078d7f0c8e1d4c251828e802335146958bbd04920a8c0dc83bb054e224c0088078854f34ac5de8249054606e4449926700f10a8e6ab8bbd07762d0c0b384a319ce191c3a9828f8a2609cc344800d1111078e2cd81b903c62ac2144c1b90001)))) (q (q (q (ReplayFast.packedGroup 6 0x3e00780230f45003e01180c9066600dc07e8029001e069c035400f846203f406480370666008c0408029001e03bc0bd8ce30aa2036c07940ef846203f406480370666008c040800f1a6d0206014808101de34dc0c18c0681df27649be8fe28103062c0c1818117ed01ae2848d36804703241998037004620b403580290102505407c926c810301ac01480c9004620b41998037034e49ba035c0c9004620b4199803701fa0cf40b780350066057c0948189027e0444077868919f230d465f8081029e1b3c36886c50d6a05e46ef92051bc612c40354023825a008c0afc18f025300cc0648333006e03ce3448d42811f023c22e9202804704b4094802301920ccc01b803302de0cf43448cf918fe30d40408d43031a3a44079412d8046032419980370052069c09680c9066600dc11881a71a861e0c34481eb05fe0fbc06d84350195008e07c80c9281604a424780290192502c19980371162069c93790cd0aee482c01181cd1a8504a60648333006e00d401481a702be502c07c8197025249ba0afc0291772432c096c22319c504a64b08f16822f31a48f440fd81fa045c0198688822f032419980371bc903f60d380c9066600dc69f40f9869a432c0b140c981921e0c9cf83e681930e2c06482e501f20c44388813f0ecd03e61c581e90191037e17f83a281930e2c02f80f9000e08c474a926901920eac01180292196253c07e80de81f30e2c17382311d2a49a410f81e702b6037e014894f20da2e343b340c980060ee415c80b080d3000c03c4043808641bc83482ca8087010c0148e3d00b7010c014801f076a016c034831f0b69016e02d80430052007c17b83b480d3016c146404380b605bc666894f02de037c0b7833300b601a41b1804307660d7c444406982de333402d8ec502de0ac402d8fa506be3154000405b8f061a2433b8323061e0ccc0348fef00b600a400f868880b718e40b7805b144217e43cf834d008501a619987830d120c8c034804300660d342aa8029022e2882034c073066618e43c186890cee0c8c064801f00520ecc02d806903da13d46668a2102021bca064c7830646032422e90810e9d038637886ef0db2002c62c906518ad03263c188810d1219dc1998639064645f415383890eae0bc425340b584f2066c01440398452069c01c409b805203249c880b5219603e426b4039872208a404d8079005200e4070881f219649c2082c02901220a7c7c1927081c30ccc03c839101c200dc0cb40fd80e63c5a070c229013603e49c88079007220b41c892710051037e18f805a815710ac07082ca814b05fc0c18bf281370e4405283ed013602aa069c21d0c29030e59981fe815702941f68d4c814b086403c409b80f208a40148f1d1e9220b486586fc80db085c107404b8052012c036809b1b1e02940ec80b0814b07644d1409b80520eac0b8406d80960cf46c7828c8097000c0b8404587ca4f4466d852280530114487802900960034490892310f64b641cc90031d9e1daa025c045066637a434481a71a85011649181b9008a2464014804b10f6069c34482d5071635cc09b90570f121b4c052891305061d5a014c0291221011601480451221014e1308a26808b248c0dc817d008a0e2c16a4045924606e409b90570f161a540d3891910f6011415f8d8f06fa05cc0038399046e0af4952903101f9011649181b9026e415c3c48693034e246443d86891ae601b421a83a9178e011404d8267268628f2022c9230372415c3c486d310f6076c49a4029808a030c19e89230372243c171802904de249430385e10add00a6022890f124606e4014891701560c2c029839906de1c3401b83c481570cf401489170c961e0c9b44029808a243c4918029216a1e1438a80d2805301144878923061600a4055839906de1dcc069c9191c722482014c045121e00a409b892312420a1c484822d070101164918029026e034c489859b07e2030c19e804504de2494126891d02be0cda022c029026e21ec491891312aa1e2436986930efe12443c387210b360112069c09701a6248c0dc8f4d0f121b4c349877f09221e1c3908597005204dc43d80458c72248c0dc891901be052c948816b12120414116891302522454022838082534d7c23a83d727e6140206fc9230372184c3ab8913122e037c48a40d3924606e47a6877f092238cc4928e6920f6052c3ab80a51231030e1248922805300a4492892312320e7c0dc80c30c06182497a877f0eb5030e491839f067e1e4421989150b6206e47de877f123a1244160812d20f5014e8e480aa8053248c12081a9005204a43c387850efe1bb437b8491121e014c0e286490186025a014c92312421e6c3c287150352246431481b9038600a4310863b0c9619243ec891d0cce195c06985450642025c1b884a11d1d00a649189210f361e24369833d12260b7401481db9e1a38ba0e1c241067a0e4a0d4c9230372246482b859d057e1e1c39e8347051505c63c1828c80a7248448e813705e606a402989231c9a1e1438a863f271e151419385c523ee1dfc24886f70c6206e448c8689099e0c2c0b881c312560db41cc8fe483870fd431a81c30de60b8417e41719246249c4a0817103b506a649181371c9a1e1438a863f271e151419385c523ee1e1c0dc81a91232133c4a0837107ea0f5c51e81c3089221ea0d4c2f3026e) (ReplayFast.packedGroup 6 0x126c25080f107de00bc46480890b5201dc0378285003e1232017c031036e10bc4248253050a074c4394027819e05bc18590d5065e434c09293050aaa4af40a992e10ac62324236810f09422c94736840100ba36e40568203019a00ec4448deb198a11546f780f7186e2d546fa4025802a0cec26f801300161924325800d0c420c2c1c982ff01321da4136809300320554013802521a6155495e8563063602bc1a5402780b2452409d831a804b137c185800b001a0e4c136864901320bfc310825d0166024c00c81c90c96004c0cf802509420f5400f918e804b0c6c834801f25b50066006864b0c9200a47c1927d034e0804012401589be002c006864b00f2004c324862106160b6404983ef002a00a47c1927d034e20040ae801907260264040802580ca44ea00cd0211112026a00ac4df05b20fbc18580930026002c324864b001a188430c8155002a0e4c00f801903aa0744013802521ae0a6200cc08906c9004e005800d0071002e1858683001618d428982d90616004c01c82dd05d20bac1f78015003208fc51181ee8033002c16c830b002600e416e83ef0c6a144c04881b2802718d428982d90c3e003c17782ed06a600640a8400b80160c2c34180390066008400781a7281600dc10b861080170b74270800b0616072c341400b808200bc005861f012e00fc44480130c72144c17582dd0c3e0c2c341849b171a1aa403c8051027a03942cf405186720c2c12980f10706024c3cf8a23037d00fe1848013029618e428982eb05ba187c18582ff06ae0ce41f7879f044a1a0c24d80cf0326007c1cc86a9013e01e402884e314ae28a401f8a5480a3349c15a833501ae358c26782ba808300bc00586390a260bac17482e105ba187c179830b094e1a0c19c911500f201041578e2b2136014412082ff06ae02741f78209234607c41ea816f019e016c12c83bb00fa025c00f8e650a5203ec04f809518e21e8463a409f94c628f453289a9145606c452640958972138c25a86a314ad01f664e8bcf1afa081408580e1058d016e1798315032e098c6bf83c1194203ec3f5405187262c82020c30b0c3e0b7431c851305c2002c2538683073201e488a814b005e2d9426d8041072649245908889062a351c1b5821d250a235409b80970b32144402885491c62290a028ca351f622a2a020c30b09520ba417586830c720bfc1ab809d00fa0b4c1ae80930a7a3a9c0748c0517622f3c02080971366295451a8a8b148e18bc0f1404182de09046be80410656025c0288239022901465fa8c9d021632941e983d91349010662e8239193d00fe314865a805f002c31c851305ba187c185821106020c0c25392bd029213843419115184e071c8349171042a426c4358889005e01e46a38d7f01422352017c05b26d9002e16e84e105ba0c2c005802f012a19ea017c30b05ba002c28b841b0c3e0ce41c18079007e00bc24b929a807f069c0c492d8805f0bfc117861f111249241928bad25b22e5c2508497175e078465088d51afe35240788d4b068200fc1068050801718e4289841b05d60ba4185857f0122009c1ef802f0016398c1b0400b818a18e428982eb05d2024401383df0afe0b7430f82f306161e7c96c816f1446065406781890326128424b81f9047e131c03c800b2416095a005d20f061619a404f81cd091a41a45e782030482120c0208c0f1a420f2c2928c9315da1a6c53182cf0e7206ec27b82591692002c438409f871a027c3b480d702d20592017c6390a26106c06282eb05d2024401383df0afe187c179830b16ea030c11f824106720cd419891d12362158c037807303f606b43bd879f25b2091c5d68195019e064c24b8d7d005e010404f8d5f00161a6a061c6390a260bac30f830b018503162bf86390a260bac174861f061648bc061ca230f3d02d631e8a3880d702d401084e10f4610ec21c803905ea009c0618075028a04fc03540c3804206845c780b48153341c061800680db003c03640a787260f241d9402189c2029c0d38021018a02a43548688815303140d38021015200e43098688818b069c01084350052032405480c5007205dc15283b68193069c01084350b0615f42778029016a2884865889701960a84064826b01b640e434440db8876162c2be8039072609dc91483130c3903260b081e5204e2222053c43b086a03240538029055e3c4c18c40a781de184c0d386890043008405380c98152044c01c40a79d8a00a2010c0291d8a008465988b1201e127c07980a901fe008421d900f0192029c8348d70819332cc1384021886a3d7c01040a9845610d42c1857d0052079406d838b02fa069c34480a9071e22c415580c9004232ca079c4ef0876009c8078f9d02423ca403a806b01df00e406dc1e5001e0e5a035c43b0c7206ac18d8823094d00860148d0d1eda28840908d0d00523db4510806b024e403c0ef848d00de1a9401080ff045603bc19886890c96012444f803906b6036c0f8406b9a1a049c2be85830e6a34347b6900f0dfa03cc344826b0c960124035822e81e70e3c01440ef805234347b68a210b06049c77982651ae50326140889709c23d7c1c340a59b1e1efc4a98006810316142c58fcb0aca11a2035c00f00710196052817f194500ee035803b13a20efc032406b80d613e44b1406b9992365c61d8daf1922374a011c3b1009d)) (q (ReplayFast.packedGroup 6 0x38cc031800b135629bc31e8689051a0e7c1168ea9034616dc1c08a4e801700e431c8067019e167c010800500223b3400a86a5001647c49c885f91ad635a433b827b1aa5002e06781a7019e00840338ecd0016253a00ac0cf0042019c93e803f0246192400a402d893632ca013c01108e6009c01692bd0936138486a912f008e15f42c18689011a0a3a016c027092e4af401e816f0022137c24d815902b64c140c48187030a4354897803904fa2e9c2aa8689037a092c6204027807a05bc00884730d12009c016849b02b6009424b8d5b051a0bcc6358bc70482110451380fb195e064c0c88b911aae1efc60a839b016d00b601380110d1233bc00c849b1e89009e01e801100820044344803d004e11cc0ad924921364ea400c8025092e3f74038806f055e037c23e808d005a05d2020c68909c2432c0128f3703320b7425f82ae807b00f40088021034e00a4344802502261dd4119403d834e004400c849b00521a240128671022623fa013c01108e6126c00c8049004e00f40108051233a0abc7158f37169a01fc40281490082002c012405180a200e400792d505a90146024803d0042126c089804109b6137c26580511f42093a028c0210296006483f8052807b006424d849714de132c01a813d147e29c42cd805109c2056413e803d14d64e6402c85450a920dc4534405994de24045384051803200d426f82dd0dfa12fc947402788e6004402480190936125c24c8051004213843ab8035027a15f42c5858305ba06cc26c808d202a12fc081829301a20e7401383cd0ac501461b184730022012424b84df00a200a402c834d069e1a240128233088a467202cc4df029611cc00880190996014e0148a6f0ae628fc538859b0c5219843bf8e330922016c535805300b21e4c5394053816a2aac02990351ef613cc54f405b94de29c49cc80591d822aaa02cca71102a1d8c4d5835712dd014e55592f3153101461b1801914de00d409e8ea302b2023451f8a7104fa166c31486610efe38cc00c8a6f14e20e4c53983571022104a024c019092e29bc86a912f00921a2404681a70aaa08641c384e102b206240c38a7114e609f41f588111355012611a8a70808f00640108553006901169508394808300a400c8141010a022c756401188e600442e5914f007f10d42e580050176000c3ab8039272218e408080491cf6251405e907c80230014008858f0009004623e801080772cdc0b38be4806f3b348214019917622c403c8019001e04da00cc24100f200dc0dc80191c7a123c456822f0b6e13a431d8e4a806f01e40078137003200a40dc800b116200dc276824311ae101c46740198032001445e4019803201a447d8131001e01e201bce3d02ae00a200cc037003201e400188bc806f01a46c7401980320a22018c0450a46334c2588e18805f000402f8216804f08740fa402580da00e200fcc6d11ea07fa00dc25f25c1004e1ed800f076d0036014800d00262a3c1d28a7109da4e943cb8693267a2922006c01300520a2400d800c803301e432e864311320e2c09b400d8052004c2c981b9001a173c33287890d2629cc41b88330cb22a34023822715060b04533400d802600a400c81b9003e29640068a72803f0a24014801b874a3edc3ba80208033004c0d38029151e2bfc53840138016004c01b82ac8027001400c8a6f00263dcc52d8003128a0a340d382751ade35d47df8d731086041c8e78c9280330bec00240158016398a009c013000a002c19e8029034e01e41b4814d000233bc14e807b24fa35bc0338fbf1ae6100c3528d65137635aa009c029000a002c001805304fe0e841d98fb68023284c51f400d8b2611e42758afa80171a243c180058616002c006864b0c92004433b80130762007c01c8005036a0abc9b683cf05ae125c17f8fdd22ba0942002c00b0c96004c09e800d0072004433b801f07621924310800500ea01cc686810f078632cc970806110d20c6a002c00b001a192c0098079002219dc00f83b10c920014270857d07ba00548698555068a3a641e1401582da023c4af8198800b004400586770026192c0068039003e0ec40b78649172e137c0ca8159031205540b6920b000a006400a88451df207cc1f48c548033186429d91710fbe0ca4290803121ea095462a401586160054215837b0519005601c840107ee48a414640058942108c241848d00de03b40fb80048027002c00886770c9600340098015024e0ecc0148039108600840d384df06ae3154444927127220a6c3a783c720f90056009800b001a00441d9861900ea00e44218021034e043c26f84a706ae0f8c62a888905b204141f740138016004433b864b001a188418588810026050c01c80211d1e0c6c26f826d18a9004e05c849b0072029c747401180221d5c005800d0c9601e400986490c42186401084e1019e162c21d80151b4a0264305914900320674865808f018e0abc1544019a1aa434c95e83450272129c169831b23a20e7200ac0210036434c2aa92bd25c2028c0878b588023002c00680790c920c2c26f80250022069c04d888905fe026404980188023009419d80130016192c3108155002201648a4813b1d1d00460058621001a192c324801309be0054012802702aa033c0ac833b033e432c017831d1d1e220407883ef00620042017c0cf0c920034310830b021e) (ReplayFast.packedGroup 5 0x9c05f8031077e020a018d0c11eb2037402740278002004400e8d8f0016382c7028983002e11f423c90d5058228ea00ec00d02de003c02582808023003401a86390002061c00e800f05ce004486a912f0dca12ec04689e101490046000801d001e47b46c7800d030e01340c48185006a009c537881d00aa12a421f8017257a155428c82df1d72001c0088cd7058606bc0978dde804f003400e800f000206246c78983257a155404182df052d0076000802721a60072013c00d0002061c0c48185006a05bc6c790d5257a44bc046828d0aaa43047ac804f0232033405f81f1188100760068001030e06146c78027003a1efc015c4c500620122013c00b001a00040c38189030a00d40b78d8f02ea0aec95e88c704d20b3c83592e1062e04fc84b899f1cda3a64084401d801a00040c2801d1b1e42641e8843900164af404180350c720e4c2aa8027060e129a013c00d006a18e42898001257a061c0c48d8f004e0c6c09f84a11d3201747ee83850021009e13682d10a720b3200ec00b001a00040c38e15031200d431c8d8f2526453c86c85850b8e00741f983d10c9e0d6410882a30022020a00ec00121b200340ac8189006a363c0e481ab047a020c00b8010801b069c000c01d001e000c6c7800d004e0084015834d20b60002015c0270052003400e80031b1e003c33682332196403c3388d57074a011a006c027003a000c6c7800f00522bfc00682da804f0074007816f00961e8a00ec7830016007465980271ad500764a5800b0f0600ac0148d7309ce00f4905805100b2253c119801d052a02ac0218f8d14c501663c1802b01aa002a028c49b00c100f6659803d1ad500ae3c1800b0056065402c805b1966355c02880be80b71e0c02d405980561e0c060805b0f06002c3528cb280571e0c02d802b00b235ba015c00b0f06016c659802b00722e348a48d57258e1a9414884c1271a02fa02cc00b0f06016c659802b2416137c03290d100b101960058cb3094200e40b7819f00963f746578bc70d4a0ed413f8e670692107416482cb000e0e140738c1480571e0c6358065095200ac11c8cae805700e43c1805b001618e4659920b1ade01940fe8c6b026630545e3802b131601340b786a5094e112c148837307f246fc2608367000e1acc690811d1ae901963c1805b001632cc6b78c6b1ae6018c65783492379018e258823880b7126c02d8061804e19c46b5808d1dd5016e013920b1ad5016603d8053817e2b82028ce4901761d02024c46b1499011e1c9800314e5010608680d0807f069400ac2ff075e396c06f401183fe001c1df8e0a8017002c5388a7314de28b41ba90410efe))) (q (q (ReplayFast.packedGroup 4 0xe5c1738eef1b4a002c00180210d124af42aa924b031a063c5f4897f154202c40038bf1156a018c4c790d5095208e2005c0030012002c90f9045002e0e5c1c982e70006000401080330426492c344801f20da0c6c4de838709c1005e7778001002e4034444800505a9005e01a8020801f000c1da80bf16bd002e3448f408007008424d80350002005c00281b309c20104250857d0b060f34344800302da00b41c3825103fa002c1108563001e492c03882d68007138421d858b0eae00d40d9800123b2015c18980030382480c196819903fa452200bc13f1d3202bc0008011800a1384006c689070d00260008004800700d402280018002000c17d800a8003000485f8011003a003401a8d8f00020a3495e80091d3204fc0d9801a801300048698011003a363c146800d006a009c0c7818d076a08b400490d52182023417a817504e60464877811700760de40694009801a0004013818f002200741da8d8f051a00f4026818d000e434c95e800b02de020c0048031118e2a3c16285930cca1e1c39e80430a8a005c9ad8e810a6e00aa021c007041602a40d78cd7025625f409a84b101ea388c7c4865110f100f6949800c8013363c7108cdd189a389c4e987f500120e9c70d403189ca13a43bb8a4c804f363c0038001257a004400e828d0016) (ReplayFast.packedGroup 3 0x3c5c2c6830d00ea01cc26f8207094e0b6414c83e2800f004c1dc4003800e002c0d3803505ca000c0008005076a003474c912f027201aa006c007001600047778381068a0042001c00b034e00d431c8eef00020c3400382b721a60d5c17f800301c609dc0eb90f7001a3d64253400d8002001c15b800b034e0d5c06e80eb00460032005c00b004200d431c8001000e0bfc77780031c2e003c1d68277060a073c0eb80d109de040c08d811f06fe1fcc1bb84dc801f001c00082ff1dde385c28b800900161cd4006400b800e008401a926900020adc0028007000600041de800f017e021c06c40078016413c00b83930012)) (q (ReplayFast.packedGroup 2 0x3a6401f828c80171a24001800913b2000409281a7051a06241a180bf1c1232247038063199d00260048689051a000400184df06ae014a003c007001609bc3448d5680170edc003c6890002002c00380010006002c1a6802e80170094001800100be0d4493382e70c7200a43368233201e43342a880370476) (q (ReplayFast.packedGroup 1 0x1a005c0030012056c0d340098002001400480390002002c0a3920521a615543448e9921820054146400b8016002409f80390002434c2aa8689015e) (ReplayFast.packedGroup 0 0xc80090006056c0058001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27183 : (runProg 6 (evenMask 217) (s27183,get4 s27183 0) p27183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h32 h64 h78 h91 h96 h106 h109 h110 h111 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s27183 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4242 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z5356 u102 102) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z6923,Z1816,Z1816⟩,⟨Z2911,(R (R Z7767 u64 64) u111 111),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4748 u78 78) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1130,(R (R (R Z5501 u27 27) u91 91) u126 126),Z1130,Z1130⟩,⟨Z2050,Z7128,Z2050,Z2050⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u65 Z430 65),Z4912,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R Z5864 u126 126),Z1316,Z1316⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7361 u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3593⟩,⟨⟨Z724,(R Z5112 u124 124),Z724,Z724⟩,⟨(R u32 Z1516 32),Z6602,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u117 Z2742 117),(R Z7530 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4344 u27 27) u91 91) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5409 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),(R Z6970 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2938 121),(R (R Z7841 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z251,(R Z4793 u78 78),Z251,Z251⟩,⟨Z1172,(R Z5556 u124 124),Z1172,Z1172⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7192 u16 16),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3357⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4963 u27 27) u91 91) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1394,Z6114,Z1394,Z1394⟩,⟨Z2607,(R Z7418 u16 16),Z2607,Z2607⟩,Z3675⟩,⟨⟨(R Z757 u111 111),Z5199,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1561 32),(R Z6710 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u117 Z2780 117),(R Z7624 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4472 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R (R (R Z5448 u27 27) u91 91) u102 102),Z1076,Z1076⟩,⟨Z1937,(R Z7008 u64 64),Z1937,Z1937⟩,(R u57 Z3002 57)⟩,⟨⟨Z327,(R Z4822 u78 78),Z327,Z327⟩,⟨Z1198,(R (R Z5689 u102 102) u112 112),Z1198,Z1198⟩,⟨Z2235,Z7250,Z2235,Z2235⟩,Z3422⟩,⟨⟨(R u68 Z586 68),Z5023,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,(R Z6310 u16 16),Z1470,Z1470⟩,⟨Z2663,(R Z7442 u16 16),Z2663,Z2663⟩,Z3759⟩,⟨⟨Z859,(R (R Z5255 u102 102) u124 124),Z859,Z859⟩,⟨(R u32 Z1617 32),(R Z6788 u16 16),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2835 117),(R Z7677 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4098⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4604,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z5477 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2010,(R Z7073 u16 16),Z2010,Z2010⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R Z4885 u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R Z5798 u112 112),Z1235,Z1235⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z7295 u16 16),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,Z3498⟩,⟨⟨(R Z646 u78 78),Z5079,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1499 u125 125),Z6450,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2715,(R (R Z7471 u16 16) u111 111),Z2715,Z2715⟩,Z3828⟩,⟨⟨Z916,Z5309,Z916,Z916⟩,⟨(R u106 Z1746 106),(R Z6855 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2894,(R Z7724 u111 111),Z2894,Z2894⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z5370 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z6936 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2918 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4754 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1136,(R (R Z5505 u27 27) u91 91),Z1136,Z1136⟩,⟨Z2066,(R Z7144 u64 64),Z2066,Z2066⟩,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R Z462 u42 42),(R (R Z4922 u27 27) u91 91),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1322,(R (R Z5869 u124 124) u126 126),Z1322,Z1322⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7391 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3613⟩,⟨⟨Z734,(R (R Z5135 u102 102) u124 124),Z734,Z734⟩,⟨Z1520,Z6622,Z1520,Z1520⟩,⟨(R u117 Z2748 117),Z7567,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3878⟩⟩,⟨⟨⟨Z35,(R (R Z4356 u27 27) u91 91),Z35,Z35⟩,⟨(R u53 Z1032 53),(R (R Z5420 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R Z6979 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2947 57),(R Z7848 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1177,(R (R Z5570 u112 112) u126 126),Z1177,Z1177⟩,⟨Z2189,(R Z7196 u16 16),Z2189,Z2189⟩,Z3375⟩,⟨⟨(R Z545 u91 91),(R Z4972 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1409,(R Z6166 u64 64),Z1409,Z1409⟩,⟨Z2613,(R Z7424 u16 16),Z2613,Z2613⟩,Z3689⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5213 u27 27) u91 91),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1569,Z6721,Z1569,Z1569⟩,⟨(R u53 Z2807 53),Z7643,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4506 u102 102) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R (R (R Z5452 u27 27) u91 91) u102 102) u126 126),Z1090,Z1090⟩,⟨(R Z1949 u46 46),(R Z7028 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z3036 121)⟩,⟨⟨Z332,(R (R Z4838 u78 78) u102 102),Z332,Z332⟩,⟨Z1209,(R (R Z5706 u102 102) u124 124),Z1209,Z1209⟩,⟨(R (R Z2241 u105 105) u111 111),Z7259,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,Z3428⟩,⟨⟨(R u68 Z592 68),(R Z5041 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,(R Z6326 u16 16),Z1474,Z1474⟩,⟨Z2668,(R Z7447 u16 16),Z2668,Z2668⟩,Z3780⟩,⟨⟨Z887,(R Z5266 u126 126),Z887,Z887⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6795,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u117 Z2845 117),Z7690,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4654 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1118,Z1118⟩,⟨(R Z2024 u111 111),(R Z7080 u16 16),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3211⟩,⟨⟨(R u68 Z377 68),(R (R Z4891 u78 78) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R Z5812 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2409,(R Z7301 u16 16),Z2409,Z2409⟩,Z3505⟩,⟨⟨Z669,(R (R (R Z5090 u27 27) u91 91) u102 102),Z669,Z669⟩,⟨(R u32 Z1503 32),Z6493,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u53 Z2721 53),(R (R Z7476 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩,⟨⟨(R Z941 u27 27),(R (R Z5318 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1787,(R (R Z6882 u64 64) u111 111),Z1787,Z1787⟩,⟨Z2899,Z7735,Z2899,Z2899⟩,(R Z4182 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4303 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z5388 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R (R Z6943 u16 16) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2926 57),(R Z7817 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4764 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R Z5523 u102 102),Z1156,Z1156⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z7172 u64 64),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3331⟩,⟨⟨(R Z487 u78 78),(R (R Z4952 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1329,Z5990,Z1329,Z1329⟩,⟨Z2574,(R Z7399 u16 16),Z2574,Z2574⟩,Z3620⟩,⟨⟨Z742,(R Z5163 u126 126),Z742,Z742⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z6642 u111 111),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2754 53),(R Z7577 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4364 u27 27) u91 91) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5426 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z6985,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2953 57)⟩,⟨⟨Z301,(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),Z301,Z301⟩,⟨Z1181,(R Z5586 u126 126),Z1181,Z1181⟩,⟨Z2196,Z7204,Z2196,Z2196⟩,Z3384⟩,⟨⟨(R u4 Z560 4),(R (R Z4995 u102 102) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6214,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2639,(R (R Z7431 u16 16) u111 111),Z2639,Z2639⟩,Z3726⟩,⟨⟨(R u1 Z814 1),(R (R Z5218 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,Z6740,Z1599,Z1599⟩,⟨(R u53 Z2817 53),Z7655,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4528 u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1101,(R (R Z5458 u27 27) u91 91),Z1101,Z1101⟩,⟨Z1986,(R Z7038 u16 16),Z1986,Z1986⟩,Z3072⟩,⟨⟨(R u4 Z340 4),(R (R Z4848 u78 78) u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1218,Z5721,Z1218,Z1218⟩,⟨Z2250,(R Z7275 u111 111),Z2250,Z2250⟩,Z3446⟩,⟨⟨(R Z621 u45 45),(R (R Z5058 u27 27) u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1481,(R (R Z6346 u16 16) u64 64),Z1481,Z1481⟩,⟨Z2680,(R (R Z7452 u16 16) u64 64),Z2680,Z2680⟩,Z3789⟩,⟨⟨Z899,(R Z5294 u112 112),Z899,Z899⟩,⟨(R u65 Z1689 65),Z6819,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2857,(R Z7696 u64 64),Z2857,Z2857⟩,(R (R Z4129 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4682 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R (R (R (R Z5492 u27 27) u91 91) u112 112) u126 126),Z1122,Z1122⟩,⟨(R Z2029 u111 111),(R Z7092 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4896 u78 78) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R Z5849 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2419,Z7310,Z2419,Z2419⟩,Z3547⟩,⟨⟨Z716,(R (R Z5096 u27 27) u91 91),Z716,Z716⟩,⟨Z1508,(R Z6530 u64 64),Z1508,Z1508⟩,⟨(R u53 Z2729 53),(R (R Z7486 u16 16) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩,⟨⟨(R Z964 u91 91),(R (R Z5323 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,(R Z6900 u64 64),Z1799,Z1799⟩,⟨Z2903,(R Z7747 u64 64),Z2903,Z2903⟩,(R (R Z4196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4328 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z5403,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z6958 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2930 121),(R Z7826 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z244,(R (R (R Z4784 u27 27) u78 78) u91 91),Z244,Z244⟩,⟨Z1162,(R Z5535 u112 112),Z1162,Z1162⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z7188 u16 16),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3351⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4959 u27 27) u91 91) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1337,(R Z6042 u16 16),Z1337,Z1337⟩,⟨Z2585,(R Z7411 u16 16),Z2585,Z2585⟩,Z3644⟩,⟨⟨(R Z753 u111 111),Z5183,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1553,(R Z6670 u64 64),Z1553,Z1553⟩,⟨(R u53 Z2760 53),Z7600,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4368 u27 27) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5430 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7000 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z306,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z306,Z306⟩,⟨(R u32 Z1191 32),(R Z5662 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2208,Z7238,Z2208,Z2208⟩,Z3412⟩,⟨⟨(R u68 Z577 68),(R Z5005 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6294 u16 16),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2656,(R Z7436 u16 16),Z2656,Z2656⟩,Z3753⟩,⟨⟨(R u65 Z845 65),(R Z5228 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6782 u16 16),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2821 53),Z7667,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4078⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4548 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R (R Z5463 u27 27) u91 91),Z1107,Z1107⟩,⟨Z2003,(R Z7069 u16 16),Z2003,Z2003⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z353 4),(R Z4858 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1230 u96 96),(R Z5734 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2270 106),(R Z7284 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3491⟩,⟨⟨(R u109 Z640 109),Z5072,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R Z1495 u125 125),Z6370,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2699,(R (R Z7465 u16 16) u111 111),Z2699,Z2699⟩,Z3806⟩,⟨⟨Z911,Z5299,Z911,Z911⟩,⟨Z1724,Z6839,Z1724,Z1724⟩,⟨(R Z2881 u64 64),(R Z7704 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4725 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1126,Z1126⟩,⟨Z2038,Z7108,Z2038,Z2038⟩,Z3246⟩,⟨⟨(R u65 Z418 65),(R (R Z4902 u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R Z5858 u126 126),Z1302,Z1302⟩,⟨Z2459,(R Z7352 u64 64),Z2459,Z2459⟩,Z3581⟩,⟨⟨Z720,(R (R (R Z5100 u27 27) u91 91) u126 126),Z720,Z720⟩,⟨(R u32 Z1512 32),Z6562,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u117 Z2737 117),Z7501,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3863⟩,⟨⟨(R Z969 u91 91),Z5331,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,Z6908,Z1808,Z1808⟩,⟨Z2907,(R Z7756 u111 111),Z2907,Z2907⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4254 u27 27) u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R (R Z5360 u102 102) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z6931 u64 64),Z1817,Z1817⟩,⟨(R u57 Z2914 57),(R Z7768 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4751 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1131,(R (R Z5502 u27 27) u91 91),Z1131,Z1131⟩,⟨Z2052,Z7131,Z2052,Z2052⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R Z436 u105 105),(R Z4918 u124 124),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1317,Z5865,Z1317,Z1317⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7367 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3594⟩,⟨⟨Z725,(R Z5113 u126 126),Z725,Z725⟩,⟨Z1517,Z6606,Z1517,Z1517⟩,⟨(R u117 Z2744 117),(R Z7556 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4346 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z5412 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z6972,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2943 121),(R Z7842 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z254,(R Z4794 u78 78),Z254,Z254⟩,⟨Z1174,(R Z5557 u126 126),Z1174,Z1174⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z7193 u16 16),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3359⟩,⟨⟨Z541,(R (R (R Z4964 u27 27) u91 91) u126 126),Z541,Z541⟩,⟨(R u32 Z1405 32),Z6126,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2608,(R (R Z7420 u16 16) u111 111),Z2608,Z2608⟩,Z3682⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5208 u27 27) u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1562 32),(R Z6716 u16 16),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2783 117),(R (R Z7631 u64 64) u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4486 u102 102) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R (R (R Z5449 u27 27) u91 91) u102 102),Z1082,Z1082⟩,⟨Z1940,(R Z7015 u64 64),Z1940,Z1940⟩,(R u57 Z3010 57)⟩,⟨⟨Z328,(R (R Z4823 u78 78) u124 124),Z328,Z328⟩,⟨(R u32 Z1200 32),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2236 u105 105) u111 111),Z7252,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,Z3424⟩,⟨⟨(R u68 Z587 68),Z5024,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,(R Z6318 u16 16),Z1471,Z1471⟩,⟨Z2665,(R (R Z7443 u16 16) u64 64),Z2665,Z2665⟩,Z3762⟩,⟨⟨Z864,Z5259,Z864,Z864⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z6790 u16 16) u111 111),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2836 117),(R Z7679 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4104⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4616 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1115,Z1115⟩,⟨Z2013,(R Z7076 u16 16),Z2013,Z2013⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z5800 u112 112) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2406,(R Z7296 u16 16),Z2406,Z2406⟩,Z3500⟩,⟨⟨Z657,(R Z5081 u112 112),Z657,Z657⟩,⟨Z1500,Z6462,Z1500,Z1500⟩,⟨(R Z2716 u124 124),(R Z7472 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3829⟩,⟨⟨Z917,(R (R Z5313 u27 27) u91 91),Z917,Z917⟩,⟨(R Z1761 u102 102),Z6858,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2895,(R Z7726 u64 64),Z2895,Z2895⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z5371 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R Z6937 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2920 57),(R Z7796 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4756 u78 78) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R (R (R Z5506 u27 27) u91 91) u124 124) u126 126),Z1137,Z1137⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z7162 u64 64),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z464 u42 42),Z4926,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1325,(R (R Z5872 u124 124) u126 126),Z1325,Z1325⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7396 u64 64) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩,⟨⟨Z736,(R (R Z5136 u102 102) u126 126),Z736,Z736⟩,⟨Z1531,(R Z6626 u64 64),Z1531,Z1531⟩,⟨(R u117 Z2751 117),Z7568,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5422 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z6981 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2948 57),(R (R Z7852 u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1178,(R Z5571 u112 112),Z1178,Z1178⟩,⟨Z2190,(R Z7197 u16 16),Z2190,Z2190⟩,Z3376⟩,⟨⟨(R u4 Z548 4),Z4973,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1412 32),(R Z6174 u16 16),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2623,(R Z7425 u16 16),Z2623,Z2623⟩,Z3690⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5215 u27 27) u91 91) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1593,(R Z6733 u16 16),Z1593,Z1593⟩,⟨(R u53 Z2808 53),Z7646,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4512 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R (R Z5453 u27 27) u91 91) u102 102),Z1093,Z1093⟩,⟨Z1977,(R Z7030 u64 64),Z1977,Z1977⟩,(R u121 Z3037 121)⟩,⟨⟨Z333,(R (R (R Z4842 u78 78) u102 102) u112 112),Z333,Z333⟩,⟨Z1211,(R Z5718 u112 112),Z1211,Z1211⟩,⟨Z2242,Z7260,Z2242,Z2242⟩,Z3430⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨Z1475,(R Z6330 u16 16),Z1475,Z1475⟩,⟨Z2669,(R Z7448 u16 16),Z2669,Z2669⟩,Z3784⟩,⟨⟨Z888,(R Z5278 u112 112),Z888,Z888⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z6796,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u117 Z2846 117),Z7691,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4658 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1119,Z1119⟩,⟨(R Z2025 u111 111),(R (R Z7081 u16 16) u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z4893 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R Z5814 u124 124) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2410,(R Z7302 u16 16),Z2410,Z2410⟩,Z3506⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5091 u27 27) u91 91),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u32 Z1504 32),Z6494,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u53 Z2722 53),(R (R Z7478 u16 16) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3837⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5320 u27 27) u91 91) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1788,(R Z6883 u64 64),Z1788,Z1788⟩,⟨Z2900,(R Z7738 u111 111),Z2900,Z2900⟩,(R Z4183 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4314 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z5397 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z6944 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2927 57),(R Z7820 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4766 u78 78) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R Z5528 u102 102),Z1158,Z1158⟩,⟨(R Z2081 u112 112),(R Z7173 u16 16),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3337⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4954 u27 27) u91 91) u102 102),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1331,Z5998,Z1331,Z1331⟩,⟨Z2576,(R Z7400 u16 16),Z2576,Z2576⟩,Z3633⟩,⟨⟨Z743,(R Z5174 u112 112),Z743,Z743⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z6662 u111 111),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2755 53),Z7586,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4365 u27 27) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5427 u27 27) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),Z6986,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2955 57)⟩,⟨⟨Z302,(R (R (R Z4807 u27 27) u78 78) u91 91),Z302,Z302⟩,⟨Z1182,(R Z5654 u102 102),Z1182,Z1182⟩,⟨Z2198,Z7220,Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u4 Z561 4),(R (R Z4999 u102 102) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6222 u111 111),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2646,(R (R Z7433 u16 16) u64 64),Z2646,Z2646⟩,Z3727⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6749 u16 16),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2818 53),(R Z7657 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4536,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R Z5460 u27 27) u91 91),Z1103,Z1103⟩,⟨Z1995,Z7043,Z1995,Z1995⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z4852 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1221,(R Z5722 u124 124),Z1221,Z1221⟩,⟨(R Z2264 u42 42),(R Z7277 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3456⟩,⟨⟨Z637,Z5062,Z637,Z637⟩,⟨Z1484,Z6354,Z1484,Z1484⟩,⟨Z2681,(R Z7455 u16 16),Z2681,Z2681⟩,Z3797⟩,⟨⟨Z901,(R (R Z5296 u112 112) u126 126),Z901,Z901⟩,⟨(R u65 Z1698 65),(R Z6828 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2859,Z7699,Z2859,Z2859⟩,(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4683 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R (R (R Z5493 u27 27) u91 91) u112 112),Z1123,Z1123⟩,⟨Z2030,Z7097,Z2030,Z2030⟩,Z3237⟩,⟨⟨(R u1 Z392 1),(R Z4897 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5852 u112 112) u126 126),Z1288,Z1288⟩,⟨Z2420,Z7333,Z2420,Z2420⟩,Z3550⟩,⟨⟨Z717,(R (R Z5097 u27 27) u91 91),Z717,Z717⟩,⟨Z1509,Z6538,Z1509,Z1509⟩,⟨(R u53 Z2732 53),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩,⟨⟨Z966,(R (R (R Z5324 u27 27) u91 91) u124 124),Z966,Z966⟩,⟨Z1802,(R Z6902 u16 16),Z1802,Z1802⟩,⟨Z2904,Z7749,Z2904,Z2904⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4336 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z5404,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6961,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2932 121),(R (R Z7831 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z248,(R Z4785 u78 78),Z248,Z248⟩,⟨Z1163,(R Z5539 u124 124),Z1163,Z1163⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7189 u16 16),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3352⟩,⟨⟨Z520,(R (R Z4960 u27 27) u91 91),Z520,Z520⟩,⟨Z1338,Z6070,Z1338,Z1338⟩,⟨Z2598,(R Z7412 u16 16),Z2598,Z2598⟩,Z3645⟩,⟨⟨(R Z754 u111 111),Z5189,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1555 32),(R Z6678 u111 111),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2761 53),(R Z7602 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨Z88,Z4380,Z88,Z88⟩,⟨(R u117 Z1067 117),(R (R (R Z5443 u27 27) u91 91) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7003,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,Z2999⟩,⟨⟨Z315,(R (R (R (R Z4811 u27 27) u78 78) u91 91) u126 126),Z315,Z315⟩,⟨Z1195,(R Z5676 u102 102),Z1195,Z1195⟩,⟨Z2223,Z7239,Z2223,Z2223⟩,Z3413⟩,⟨⟨(R u68 Z580 68),Z5008,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6298 u16 16),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2659,(R Z7438 u16 16),Z2659,Z2659⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R Z5247 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1607 32),(R Z6783 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2822 53),(R Z7670 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4080⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4552,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R (R Z5474 u27 27) u91 91) u112 112),Z1108,Z1108⟩,⟨Z2004,(R Z7070 u16 16),Z2004,Z2004⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4873 u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R (R Z5736 u112 112) u126 126),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2272 106),(R Z7286 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3493⟩,⟨⟨(R u109 Z641 109),(R (R Z5073 u27 27) u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1496 u125 125),(R Z6398 u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2704,(R (R Z7467 u16 16) u64 64),Z2704,Z2704⟩,Z3823⟩,⟨⟨Z913,(R Z5300 u124 124),Z913,Z913⟩,⟨Z1735,Z6842,Z1735,Z1735⟩,⟨(R Z2883 u64 64),Z7712,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4154⟩⟩,⟨⟨⟨Z175,(R (R (R Z4736 u27 27) u78 78) u91 91),Z175,Z175⟩,⟨Z1127,(R (R (R Z5497 u27 27) u91 91) u126 126),Z1127,Z1127⟩,⟨Z2042,(R Z7117 u64 64),Z2042,Z2042⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R Z4903 u78 78) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5859,Z1305,Z1305⟩,⟨(R (R Z2475 u46 46) u64 64),Z7353,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3585⟩,⟨⟨Z721,(R (R Z5101 u27 27) u91 91),Z721,Z721⟩,⟨(R u32 Z1513 32),(R Z6566 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u117 Z2738 117),Z7510,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩,⟨⟨Z970,(R Z5333 u112 112),Z970,Z970⟩,⟨Z1813,(R Z6914 u111 111),Z1813,Z1813⟩,⟨Z2908,(R Z7758 u64 64),Z2908,Z2908⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4258,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z5361 u102 102) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R Z6934 u16 16),Z1818,Z1818⟩,⟨(R u57 Z2916 57),(R Z7786 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4752 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R (R (R Z5503 u27 27) u91 91) u124 124),Z1134,Z1134⟩,⟨Z2053,(R Z7134 u111 111),Z2053,Z2053⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨Z440,(R Z4919 u126 126),Z440,Z440⟩,⟨Z1319,(R (R Z5866 u124 124) u126 126),Z1319,Z1319⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3595⟩,⟨⟨Z732,(R Z5129 u102 102),Z732,Z732⟩,⟨Z1518,Z6610,Z1518,Z1518⟩,⟨(R u117 Z2745 117),(R Z7558 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4350 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5416 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z6975,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7846 u111 111),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4796 u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1175,(R Z5566 u112 112),Z1175,Z1175⟩,⟨(R u106 Z2182 106),(R Z7194 u16 16),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3372⟩,⟨⟨(R Z543 u91 91),(R (R Z4965 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1406 32),Z6130,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2610,(R (R Z7422 u16 16) u64 64),Z2610,Z2610⟩,Z3683⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z5210 u27 27) u91 91) u102 102),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u32 Z1563 32),Z6717,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u117 Z2786 117),Z7641,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4498 u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R (R Z5450 u27 27) u91 91) u102 102),Z1087,Z1087⟩,⟨(R Z1945 u46 46),(R Z7021 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z3011 57)⟩,⟨⟨Z329,(R (R Z4824 u78 78) u126 126),Z329,Z329⟩,⟨(R u32 Z1202 32),(R (R Z5692 u102 102) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7254 u111 111),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3425⟩,⟨⟨(R u68 Z589 68),(R Z5026 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1472,(R Z6322 u16 16),Z1472,Z1472⟩,⟨Z2666,(R Z7444 u16 16),Z2666,Z2666⟩,Z3763⟩,⟨⟨Z882,(R Z5261 u112 112),Z882,Z882⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6791 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u117 Z2843 117),(R Z7681 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4106⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4620,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R (R Z5479 u27 27) u91 91) u126 126),Z1116,Z1116⟩,⟨Z2016,(R Z7077 u16 16),Z2016,Z2016⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4889 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R Z5801 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2407,(R Z7297 u16 16),Z2407,Z2407⟩,Z3501⟩,⟨⟨Z658,(R Z5086 u126 126),Z658,Z658⟩,⟨(R u32 Z1501 32),Z6486,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2717 u124 124),(R (R Z7473 u16 16) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3830⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5315 u27 27) u91 91) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,(R Z6873 u64 64),Z1765,Z1765⟩,⟨Z2896,(R (R Z7731 u64 64) u111 111),Z2896,Z2896⟩,(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z5384,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R Z6940 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2921 57),(R Z7807 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4761 u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1143,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1143,Z1143⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7166 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u106 Z476 106),Z4933,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1326,Z5923,Z1326,Z1326⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7397 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩,⟨⟨Z737,Z5139,Z737,Z737⟩,⟨(R (R Z1547 u78 78) u96 96),Z6630,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7575 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4359 u27 27) u91 91) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z6982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2950 57)⟩,⟨⟨Z281,(R (R (R Z4802 u27 27) u78 78) u91 91),Z281,Z281⟩,⟨Z1179,(R (R Z5584 u124 124) u126 126),Z1179,Z1179⟩,⟨Z2194,(R (R Z7199 u16 16) u111 111),Z2194,Z2194⟩,Z3380⟩,⟨⟨(R u4 Z554 4),Z4975,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1413 32),Z6202,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2634,(R Z7428 u16 16),Z2634,Z2634⟩,Z3691⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5216 u27 27) u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1594,Z6734,Z1594,Z1594⟩,⟨(R u53 Z2809 53),(R Z7651 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4520,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,(R (R Z5455 u27 27) u91 91),Z1098,Z1098⟩,⟨Z1982,(R (R Z7035 u64 64) u111 111),Z1982,Z1982⟩,(R u121 Z3039 121)⟩,⟨⟨Z334,(R (R Z4843 u78 78) u102 102),Z334,Z334⟩,⟨Z1212,Z5719,Z1212,Z1212⟩,⟨Z2247,(R Z7262 u111 111),Z2247,Z2247⟩,Z3441⟩,⟨⟨Z602,(R Z5044 u124 124),Z602,Z602⟩,⟨Z1476,(R (R Z6338 u16 16) u111 111),Z1476,Z1476⟩,⟨Z2671,(R (R Z7450 u16 16) u111 111),Z2671,Z2671⟩,Z3786⟩,⟨⟨Z890,(R Z5282 u124 124),Z890,Z890⟩,⟨Z1659,Z6801,Z1659,Z1659⟩,⟨(R u117 Z2847 117),Z7692,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4666 u112 112) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R (R (R Z5490 u27 27) u91 91) u112 112),Z1120,Z1120⟩,⟨(R Z2027 u111 111),Z7084,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4894 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R Z5838 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2411,(R (R Z7304 u16 16) u111 111),Z2411,Z2411⟩,Z3531⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z5093 u27 27) u91 91),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1505,Z6502,Z1505,Z1505⟩,⟨(R u53 Z2725 53),(R (R Z7480 u16 16) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3841⟩,⟨⟨Z944,(R (R Z5321 u27 27) u91 91),Z944,Z944⟩,⟨Z1789,(R Z6886 u16 16),Z1789,Z1789⟩,⟨Z2901,(R Z7740 u64 64),Z2901,Z2901⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z5399 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),(R (R Z6945 u16 16) u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2928 57),(R Z7822 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z225,(R (R (R Z4769 u27 27) u78 78) u91 91),Z225,Z225⟩,⟨Z1160,(R (R Z5530 u102 102) u126 126),Z1160,Z1160⟩,⟨(R (R Z2082 u102 102) u112 112),Z7179,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3339⟩,⟨⟨Z515,(R (R Z4955 u27 27) u91 91),Z515,Z515⟩,⟨Z1335,Z6022,Z1335,Z1335⟩,⟨Z2581,(R Z7401 u16 16),Z2581,Z2581⟩,Z3641⟩,⟨⟨Z745,(R (R Z5176 u112 112) u126 126),Z745,Z745⟩,⟨(R (R Z1551 u78 78) u126 126),Z6666,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u53 Z2756 53),(R Z7596 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4366 u27 27) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6991 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z303,(R (R (R Z4808 u27 27) u78 78) u91 91),Z303,Z303⟩,⟨(R u32 Z1184 32),(R Z5657 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2202,(R Z7226 u64 64),Z2202,Z2202⟩,Z3386⟩,⟨⟨(R u4 Z566 4),(R Z5001 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6234 u16 16),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2648,(R Z7434 u16 16),Z2648,Z2648⟩,Z3729⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5220 u27 27) u91 91) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6764 u16 16),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2819 53),(R Z7659 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4074 u102 102)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4540,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1104,Z1104⟩,⟨Z1998,(R Z7053 u16 16),Z1998,Z1998⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z4855 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1224,(R Z5723 u126 126),Z1224,Z1224⟩,⟨(R Z2266 u42 42),(R Z7280 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3488⟩,⟨⟨(R u109 Z638 109),(R Z5066 u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1485,Z6358,Z1485,Z1485⟩,⟨Z2690,(R (R Z7458 u16 16) u111 111),Z2690,Z2690⟩,Z3801⟩,⟨⟨Z905,(R Z5297 u112 112),Z905,Z905⟩,⟨(R Z1706 u105 105),Z6829,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2878,Z7700,Z2878,Z2878⟩,(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4714 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R (R Z5494 u27 27) u91 91),Z1124,Z1124⟩,⟨Z2032,(R Z7104 u111 111),Z2032,Z2032⟩,Z3242⟩,⟨⟨(R u1 Z398 1),(R (R Z4898 u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R Z5855 u126 126),Z1299,Z1299⟩,⟨Z2421,(R Z7342 u64 64),Z2421,Z2421⟩,Z3563⟩,⟨⟨Z718,(R (R Z5098 u27 27) u91 91),Z718,Z718⟩,⟨Z1510,Z6546,Z1510,Z1510⟩,⟨(R u53 Z2735 53),(R (R Z7488 u16 16) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5325 u27 27) u91 91) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,Z6904,Z1803,Z1803⟩,⟨Z2905,(R Z7751 u111 111),Z2905,Z2905⟩,Z4209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4341 u27 27) u91 91) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z5405 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6964,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2934 121),(R Z7834 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z249,(R (R Z4787 u78 78) u102 102),Z249,Z249⟩,⟨Z1165,(R Z5540 u126 126),Z1165,Z1165⟩,⟨(R u106 Z2176 106),(R Z7190 u16 16),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3353⟩,⟨⟨Z526,(R (R Z4961 u27 27) u91 91),Z526,Z526⟩,⟨Z1339,(R Z6098 u64 64),Z1339,Z1339⟩,⟨Z2601,(R Z7413 u16 16),Z2601,Z2601⟩,Z3647⟩,⟨⟨(R Z755 u111 111),(R Z5191 u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1556 32),(R Z6686 u64 64),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u53 Z2762 53),(R Z7604 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3963 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,Z7004,Z1928,Z1928⟩,(R u57 Z3000 57)⟩,⟨⟨Z316,(R (R (R Z4812 u27 27) u78 78) u91 91),Z316,Z316⟩,⟨(R u32 Z1196 32),(R (R Z5677 u102 102) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2224,Z7243,Z2224,Z2224⟩,Z3415⟩,⟨⟨(R u68 Z581 68),Z5011,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z6302 u16 16),Z1447,Z1447⟩,⟨Z2660,(R Z7439 u16 16),Z2660,Z2660⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R Z5249 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1608 32),(R Z6784 u16 16),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2833 117),(R Z7672 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4596 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R Z5475 u27 27) u91 91),Z1110,Z1110⟩,⟨Z2007,(R Z7071 u16 16),Z2007,Z2007⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4874 u78 78) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R Z5737 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z7291 u64 64) u111 111),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3495⟩,⟨⟨(R u109 Z644 109),Z5074,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1497 u125 125),Z6418,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2713 u124 124),(R Z7468 u16 16),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3826⟩,⟨⟨Z914,Z5303,Z914,Z914⟩,⟨(R Z1738 u42 42),(R Z6845 u111 111),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2890,Z7713,Z2890,Z2890⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4740 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z5498 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2044,Z7118,Z2044,Z2044⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z4906 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,(R (R Z5860 u124 124) u126 126),Z1310,Z1310⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7356,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3589⟩,⟨⟨Z722,Z5106,Z722,Z722⟩,⟨(R u32 Z1514 32),Z6570,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u117 Z2740 117),(R Z7511 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩,⟨⟨(R u4 Z973 4),(R Z5338 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z6916 u64 64),Z1814,Z1814⟩,⟨Z2909,(R Z7760 u111 111),Z2909,Z2909⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4278,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5364,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R Z6935 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2917 57),(R Z7790 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R (R (R Z5504 u27 27) u91 91) u126 126),Z1135,Z1135⟩,⟨Z2062,(R Z7136 u64 64),Z2062,Z2062⟩,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨Z461,Z4920,Z461,Z461⟩,⟨Z1320,(R Z5867 u124 124),Z1320,Z1320⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3596⟩,⟨⟨Z733,(R (R Z5131 u102 102) u112 112),Z733,Z733⟩,⟨Z1519,(R Z6618 u111 111),Z1519,Z1519⟩,⟨(R u117 Z2747 117),(R (R Z7565 u64 64) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4354 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z6976,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2946,(R (R Z7847 u64 64) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4797 u78 78) u126 126),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1176,(R Z5568 u112 112),Z1176,Z1176⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7195 u16 16),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3373⟩,⟨⟨(R Z544 u91 91),Z4970,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1407 32),Z6138,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2611,(R Z7423 u16 16),Z2611,Z2611⟩,Z3684⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5211 u27 27) u91 91),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1568,Z6719,Z1568,Z1568⟩,⟨Z2806,(R Z7642 u64 64),Z2806,Z2806⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4502 u102 102) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R (R (R Z5451 u27 27) u91 91) u102 102) u124 124),Z1088,Z1088⟩,⟨(R Z1948 u46 46),(R Z7026 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z3013 57)⟩,⟨⟨Z330,(R Z4825 u78 78),Z330,Z330⟩,⟨Z1205,(R (R Z5703 u102 102) u126 126),Z1205,Z1205⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z7256 u64 64),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,Z3427⟩,⟨⟨(R u68 Z590 68),Z5028,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R Z6325 u16 16),Z1473,Z1473⟩,⟨Z2667,(R Z7445 u16 16),Z2667,Z2667⟩,Z3778⟩,⟨⟨Z885,(R Z5265 u124 124),Z885,Z885⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z6792 u16 16) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u117 Z2844 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4650 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R (R Z5480 u27 27) u91 91),Z1117,Z1117⟩,⟨Z2022,(R (R Z7079 u16 16) u111 111),Z2022,Z2022⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z373 68),(R Z4890 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z5808 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2408,(R Z7298 u16 16),Z2408,Z2408⟩,Z3503⟩,⟨⟨Z660,(R (R Z5088 u27 27) u91 91),Z660,Z660⟩,⟨(R u32 Z1502 32),(R Z6490 u64 64),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2718 u124 124),(R Z7474 u16 16),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3832⟩,⟨⟨Z940,(R (R Z5316 u27 27) u91 91),Z940,Z940⟩,⟨Z1782,(R Z6877 u64 64),Z1782,Z1782⟩,⟨Z2897,(R Z7732 u64 64),Z2897,Z2897⟩,(R Z4181 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4302 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z5387 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),(R Z6941 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2922 57),(R Z7809 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4763 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R (R Z5508 u27 27) u91 91) u126 126),Z1146,Z1146⟩,⟨(R Z2079 u102 102),(R (R Z7171 u64 64) u111 111),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R u106 Z482 106),(R (R Z4937 u27 27) u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1328,(R Z5970 u16 16),Z1328,Z1328⟩,⟨Z2560,(R Z7398 u16 16),Z2560,Z2560⟩,Z3619⟩,⟨⟨Z739,(R Z5141 u112 112),Z739,Z739⟩,⟨(R (R Z1548 u96 96) u126 126),Z6634,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2753,Z7576,Z2753,Z2753⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4362 u27 27) u91 91) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5425 u27 27) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,Z6983,Z1871,Z1871⟩,(R u57 Z2951 57)⟩,⟨⟨Z289,(R (R (R Z4804 u27 27) u78 78) u91 91),Z289,Z289⟩,⟨Z1180,(R Z5585 u124 124),Z1180,Z1180⟩,⟨Z2195,(R (R Z7201 u16 16) u64 64),Z2195,Z2195⟩,Z3382⟩,⟨⟨(R u4 Z555 4),(R Z4991 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1418 u27 27),Z6206,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2635,(R Z7429 u16 16),Z2635,Z2635⟩,Z3725⟩,⟨⟨Z811,(R (R Z5217 u27 27) u91 91),Z811,Z811⟩,⟨Z1595,Z6738,Z1595,Z1595⟩,⟨(R u53 Z2810 53),Z7654,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4050⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4526 u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1100,(R (R (R Z5457 u27 27) u91 91) u112 112),Z1100,Z1100⟩,⟨Z1984,(R Z7036 u64 64),Z1984,Z1984⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4846 u78 78) u102 102) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,Z5720,Z1215,Z1215⟩,⟨Z2248,(R Z7264 u64 64),Z2248,Z2248⟩,Z3445⟩,⟨⟨Z620,(R Z5048 u124 124),Z620,Z620⟩,⟨Z1479,(R Z6342 u16 16),Z1479,Z1479⟩,⟨Z2677,(R Z7451 u16 16),Z2677,Z2677⟩,Z3787⟩,⟨⟨Z895,(R Z5283 u126 126),Z895,Z895⟩,⟨(R u1 Z1663 1),(R Z6805 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2848 117),(R Z7694 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4672 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),Z1121,Z1121⟩,⟨(R Z2028 u111 111),Z7085,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨Z387,(R (R Z4895 u78 78) u124 124),Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5848 u112 112) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2418,(R (R Z7306 u16 16) u64 64),Z2418,Z2418⟩,Z3546⟩,⟨⟨Z705,(R (R (R Z5095 u27 27) u91 91) u112 112),Z705,Z705⟩,⟨Z1507,Z6526,Z1507,Z1507⟩,⟨(R u53 Z2726 53),(R (R Z7482 u16 16) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3854⟩,⟨⟨Z956,(R (R Z5322 u27 27) u91 91),Z956,Z956⟩,⟨Z1790,Z6891,Z1790,Z1790⟩,⟨Z2902,(R Z7745 u111 111),Z2902,Z2902⟩,(R (R Z4194 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4326 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z5401 u112 112) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z6949,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2929 57),(R Z7824 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,(R Z4780 u78 78),Z228,Z228⟩,⟨Z1161,Z5533,Z1161,Z1161⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z7187 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3341⟩,⟨⟨(R Z517 u27 27),(R (R Z4957 u27 27) u91 91),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1336,(R Z6026 u64 64),Z1336,Z1336⟩,⟨Z2582,(R (R Z7410 u16 16) u64 64),Z2582,Z2582⟩,Z3642⟩,⟨⟨Z748,Z5179,Z748,Z748⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z6669 u64 64),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2758 53),Z7599,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4367 u27 27) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5429 u27 27) u91 91) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),(R Z6998 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2981 121)⟩,⟨⟨Z304,(R (R (R Z4809 u27 27) u78 78) u91 91),Z304,Z304⟩,⟨Z1186,(R (R Z5660 u102 102) u124 124),Z1186,Z1186⟩,⟨Z2207,(R Z7237 u64 64),Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u68 Z574 68),Z5003,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6262,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2649,(R Z7435 u16 16),Z2649,Z2649⟩,Z3732⟩,⟨⟨(R u65 Z843 65),(R (R Z5221 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6781 u16 16),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2820 53),(R Z7666 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4076 u102 102)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4544 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R (R (R Z5462 u27 27) u91 91) u126 126),Z1105,Z1105⟩,⟨Z2001,(R Z7068 u16 16),Z2001,Z2001⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4856 u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),Z5724,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2268 u42 42),(R Z7282 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3489⟩,⟨⟨Z639,(R Z5070 u124 124),Z639,Z639⟩,⟨Z1487,Z6362,Z1487,Z1487⟩,⟨Z2693,(R (R Z7460 u16 16) u64 64),Z2693,Z2693⟩,Z3803⟩,⟨⟨Z908,Z5298,Z908,Z908⟩,⟨Z1712,(R Z6838 u64 64),Z1712,Z1712⟩,⟨(R Z2880 u64 64),(R Z7702 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4720,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5495 u27 27) u91 91),Z1125,Z1125⟩,⟨Z2033,(R Z7106 u64 64),Z2033,Z2033⟩,Z3244⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,Z5856,Z1300,Z1300⟩,⟨(R Z2427 u45 45),Z7343,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3566⟩,⟨⟨Z719,(R (R (R Z5099 u27 27) u91 91) u124 124),Z719,Z719⟩,⟨(R u32 Z1511 32),Z6550,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u53 Z2736 53),Z7490,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨(R Z968 u91 91),(R (R Z5326 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,Z6906,Z1805,Z1805⟩,⟨Z2906,(R Z7753 u64 64),Z2906,Z2906⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4342 u27 27) u91 91) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5408,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),(R Z6968 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2936 121),(R Z7836 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z250,(R (R Z4792 u78 78) u112 112),Z250,Z250⟩,⟨Z1169,(R Z5552 u112 112),Z1169,Z1169⟩,⟨(R u106 Z2178 106),(R Z7191 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3355⟩,⟨⟨Z532,(R (R Z4962 u27 27) u91 91),Z532,Z532⟩,⟨Z1340,(R Z6110 u16 16),Z1340,Z1340⟩,⟨Z2602,(R Z7417 u16 16),Z2602,Z2602⟩,Z3651⟩,⟨⟨(R Z756 u111 111),(R (R Z5193 u27 27) u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1557 32),(R (R Z6706 u64 64) u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2763 53),(R Z7622 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4398,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R (R (R (R Z5447 u27 27) u91 91) u102 102) u112 112),Z1070,Z1070⟩,⟨Z1931,(R Z7006 u111 111),Z1931,Z1931⟩,(R u57 Z3001 57)⟩,⟨⟨Z323,(R Z4815 u78 78),Z323,Z323⟩,⟨(R u32 Z1197 32),(R (R Z5678 u102 102) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2225,(R Z7247 u64 64),Z2225,Z2225⟩,Z3417⟩,⟨⟨(R u68 Z583 68),(R Z5022 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,(R Z6306 u16 16),Z1469,Z1469⟩,⟨Z2661,(R (R Z7441 u16 16) u111 111),Z2661,Z2661⟩,Z3758⟩,⟨⟨(R u65 Z854 65),(R (R Z5251 u102 102) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1611 32),(R Z6787 u16 16),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2834 117),(R Z7675 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4602,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R (R Z5476 u27 27) u91 91),Z1113,Z1113⟩,⟨Z2009,(R Z7072 u16 16),Z2009,Z2009⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R Z4884 u78 78) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R Z5748 u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u110 (R u109 Z2330 109) 110),(R Z7292 u64 64),(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,Z3496⟩,⟨⟨(R u109 Z645 109),(R Z5076 u102 102),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1498 u125 125),(R Z6446 u64 64),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2714 u124 124),(R Z7469 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3827⟩,⟨⟨Z915,(R Z5304 u124 124),Z915,Z915⟩,⟨(R u106 Z1740 106),(R Z6847 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2893,(R Z7722 u64 64),Z2893,Z2893⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4744 u78 78) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R (R Z5499 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2047,(R Z7127 u64 64),Z2047,Z2047⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u65 Z427 65),Z4910,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1315,(R Z5861 u124 124),Z1315,Z1315⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7359 u111 111),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3591⟩,⟨⟨Z723,(R Z5108 u112 112),Z723,Z723⟩,⟨(R u32 Z1515 32),(R Z6598 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u117 Z2741 117),Z7520,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩,⟨⟨(R u4 Z976 4),(R Z5354 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z6917 u16 16),Z1815,Z1815⟩,⟨Z2910,(R Z7762 u64 64),Z2910,Z2910⟩,Z4234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27183 ok27183)
