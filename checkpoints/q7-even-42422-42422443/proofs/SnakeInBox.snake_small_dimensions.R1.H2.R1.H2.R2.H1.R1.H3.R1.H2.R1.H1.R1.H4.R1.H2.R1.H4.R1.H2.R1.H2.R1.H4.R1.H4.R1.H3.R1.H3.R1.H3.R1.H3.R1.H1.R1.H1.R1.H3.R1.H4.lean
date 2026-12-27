import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s19397 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117019160351539302) (lf 155653) (lf 155653)) (node (lf 105015105872015) (lf 8043744298613848326220) (lf 105015105872015) (lf 105015105872015)) (node (lf 1008925627905540248) (lf 8117306070738196004896) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244321)) (node (node (lf 10403029131) (lf 123158993305676) (lf 10403029131) (lf 10403029131)) (node (lf 105015911211163) (lf 7010402336126691033100) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915530088654) (lf 8191327260602071187536) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3490139)) (node (node (lf 10256777044238889312262) (lf 8043618180232095678508) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 7047094345) (lf 8560280119092047478796) (lf 7047094345) (lf 7047094345)) (lf 614443) (lf 13825515598)) (node (node (lf 88859811120685952419553286) (lf 1116991671688134708) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8781650092566125297806) (lf 8191345242015231868948) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852433461) (lf 981883683739484212))) (node (node (node (lf 1335435) (lf 138550008840236) (lf 1335435) (lf 1335435)) (node (lf 11879686289) (lf 9371954909019137376334) (lf 11879686289) (lf 11879686289)) (node (lf 122060556427418) (lf 8117450185926272122912) (lf 122060556427418) (lf 122060556427418)) (lf 3260721)) (node (node (lf 918828891648401540) (lf 819284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 69823216672815) (lf 7969669056758351577100) (lf 69823216672815) (lf 69823216672815)) (lf 123710025179345) (lf 3539303)) (node (node (lf 10805780631) (lf 1144008871808499756) (lf 10805780631) (lf 10805780631)) (node (lf 14698520779) (lf 5903633724897170210836) (lf 14698520779) (lf 14698520779)) (lf 7315693613) (lf 15436144742)) (node (node (lf 7046832169) (lf 8043699250522946633782) (lf 7046832169) (lf 7046832169)) (node (lf 941365585509941392) (lf 8191183113528157863958) (lf 941365585509941392) (lf 941365585509941392)) (lf 13872496542763149099064) (lf 1144014369836744758))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (node (lf 34638441930791) (lf 1144050653250650196) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241820749) (lf 8560226089090658467876) (lf 6241820749) (lf 6241820749)) (lf 3440955)) (node (node (lf 5435957261) (lf 139652607492186) (lf 5435957261) (lf 5435957261)) (node (lf 1450145) (lf 6493974566855176880140) (lf 1450145) (lf 1450145)) (lf 107598678076773038304280644) (lf 3252619)) (node (node (lf 2214813717) (lf 8486430111093989425198) (lf 2214813717) (lf 2214813717)) (node (lf 121509793849485) (lf 6789122476433113088020) (lf 121509793849485) (lf 121509793849485)) (lf 8523735119) (lf 918828890909671468)) (node (node (lf 11611234467) (lf 9371927874227233570870) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400632852) (lf 8191075029336124031002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140203773386943) (lf 112159112331340))) (node (node (node (lf 1187975) (lf 139650191573046) (lf 1187975) (lf 1187975)) (node (lf 12416639157) (lf 9371981940512506298464) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 8560226100085774745656) (lf 69825364451407) (lf 69825364451407)) (lf 3244369)) (node (node (lf 1812127763) (lf 6715425585324827770924) (lf 1812127763) (lf 1812127763)) (node (lf 1630279) (lf 7231916387398939181068) (lf 1630279) (lf 1630279)) (lf 8121032807) (lf 3539327)) (node (node (lf 123156108083344) (lf 7896044232040197341236) (lf 123156108083344) (lf 123156108083344)) (node (lf 52232104501263) (lf 7674638249566820237332) (lf 52232104501263) (lf 52232104501263)) (lf 13577299093589848621104) (lf 837765197128482862)) (node (node (lf 130304007577741) (lf 1144016568389894202) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917878962077846) (lf 7674701303260138422298) (lf 999917878962077846) (lf 999917878962077846)) (lf 3383707) (lf 981902375437156438)))) (node (node (node (node (lf 286727) (lf 1135043454465704056) (lf 286727) (lf 286727)) (node (lf 8781505959783715651750) (lf 8486484170782192386124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117015867454455960) (lf 8117360113933724549152) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162407)) (node (node (lf 11476787339) (lf 138552156323916) (lf 11476787339) (lf 11476787339)) (node (lf 2072763) (lf 6051198665889813790732) (lf 2072763) (lf 2072763)) (node (lf 53332690018337) (lf 8560280160873489334360) (lf 53332690018337) (lf 53332690018337)) (lf 3514795)) (node (node (lf 963870385950048390) (lf 918828887621337132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14564270279) (lf 8191029986742780477454) (lf 14564270279) (lf 14564270279)) (lf 1941675) (lf 1106004)) (node (node (lf 8486285992611741450374) (lf 1008905279289163828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465229) (lf 7969687076654419230742) (lf 5436465229) (lf 5436465229)) (lf 2039991) (lf 1035926879268028468))) (node (node (node (lf 1597603) (lf 112161863598126) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1008923970718318676) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 8117504229121800667168) (lf 1810525) (lf 1810525)) (lf 3506485)) (node (node (lf 113811198697611) (lf 17046683732) (lf 113811198697611) (lf 113811198697611)) (node (lf 17114325179) (lf 6051225687487578062860) (lf 17114325179) (lf 17114325179)) (lf 123709890961569) (lf 3457387)) (node (node (lf 14563877013) (lf 9371909854331165917228) (lf 14563877013) (lf 14563877013)) (node (lf 14698504387) (lf 5903651739295679725588) (lf 14698504387) (lf 14698504387)) (lf 16980484301) (lf 16912449541)) (node (node (lf 12416524455) (lf 9371864823832450269238) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 7674737329858134196246) (lf 5839167571) (lf 5839167571)) (lf 1024123) (lf 102263507550266))) (node (node (node (lf 1368199) (lf 139650057355316) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 9371927891819419615318) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103322218715) (lf 8560118003799113007142) (lf 139103322218715) (lf 139103322218715)) (lf 3162431)) (node (node (lf 9731956877) (lf 139653010145376) (lf 9731956877) (lf 9731956877)) (node (lf 5570617411) (lf 7674566187574735667212) (lf 5570617411) (lf 5570617411)) (lf 1892455) (lf 3219847)) (node (node (lf 6241345557) (lf 8265123225404600696878) (lf 6241345557) (lf 6241345557)) (node (lf 121510062301325) (lf 8117288049742616723476) (lf 121510062301325) (lf 121510062301325)) (lf 16040911023) (lf 963864887183458348)) (node (node (lf 6862972516324592599178) (lf 9372062982216054931510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 8560027925209495666714) (lf 1761367) (lf 1761367)) (lf 8523849825) (lf 113256409186309))) (node (node (node (lf 1187973) (lf 117660227125306) (lf 1187973) (lf 1187973)) (node (lf 12416622761) (lf 9372081032898448162936) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195727) (lf 8191291221909447508030) (lf 123710025195727) (lf 123710025195727)) (lf 3473749)) (node (node (lf 1220629) (lf 7896017206044386557996) (lf 1220629) (lf 1220629)) (node (lf 7896134315035445444742) (lf 7674674273965792755724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136355080093864) (lf 11543085063)) (node (node (lf 11476983971) (lf 9371783757939645825076) (lf 11476983971) (lf 11476983971)) (node (lf 131405666967751) (lf 8117396136133673811988) (lf 131405666967751) (lf 131405666967751)) (lf 811059) (lf 1008901982968873006)) (node (node (lf 34637904994343) (lf 9371927876426256826426) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106603545) (lf 8191237158922709663770) (lf 48934106603545) (lf 48934106603545)) (lf 3293449) (lf 1117012563281772634)))) (node (node (node (node (lf 1138821) (lf 100067101294636) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 1117004865827799116) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 8117396142730743578656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3375405)) (node (node (lf 5167489035) (lf 119860592590926) (lf 5167489035) (lf 5167489035)) (node (lf 2072757) (lf 7010429357724455305228) (lf 2072757) (lf 2072757)) (lf 6510321697) (lf 3457381)) (node (node (lf 5972893719) (lf 9150503889449974857772) (lf 5972893719) (lf 5972893719)) (node (lf 15638012101) (lf 7674566188674247294990) (lf 15638012101) (lf 15638012101)) (lf 130857723052202) (lf 14630821978)) (node (node (lf 2751782949) (lf 9372080995515052818484) (lf 2751782949) (lf 2751782949)) (node (lf 6510223437) (lf 7969714098252183502870) (lf 6510223437) (lf 6510223437)) (lf 1892567) (lf 1144013270325116980))) (node (node (node (lf 303109) (lf 136351119769646) (lf 303109) (lf 303109)) (node (lf 11363716797751741530148) (lf 119853479051348) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6241869909) (lf 8560262115688654241824) (lf 6241869909) (lf 6241869909)) (lf 3473719)) (node (node (lf 927837190414786694) (lf 136353804124246) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015911309487) (lf 7010456379322219577356) (lf 105015911309487) (lf 105015911309487)) (lf 8302034753247350751392) (lf 3441009)) (node (node (lf 7969822190145161576596) (lf 9372062976718496792620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 51132727140365) (lf 7010456383720266088468) (lf 51132727140365) (lf 51132727140365)) (lf 1957999) (lf 17046757502)) (node (node (lf 15637815465) (lf 981884780365381686) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 8560289131788860375062) (lf 6107619411) (lf 6107619411)) (lf 2072701) (lf 102263507681338))) (node (node (node (lf 204807) (lf 12214501430) (lf 204807) (lf 204807)) (node (lf 12819292311) (lf 8486511200076538052698) (lf 12819292311) (lf 12819292311)) (node (lf 138553297944780) (lf 8117423173124600873008) (lf 138553297944780) (lf 138553297944780)) (lf 3260743)) (node (node (lf 10805715085) (lf 17046683748) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 8560009903114404757516) (lf 1613893) (lf 1613893)) (lf 131407277777095) (lf 3441021)) (node (node (lf 6241394701) (lf 819754093865517108) (lf 6241394701) (lf 6241394701)) (node (lf 8117504253868195217548) (lf 7231862348601457147924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144045712428351662) (lf 94564711235589)) (node (node (lf 11068532859376786292772) (lf 918836585276473402) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 47834326425623) (lf 8191102050933888303130) (lf 47834326425623) (lf 47834326425623)) (lf 1024121) (lf 119855693643860))) (node (node (node (lf 1253521) (lf 126456320278586) (lf 1253521) (lf 1253521)) (node (lf 9150418326558640242840) (lf 936830092997951508) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 140202833862863) (lf 8560262135479863541828) (lf 140202833862863) (lf 140202833862863)) (lf 3227993)) (node (node (lf 810731505810817156) (lf 6863008545114027376684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1646665) (lf 8117423153333391573004) (lf 1646665) (lf 1646665)) (lf 136355079848104) (lf 12080701492)) (node (node (lf 6641602578041397330052) (lf 8265060178308352278580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 131405666967695) (lf 8560172037099036901396) (lf 131405666967695) (lf 131405666967695)) (lf 8121131109) (lf 1144009971790233646)) (node (node (lf 97318524510375) (lf 9372062984415078187066) (lf 97318524510375) (lf 97318524510375)) (node (lf 103971162662587912732344344) (lf 8560226083593100328986) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162391) (lf 1117015861816655968)))) (node (node (node (node (lf 1138823) (lf 119858310889516) (lf 1138823) (lf 1138823)) (node (lf 11879702701) (lf 1144027563506171982) (lf 11879702701) (lf 11879702701)) (node (lf 122610379350219) (lf 8117423164328507850784) (lf 122610379350219) (lf 122610379350219)) (lf 3522861)) (node (node (lf 774698310208405636) (lf 139651802185806) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564735) (lf 8117234002149041668108) (lf 1564735) (lf 1564735)) (lf 6510223393) (lf 3408231)) (node (node (lf 3825475609) (lf 963864884029325356) (lf 3825475609) (lf 3825475609)) (node (lf 5302231115) (lf 8117459183229922230286) (lf 5302231115) (lf 5302231115)) (lf 893005) (lf 819205)) (node (node (lf 3288670245) (lf 8264979114614571089974) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573265) (lf 7674593214670058078230) (lf 123709085573265) (lf 123709085573265)) (lf 8121131097) (lf 100064484425782))) (node (node (node (lf 1351813) (lf 102266661453876) (lf 1351813) (lf 1351813)) (node (lf 12416622741) (lf 123152013983828) (lf 12416622741) (lf 12416622741)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749)) (lf 3277113)) (node (node (lf 3288473615) (lf 14630551642) (lf 3288473615) (lf 3288473615)) (node (lf 1564849) (lf 8117261023746805940236) (lf 1564849) (lf 1564849)) (lf 1013430876934635680) (lf 3424627)) (node (node (lf 119857170497674) (lf 8264961095818015064110) (lf 119857170497674) (lf 119857170497674)) (node (lf 100344827939109294114947084) (lf 8191048004439824875540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 909359) (lf 819749699107340332)) (node (node (lf 3959791659) (lf 8043744286519220420662) (lf 3959791659) (lf 3959791659)) (node (lf 48933972254741) (lf 7010483408616565243930) (lf 48933972254741) (lf 48933972254741)) (lf 2089087) (lf 112159112200268))) (node (node (node (lf 204805) (lf 12214632502) (lf 204805) (lf 204805)) (node (lf 11511025036863824265240) (lf 9372063002007264231514) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690001999) (lf 8560262124484747264048) (lf 53332690001999) (lf 53332690001999)) (lf 3457357)) (node (node (lf 14027071633) (lf 138555109113976) (lf 14027071633) (lf 14027071633)) (node (lf 918844288368394372) (lf 7010510422517748121612) (lf 918844288368394372) (lf 918844288368394372)) (lf 131407143297191) (lf 3408255)) (node (node (lf 1318945) (lf 819754094939258932) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 7010510426915794632724) (lf 1695823) (lf 1695823)) (lf 860241) (lf 1116987274514333740)) (node (node (lf 11611234445) (lf 9371873833230728282170) (lf 11611234445) (lf 11611234445)) (node (lf 12617996332616565440534) (lf 8560081968405024210970) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3416479) (lf 136347495596037))) (node (node (node (lf 1646745) (lf 113263388508236) (lf 1646745) (lf 1646745)) (node (lf 11585104751532957843482) (lf 1044942873944719428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699579599) (lf 8191291226307494019142) (lf 140202699579599) (lf 140202699579599)) (lf 3359067)) (node (node (lf 98966248267908) (lf 9371765739143089799212) (lf 98966248267908) (lf 98966248267908)) (node (lf 7047028807) (lf 8117504218126684389388) (lf 7047028807) (lf 7047028807)) (lf 909387) (lf 12483354682)) (node (node (lf 1368103) (lf 963869282075836468) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 8560226080294565445652) (lf 131405532684431) (lf 131405532684431)) (lf 8389566549) (lf 918833285130780677)) (node (node (lf 105015240155279) (lf 981896874993287244) (lf 105015240155279) (lf 105015240155279)) (node (lf 136904298930391) (lf 8560280126788628873242) (lf 136904298930391) (lf 136904298930391)) (lf 3375389) (lf 138547391594596))))) (node (node (node (node (node (lf 286725) (lf 1135033558861054054) (lf 286725) (lf 286725)) (node (lf 131403384938639) (lf 963882477154910284) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867454570648) (lf 8117315077937450762272) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3277089)) (node (node (lf 11476770955) (lf 13691027532) (lf 11476770955) (lf 11476770955)) (node (lf 104466155389082) (lf 7674485122781442850828) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 8191345275000580702288) (lf 1843297) (lf 1843297)) (lf 3539291)) (node (node (lf 819738705199775878) (lf 8264979109117012951084) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7047159881) (lf 6124985643284297842702) (lf 7047159881) (lf 7047159881)) (lf 109412288176133264657432618) (lf 13825531982)) (node (node (lf 127005875298467) (lf 8265105214304626065460) (lf 127005875298467) (lf 127005875298467)) (node (lf 8781650092566125265038) (lf 8560280123490093989908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089209) (lf 1008905281503756340))) (node (node (node (lf 1597579) (lf 139649520484396) (lf 1597579) (lf 1597579)) (node (lf 797232803100295312) (lf 1144027563506303054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 999920078253801626) (lf 8117459193125526880288) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413)) (node (node (lf 1171471) (lf 15435874388) (lf 1171471) (lf 1171471)) (node (lf 1432213954964701238) (lf 8117243009348296425484) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 123710025179297) (lf 3359083)) (node (node (lf 14563877015) (lf 8043744281021662281772) (lf 14563877015) (lf 14563877015)) (node (lf 13893198019) (lf 7305586274501646270484) (lf 13893198019) (lf 13893198019)) (lf 8389501005) (lf 16643981317)) (node (node (lf 7046897705) (lf 8265060179407863906358) (lf 7046897705) (lf 7046897705)) (node (lf 1008921229322190992) (lf 7674701301061115166742) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712016057) (lf 918836583665713157))) (node (node (node (lf 581639) (lf 12080414772) (lf 581639) (lf 581639)) (node (lf 34638441930775) (lf 1144052852273938516) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389369941) (lf 6789194543922755797030) (lf 8389369941) (lf 8389369941)) (lf 3473723)) (node (node (lf 3288604689) (lf 15033204832) (lf 3288604689) (lf 3288604689)) (node (lf 104465954111648) (lf 6789122472035066576908) (lf 104465954111648) (lf 104465954111648)) (lf 107598678076773038304280612) (lf 3408249)) (node (node (lf 2214813709) (lf 981880382318870574) (lf 2214813709) (lf 2214813709)) (node (lf 121510062301381) (lf 7010483405318030360596) (lf 121510062301381) (lf 121510062301381)) (lf 8523735087) (lf 94563637493765)) (node (node (lf 11745452195) (lf 1008906378800791606) (lf 11745452195) (lf 11745452195)) (node (lf 102762974708232082422267924) (lf 8560009910810986151962) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 140203706269886) (lf 1117004866700378188))) (node (node (node (lf 1253511) (lf 112162668904506) (lf 1253511) (lf 1253511)) (node (lf 12416639145) (lf 9372063005305799114848) (lf 12416639145) (lf 12416639145)) (node (lf 69825364418639) (lf 8117450202418946539582) (lf 69825364418639) (lf 69825364418639)) (lf 3342673)) (node (node (lf 10134659219) (lf 6862999537914772619308) (lf 10134659219) (lf 10134659219)) (node (lf 56630687948871) (lf 7674638245168773726220) (lf 56630687948871) (lf 56630687948871)) (lf 7047274537) (lf 1105925)) (node (node (lf 2617548835) (lf 8043618184630142189620) (lf 2617548835) (lf 2617548835)) (node (lf 100949364644900102929465414) (lf 8117360107336654782484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958563) (lf 918829990421299246)) (node (node (lf 15906218125) (lf 963872581550260282) (lf 15906218125) (lf 15906218125)) (node (lf 1777753) (lf 7969849208440028119066) (lf 1777753) (lf 1777753)) (lf 3178761) (lf 119853479051269)))) (node (node (node (node (lf 286739) (lf 1144050653720461432) (lf 286739) (lf 286739)) (node (lf 8781505959783715651726) (lf 9298140910026889052236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1794139) (lf 8560081971703559094304) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 13624270987) (lf 139651667968076) (lf 13624270987) (lf 13624270987)) (node (lf 16980074677) (lf 6124985642184786214924) (lf 16980074677) (lf 16980074677)) (lf 6510338081) (lf 3375461)) (node (node (lf 1253401) (lf 7896125292435443646508) (lf 1253401) (lf 1253401)) (node (lf 15638012103) (lf 6125012664882062114830) (lf 15638012103) (lf 15638012103)) (lf 1958091) (lf 14362001413)) (node (node (lf 8486322021408760414342) (lf 9371954894725486215220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465225) (lf 8117261029244364079126) (lf 5436465225) (lf 5436465225)) (lf 2089191) (lf 1116991672560844852))) (node (node (node (lf 1089541) (lf 113261375242286) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 1035945568885194836) (lf 1482805) (lf 1482805)) (node (lf 6510321755) (lf 8560226086891635212320) (lf 6510321755) (lf 6510321755)) (lf 3522869)) (node (node (lf 783705509597364358) (lf 119861129461846) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819292335) (lf 6125012663782550487052) (lf 12819292335) (lf 12819292335)) (lf 123709890896033) (lf 3506539)) (node (node (lf 12416458905) (lf 9150566939844758159404) (lf 12416458905) (lf 12416458905)) (node (lf 1679437) (lf 6125012668180596998164) (lf 1679437) (lf 1679437)) (lf 16980484269) (lf 16912523388)) (node (node (lf 15637749927) (lf 8265069186607118663734) (lf 15637749927) (lf 15637749927)) (node (lf 6107603027) (lf 8191246163922941165590) (lf 6107603027) (lf 6107603027)) (lf 1040507) (lf 981886982274367546))) (node (node (node (lf 1630343) (lf 102266795671606) (lf 1630343) (lf 1630343)) (node (lf 11437260579666835947558) (lf 1008923970986836054) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 139103053766861) (lf 7674701309857208188966) (lf 139103053766861) (lf 139103053766861)) (lf 3350935)) (node (node (lf 10805715087) (lf 15435874404) (lf 10805715087) (lf 10805715087)) (node (lf 13356277955) (lf 7969714092754625363980) (lf 13356277955) (lf 13356277955)) (lf 13208364209916567371846) (lf 3375485)) (node (node (lf 6241345549) (lf 9371954891426951331886) (lf 6241345549) (lf 6241345549)) (node (lf 130306155323533) (lf 8191075026037589147668) (lf 130306155323533) (lf 130306155323533)) (lf 17114718415) (lf 981879282806915077)) (node (node (lf 1417261) (lf 9372080996614564446262) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 7010510430214329516058) (lf 52232775721031) (lf 52232775721031)) (lf 1040505) (lf 1144027563976278094))) (node (node (node (lf 1253509) (lf 119859250413626) (lf 1253509) (lf 1253509)) (node (lf 16711622837) (lf 720657310883774484) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 8117540274411494113342) (lf 140202833862875) (lf 140202833862875)) (lf 3490133)) (node (node (lf 3556941843) (lf 8043591158634331406380) (lf 3556941843) (lf 3556941843)) (node (lf 8486430125394151096454) (lf 7969822179145682452492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108541313192) (lf 11543830572)) (node (node (lf 55528894275619) (lf 918833285667848244) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912858267791) (lf 7674701299961603538964) (lf 114912858267791) (lf 114912858267791)) (lf 679987) (lf 95666437914670)) (node (node (lf 26941189316623) (lf 1008908577824047162) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769431) (lf 8117459189826991996954) (lf 66526963769431) (lf 66526963769431)) (lf 3326217) (lf 1144034161046044762)))) (node (node (node (node (lf 1204357) (lf 102266124582956) (lf 1204357) (lf 1204357)) (node (lf 3288719405) (lf 1144026463994675276) (lf 3288719405) (lf 3288719405)) (node (lf 104576584825608357357895706) (lf 8560118000500578123808) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440941)) (node (node (lf 5167521805) (lf 13825245262) (lf 5167521805) (lf 5167521805)) (node (lf 2072749) (lf 7231790286609372577804) (lf 2072749) (lf 2072749)) (lf 6510288977) (lf 3506533)) (node (node (lf 2214797333) (lf 9298077842039919706156) (lf 2214797333) (lf 2214797333)) (node (lf 14564335817) (lf 8560009904213916385294) (lf 14564335817) (lf 14564335817)) (lf 1941613) (lf 14630838362)) (node (node (lf 3288670247) (lf 7527109351664846848054) (lf 3288670247) (lf 3288670247)) (node (lf 101553310987325458780586000) (lf 8117288050842128351254) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1892535) (lf 837769595174993974))) (node (node (node (lf 565253) (lf 138550143057966) (lf 565253) (lf 565253)) (node (lf 11363716797751741530132) (lf 1035947767908483156) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6241869901) (lf 8191345248612301635616) (lf 6241869901) (lf 6241869901)) (lf 3178809)) (node (node (lf 927837190347636870) (lf 138552827412566) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 140200551866543) (lf 7305604284502109274124) (lf 140200551866543) (lf 140200551866543)) (lf 1013431976714764448) (lf 3482023)) (node (node (lf 1269787) (lf 9372080991117006307372) (lf 1269787) (lf 1269787)) (node (lf 51132458639373) (lf 7674539170375017906196) (lf 51132458639373) (lf 51132458639373)) (lf 909415) (lf 783720902088310828)) (node (node (lf 15637881001) (lf 1008906378532257846) (lf 15637881001) (lf 15637881001)) (node (lf 48933972369477) (lf 6125039693076896153626) (lf 48933972369477) (lf 48933972369477)) (lf 14020088513050675347548) (lf 1116994971095728186))) (node (node (node (lf 335879) (lf 117659958689846) (lf 335879) (lf 335879)) (node (lf 855785096552431766) (lf 9371954915616207143002) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1826911) (lf 8191210149419573297200) (lf 1826911) (lf 1826911)) (lf 3342663)) (node (node (lf 11879456909) (lf 136354877866086) (lf 11879456909) (lf 11879456909)) (node (lf 55530505150531) (lf 6493992581253686394892) (lf 55530505150531) (lf 55530505150531)) (lf 131407277777063) (lf 3473789)) (node (node (lf 6241296397) (lf 7896026217641687826484) (lf 6241296397) (lf 6241296397)) (node (lf 8707854109071898132620) (lf 7969732111551181389844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909361) (lf 94566926286892)) (node (node (lf 11068532859376786292748) (lf 9371864826031473524794) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232641372183) (lf 7674638252865355120666) (lf 52232641372183) (lf 52232641372183)) (lf 1024097) (lf 123154228576340))) (node (node (node (lf 1384593) (lf 136351925076026) (lf 1384593) (lf 1384593)) (node (lf 1531963) (lf 990873288526495764) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 8560280149878373056580) (lf 122610245099727) (lf 122610245099727)) (lf 3277145)) (node (node (lf 83572884127876) (lf 7527091331768779194412) (lf 83572884127876) (lf 83572884127876)) (node (lf 4899528773) (lf 8117450174931155845132) (lf 4899528773) (lf 4899528773)) (lf 893027) (lf 12214902838)) (node (node (lf 774711505958748292) (lf 918833286741590068) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 113813078204559) (lf 8117459186528457113620) (lf 113813078204559) (lf 113813078204559)) (lf 8121131093) (lf 819754097153851444)) (node (node (lf 105015240155307) (lf 9150512914241415659596) (lf 105015240155307) (lf 105015240155307)) (node (lf 103972048137830297584074776) (lf 8117540254620284813338) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277079) (lf 1144037459580928096)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (node (lf 11879702697) (lf 9298122896727891165262) (lf 11879702697) (lf 11879702697)) (node (lf 122610379350171) (lf 8560145022098342395936) (lf 122610379350171) (lf 122610379350171)) (lf 3522863)) (node (node (lf 918813498284261508) (lf 14362001492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638576148527) (lf 8191020978444014092300) (lf 34638576148527) (lf 34638576148527)) (lf 123710025212121) (lf 3424615)) (node (node (lf 5972959257) (lf 981879282807242796) (lf 5972959257) (lf 5972959257)) (node (lf 6107537483) (lf 8117504219226196017166) (lf 6107537483) (lf 6107537483)) (lf 892973) (lf 1089636)) (node (node (lf 3825541157) (lf 9150422830154240180278) (lf 3825541157) (lf 3825541157)) (node (lf 123709085556937) (lf 8191102048734865047574) (lf 123709085556937) (lf 123709085556937)) (lf 8121032793) (lf 100062269456391))) (node (node (node (lf 1613957) (lf 112162266251316) (lf 1613957) (lf 1613957)) (node (lf 12148056213) (lf 1144037459110920276) (lf 12148056213) (lf 12148056213)) (node (lf 6510321741) (lf 8117360116132747804708) (lf 6510321741) (lf 6510321741)) (lf 3309881)) (node (node (lf 5435957263) (lf 126458467762266) (lf 5435957263) (lf 5435957263)) (node (lf 1564833) (lf 8191048000041778364428) (lf 1564833) (lf 1564833)) (lf 827491) (lf 3473779)) (node (node (lf 119859250946194) (lf 9371765740242601426990) (lf 119859250946194) (lf 119859250946194)) (node (lf 100344827939107644646129676) (lf 8559982885914686996500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735143) (lf 837764092583575557)) (node (node (lf 3959808043) (lf 8265105215404137693238) (lf 3959808043) (lf 3959808043)) (node (lf 51132995510293) (lf 7674566195271317061658) (lf 51132995510293) (lf 51132995510293)) (lf 8523604031) (lf 963882479369502796))) (node (node (node (lf 335877) (lf 126456051843126) (lf 335877) (lf 335877)) (node (lf 94300641405253634983526424) (lf 9372081016405773746266) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701911) (lf 8560280138883256778800) (lf 69825498701911) (lf 69825498701911)) (lf 3490125)) (node (node (lf 14027202705) (lf 139654620758136) (lf 14027202705) (lf 14027202705)) (node (lf 109964384813188) (lf 7969741114352389636108) (lf 109964384813188) (lf 109964384813188)) (lf 1908841) (lf 3441023)) (node (node (lf 1297089471455625232) (lf 9371765743541136310324) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 52232238784583) (lf 8117315071340380995604) (lf 52232238784583) (lf 52232238784583)) (lf 860209) (lf 1135001673023848492)) (node (node (lf 11879686309) (lf 1008908577555513402) (lf 11879686309) (lf 11879686309)) (node (lf 14967054551) (lf 7674674281662374150170) (lf 14967054551) (lf 14967054551)) (lf 3449251) (lf 136348368306260))) (node (node (node (lf 1646761) (lf 13690896460) (lf 1646761) (lf 1646761)) (node (lf 11585104749883086422042) (lf 5682236762817187397644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008928926708973774) (lf 8191327255104513048646) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391835)) (node (node (lf 10256632912558071889926) (lf 7527109346167288709164) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5436416069) (lf 8560226075896518934540) (lf 5436416069) (lf 5436416069)) (lf 909355) (lf 13690830853)) (node (node (lf 56628540203047) (lf 981883680853753908) (lf 56628540203047) (lf 56628540203047)) (node (lf 131406606491791) (lf 8117540251321749930004) (lf 131406606491791) (lf 131406606491791)) (lf 8389566517) (lf 918833288956182580)) (node (node (lf 131403519221903) (lf 1035940071327039564) (lf 131403519221903) (lf 131403519221903)) (node (lf 136904298930377) (lf 8560289133987883630618) (lf 136904298930377) (lf 136904298930377)) (lf 3490077) (lf 139646433263621))))) (node (node (node (node (node (lf 548869) (lf 1144040758115811430) (lf 548869) (lf 548869)) (node (lf 131404458745999) (lf 8486466156383682871372) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117012018962432152) (lf 8560036935707285307424) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195173)) (node (node (lf 13624254603) (lf 126457528238156) (lf 13624254603) (lf 13624254603)) (node (lf 1532085) (lf 5682263784414951669772) (lf 1532085) (lf 1532085)) (node (lf 6510338141) (lf 8560280156475442823248) (lf 6510338141) (lf 6510338141)) (lf 3318163)) (node (node (lf 963853893275631750) (lf 9371783753541599313964) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512069) (lf 7010429358823966933006) (lf 13490512069) (lf 13490512069)) (lf 1958125) (lf 688133)) (node (node (lf 127005875364007) (lf 981883681524891700) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 5903651740395191353366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2040039) (lf 98962757812229))) (node (node (node (lf 1335443) (lf 100067235512366) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 9371981930616901648462) (lf 3691421747) (lf 3691421747)) (node (lf 120960977551514) (lf 8560181050895361425440) (lf 120960977551514) (lf 120960977551514)) (lf 3424565)) (node (node (lf 9961448974183116652550) (lf 16643981396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819325111) (lf 8191029985643268849676) (lf 12819325111) (lf 12819325111)) (lf 123710025113761) (lf 3391851)) (node (node (lf 10805780629) (lf 8265105209906579554348) (lf 10805780629) (lf 10805780629)) (node (lf 14698537163) (lf 8117243013746342936596) (lf 14698537163) (lf 14698537163)) (lf 8389500973) (lf 16644087928)) (node (node (lf 11342766245) (lf 918834386253217846) (lf 11342766245) (lf 11342766245)) (node (lf 1008921229322158224) (lf 8191237156723686408214) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16711884985) (lf 918836587491065914))) (node (node (node (lf 1171591) (lf 136351522422836) (lf 1171591) (lf 1171591)) (node (lf 31339772698647) (lf 8265123247394833252438) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 8560081975002093977638) (lf 8389369933) (lf 8389369933)) (lf 3506491)) (node (node (lf 5436088337) (lf 136354475212896) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 7010483400919983849484) (lf 4765294659) (lf 4765294659)) (lf 107598382910851810972958756) (lf 3449251)) (node (node (lf 6241394715) (lf 1008901980485746734) (lf 6241394715) (lf 6241394715)) (node (lf 130306155323589) (lf 7674566191972782178324) (lf 130306155323589) (lf 130306155323589)) (lf 7449731119) (lf 94566926155820)) (node (node (lf 12550791339) (lf 8486511180285328752694) (lf 12550791339) (lf 12550791339)) (node (lf 102762974726246480931749908) (lf 8117306067439661121562) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523849849) (lf 1135019265209892940))) (node (node (node (lf 1384583) (lf 113262180548666) (lf 1384583) (lf 1384583)) (node (lf 12416639129) (lf 1144050653250650212) (lf 12416639129) (lf 12416639129)) (node (lf 12913288357932668993614) (lf 7969930293024530235454) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3375445)) (node (node (lf 10403094675) (lf 7527082324569524437036) (lf 10403094675) (lf 10403094675)) (node (lf 98530627489893313900199942) (lf 8117360102938608271372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121032805) (lf 1089543)) (node (node (lf 11208532131) (lf 8264979113515059462196) (lf 11208532131) (lf 11208532131)) (node (lf 100949364644899552838074382) (lf 8560081965106489327636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958547) (lf 95666437783598)) (node (node (lf 8707655931444491223180) (lf 9371909862027747311674) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348821) (lf 8117423161029972967450) (lf 53332287348821) (lf 53332287348821)) (lf 3227913) (lf 119855693725786)))) (node (node (node (node (lf 548883) (lf 1144052852743716988) (lf 548883) (lf 548883)) (node (lf 8781505959783715618958) (lf 9371927886321861476428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232909840411) (lf 7674674284960909033504) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 7453250302387237781643) (lf 13825114190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16980074669) (lf 6493920523659648335884) (lf 16980074669) (lf 16980074669)) (lf 6510321753) (lf 3391845)) (node (node (lf 2214797335) (lf 8043699245025388494892) (lf 2214797335) (lf 2214797335)) (node (lf 14027399365) (lf 7010456380421731205134) (lf 14027399365) (lf 14027399365)) (lf 1958059) (lf 14362386518)) (node (node (lf 8486322024707362447494) (lf 1144013269855141940) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6510223439) (lf 8191048005539336503318) (lf 6510223439) (lf 6510223439)) (lf 2089175) (lf 1135006071070359604))) (node (node (node (lf 106501) (lf 11677630510) (lf 106501) (lf 106501)) (node (lf 29140480991253) (lf 1144031961552699476) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294605) (lf 8117540257918819696672) (lf 51133398294605) (lf 51133398294605)) (lf 3408183)) (node (node (lf 927820697673220230) (lf 123159664394326) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17114325175) (lf 6493947545257412608012) (lf 17114325175) (lf 17114325175)) (lf 123709622460577) (lf 3539307)) (node (node (lf 14563942553) (lf 9371927868729675431980) (lf 14563942553) (lf 14563942553)) (node (lf 51132727140421) (lf 6493947549655459119124) (lf 51132727140421) (lf 51132727140421)) (lf 15906480301) (lf 16912539772)) (node (node (lf 12416524453) (lf 9371873831031705026614) (lf 12416524453) (lf 12416524453)) (node (lf 5704933443) (lf 8191291199919214952470) (lf 5704933443) (lf 5704933443)) (lf 1007707) (lf 1008908580038639674))) (node (node (node (lf 57349) (lf 112162400469046) (lf 57349) (lf 57349)) (node (lf 11437260579666835947542) (lf 9372062999808240975958) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 139103322218701) (lf 8191183127821809025072) (lf 139103322218701) (lf 139103322218701)) (lf 3547567)) (node (node (lf 11879456911) (lf 16643981412) (lf 11879456911) (lf 11879456911)) (node (lf 13624713411) (lf 8117288045344570212364) (lf 13624713411) (lf 13624713411)) (lf 13208364209916567371814) (lf 3391869)) (node (node (lf 2214764557) (lf 9372080992216517935150) (lf 2214764557) (lf 2214764557)) (node (lf 130306960629901) (lf 8560009907512451268628) (lf 130306960629901) (lf 130306960629901)) (lf 17114718383) (lf 981879285692973100)) (node (node (lf 24741897609229) (lf 918836584202731578) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775720983) (lf 7969741122048971030554) (lf 52232775720983) (lf 52232775720983)) (lf 8523817057) (lf 117653516222469))) (node (node (node (lf 1384581) (lf 123157785346106) (lf 1384581) (lf 1384581)) (node (lf 16711622825) (lf 792714904921833492) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162959) (lf 8560262132181328658494) (lf 123710025162959) (lf 123710025162959)) (lf 3424599)) (node (node (lf 3556974613) (lf 8264952087519248678956) (lf 3556974613) (lf 3556974613)) (node (lf 8486466154191170060422) (lf 8117396131735627300876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1117020816129196200) (lf 11678048302)) (node (node (lf 55528894341157) (lf 7896125296833490157620) (lf 55528894341157) (lf 55528894341157)) (node (lf 131406606508239) (lf 8117423157731438084116) (lf 131406606508239) (lf 131406606508239)) (lf 13651140117477859147826) (lf 1116988374025961518)) (node (node (lf 34637904994319) (lf 9371954898024021098554) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526963769429) (lf 7969930273233320935450) (lf 66526963769429) (lf 66526963769429)) (lf 3195149) (lf 123154228609120)))) (node (node (node (node (lf 1335429) (lf 112161729380396) (lf 1335429) (lf 1335429)) (node (lf 3288703017) (lf 9371981929517390020684) (lf 3288703017) (lf 3288703017)) (node (lf 104576584816600607743361050) (lf 7674701306558673305632) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457325)) (node (node (lf 5167751181) (lf 136353267253326) (lf 5167751181) (lf 5167751181)) (node (lf 16980025517) (lf 7674512144379207122956) (lf 16980025517) (lf 16980025517)) (lf 53332287299617) (lf 3539301)) (node (node (lf 3825410069) (lf 9371864818334892130348) (lf 3825410069) (lf 3825410069)) (node (lf 15638077641) (lf 7305658328797149446158) (lf 15638077641) (lf 15638077641)) (lf 893029) (lf 15033475168)) (node (node (lf 3825541159) (lf 837769591886659638) (lf 3825541159) (lf 3825541159)) (node (lf 123709085573325) (lf 8191075027137100775446) (lf 123709085573325) (lf 123709085573325)) (lf 1761463) (lf 918834388467810358))) (node (node (node (lf 1155205) (lf 139649654702126) (lf 1155205) (lf 1155205)) (node (lf 11363716796102272647188) (lf 1135026961187029076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8389369947) (lf 8560280130087163756576) (lf 8389369947) (lf 8389369947)) (lf 3211577)) (node (node (lf 1140973581) (lf 139652339056726) (lf 1140973581) (lf 1140973581)) (node (lf 1144019321196298414) (lf 7674539165976971395084) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1013431976714698912) (lf 3359091)) (node (node (lf 6107389979) (lf 7527082325669036064814) (lf 6107389979) (lf 6107389979)) (node (lf 100344827939109294114947140) (lf 7969687075554907602964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1040495) (lf 810742494416699397)) (node (node (lf 1400875) (lf 100062269702198) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 6493974574551758274586) (lf 48933972369429) (lf 48933972369429)) (lf 16980484317) (lf 1135009369605242938))) (node (node (node (lf 598023) (lf 119858981978166) (lf 598023) (lf 598023)) (node (lf 1515577) (lf 1144034160576069722) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 8117450194722365145136) (lf 53332690034775) (lf 53332690034775)) (lf 3375437)) (node (node (lf 14026940557) (lf 138553901154406) (lf 14026940557) (lf 14026940557)) (node (lf 55530505183301) (lf 8117306059743079727116) (lf 55530505183301) (lf 55530505183301)) (lf 15638257831) (lf 3506557)) (node (node (lf 1279072873855795220) (lf 8043600170231632674868) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 8707854107422429315212) (lf 8117306064141126238228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449747505) (lf 94564711235591)) (node (node (lf 11068532857727317475340) (lf 927843784531230778) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12617996333166656897094) (lf 8117360110635189665818) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 991329) (lf 6711574533))) (node (node (node (lf 1646737) (lf 138550948364346) (lf 1646737) (lf 1646737)) (node (lf 11585104751532957909034) (lf 999880487781253140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612375) (lf 7969930297422576746566) (lf 140202699612375) (lf 140202699612375)) (lf 3293529)) (node (node (lf 810731505810817156) (lf 819749695819005996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5436416071) (lf 8117459182130410602508) (lf 5436416071) (lf 5436416071)) (lf 893003) (lf 12214919222)) (node (node (lf 810742502000967812) (lf 9371864822732938641460) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 122609439694991) (lf 7969930269934786052116) (lf 122609439694991) (lf 122609439694991)) (lf 8121131061) (lf 837768490630152197)) (node (node (lf 97318524510351) (lf 9371873843126332932172) (lf 97318524510351) (lf 97318524510351)) (node (lf 103972048137830297449857048) (lf 8191327230915257237530) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293463) (lf 126452763508836)))) (node (node (node (node (lf 1597575) (lf 11543543852) (lf 1597575) (lf 1597575)) (node (lf 11879702673) (lf 9298140911126400680014) (lf 11879702673) (lf 11879702673)) (node (lf 122610245001371) (lf 7674728328156437577760) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 7527046280383705464964) (lf 14630469716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 69823216705591) (lf 8559955859918876213260) (lf 69823216705591) (lf 69823216705591)) (lf 123710025212113) (lf 3457383)) (node (node (lf 5973155865) (lf 1008900880974118956) (lf 5973155865) (lf 5973155865)) (node (lf 6107553867) (lf 8191327224318187470862) (lf 6107553867) (lf 6107553867)) (lf 8389501029) (lf 15435874309)) (node (node (lf 7046766629) (lf 9371783759039157452854) (lf 7046766629) (lf 7046766629)) (node (lf 123709085556881) (lf 8191147084731138834454) (lf 123709085556881) (lf 123709085556881)) (lf 8121032761) (lf 1116992772072472630))) (node (node (node (lf 122887) (lf 113261777895476) (lf 122887) (lf 122887)) (node (lf 101167217803412) (lf 126450683117652) (lf 101167217803412) (lf 101167217803412)) (node (lf 8389402717) (lf 8117423166527531106340) (lf 8389402717) (lf 8389402717)) (lf 3359035)) (node (node (lf 2214731789) (lf 136354072559706) (lf 2214731789) (lf 2214731789)) (node (lf 1515697) (lf 8559982881516640485388) (lf 1515697) (lf 1515697)) (lf 843875) (lf 3506547)) (node (node (lf 119859250946186) (lf 8264979110216524578862) (lf 119859250946186) (lf 119859250946186)) (node (lf 100344827939109294114897932) (lf 6125039689778361270292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449927759) (lf 837764097616855084)) (node (node (lf 3959775243) (lf 8265123229802647207990) (lf 3959775243) (lf 3959775243)) (node (lf 102762974726248130400632900) (lf 7969714100451206758426) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884496544365527102) (lf 981896874993221637))) (node (node (node (lf 598021) (lf 136351656640566) (lf 598021) (lf 598021)) (node (lf 11511308765289750265880) (lf 1035951066443448416) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 7674701319752812838968) (lf 52232909938767) (lf 52232909938767)) (lf 3408207)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (node (lf 112163408068740) (lf 8117315066942334484492) (lf 112163408068740) (lf 112163408068740)) (lf 7047274597) (lf 3473791)) (node (node (lf 15100813465) (lf 7527109350565335220276) (lf 15100813465) (lf 15100813465)) (node (lf 44535523106831) (lf 8560036929110215540756) (lf 44535523106831) (lf 44535523106831)) (lf 7047094321) (lf 1144008872278605868)) (node (node (lf 11879686285) (lf 102261292957754) (lf 11879686285) (lf 11879686285)) (node (lf 122610110881943) (lf 8117396139432208695322) (lf 122610110881943) (lf 122610110881943)) (lf 3514795) (lf 139646903238740))) (node (node (node (lf 7379454317793767374980) (lf 117661435084876) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 94905178124557991190806554) (lf 5903597691702104670220) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621479638) (lf 8191345269503022563398) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3440987)) (node (node (lf 10256777027746147745798) (lf 837764094328520748) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286981) (lf 8117540246923703418892) (lf 5973286981) (lf 5973286981)) (lf 811083) (lf 13691297868)) (node (node (lf 88858040197222780681601030) (lf 1008905279020630068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125297862) (lf 8191327227616722354196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852564565) (lf 98964972666932)) (node (node (lf 96218744414351) (lf 1135019264605585484) (lf 96218744414351) (lf 96218744414351)) (node (lf 136904298930329) (lf 7674584212968361459744) (lf 136904298930329) (lf 136904298930329)) (lf 3522845) (lf 139646903238756))))) (node (node (node (node (node (lf 90119) (lf 1135043453861691397) (lf 90119) (lf 90119)) (node (lf 7010555477762724118670) (lf 9371909871923351961676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9150593986187843141784) (lf 7674638256163890004000) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3227941)) (node (node (lf 10403045515) (lf 136353133035596) (lf 10403045515) (lf 10403045515)) (node (lf 1532077) (lf 5903624713299868942348) (lf 1532077) (lf 1532077)) (node (lf 6510338137) (lf 8191345279398627213400) (lf 6510338137) (lf 6510338137)) (lf 3342687)) (node (node (lf 963870386017198214) (lf 7600977387255553949740) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14027399367) (lf 7305586271203111387150) (lf 14027399367) (lf 14027399367)) (lf 1941707) (lf 1089620)) (node (node (lf 6715398561535624495238) (lf 9371927873127721943092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 7305604289999667413014) (lf 1712209) (lf 1712209)) (lf 2040023) (lf 98964972798004))) (node (node (node (lf 1597587) (lf 102266258800686) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 981902372551442516) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 7969930276531855818784) (lf 122060489179290) (lf 122060489179290)) (lf 3473717)) (node (node (lf 113811198713999) (lf 16912449620) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325103) (lf 5903651734897633214476) (lf 12819325103) (lf 12819325103)) (lf 123709890961617) (lf 3441003)) (node (node (lf 12416393365) (lf 9150548925446248644652) (lf 12416393365) (lf 12416393365)) (node (lf 13893197963) (lf 8191029990041315360788) (lf 13893197963) (lf 13893197963)) (lf 7315497005) (lf 16644104312)) (node (node (lf 11879653543) (lf 8486421108292781178934) (lf 11879653543) (lf 11879653543)) (node (lf 1008921229187940496) (lf 8560172038198548529174) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136904768684216) (lf 102260219002885))) (node (node (node (lf 1237127) (lf 138550545711156) (lf 1237127) (lf 1237127)) (node (lf 30239992635415) (lf 9298140915524447191126) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977997) (lf 7674674288259443916838) (lf 123709890977997) (lf 123709890977997)) (lf 3522875)) (node (node (lf 5436219409) (lf 138553498501216) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 7231844329804901122060) (lf 5033746499) (lf 5033746499)) (lf 107598678076771388835266596) (lf 3187075)) (node (node (lf 1812111373) (lf 95664223191086) (lf 1812111373) (lf 1812111373)) (node (lf 114912724033677) (lf 7969714097152671875092) (lf 114912724033677) (lf 114912724033677)) (lf 16040911055) (lf 94563637493767)) (node (node (lf 11745452171) (lf 9371954895824997842998) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400518164) (lf 8191093043734633545754) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1040509) (lf 1144026464464650316))) (node (node (node (lf 1646727) (lf 12482936890) (lf 1646727) (lf 1646727)) (node (lf 16711622839) (lf 9372063008604333998182) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 8117504245614475083838) (lf 123710025195735) (lf 123710025195735)) (lf 3424597)) (node (node (lf 10403111059) (lf 810742496564248620) (lf 10403111059) (lf 10403111059)) (node (lf 98531217821735768226848774) (lf 8560081960708442816524) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 136355080093896) (lf 11543814188)) (node (node (lf 11476967587) (lf 837768493448773684) (lf 11476967587) (lf 11476967587)) (node (lf 114912858300559) (lf 7969822183543728963604) (lf 114912858300559) (lf 114912858300559)) (lf 811091) (lf 981880385204600878)) (node (node (lf 1433647) (lf 981886980059775034) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 8117450182627737239578) (lf 66526426882133) (lf 66526426882133)) (lf 3260681) (lf 119855827943514)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98967589650476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 9371954907919625748556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961290) (lf 7969822190140798730272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309863)) (node (node (lf 1155085) (lf 117661569302606) (lf 1155085) (lf 1155085)) (node (lf 1482925) (lf 6789068428839538032652) (lf 1482925) (lf 1482925)) (lf 6510321745) (lf 3424613)) (node (node (lf 3825410071) (lf 8486421102795223040044) (lf 3825410071) (lf 3825410071)) (node (lf 14564270277) (lf 8117261024846317568014) (lf 14564270277) (lf 14564270277)) (lf 1663147) (lf 14362402902)) (node (node (lf 8486322024707295297670) (lf 9372062981116543303732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465169) (lf 7305631311597431685142) (lf 5436465169) (lf 5436465169)) (lf 2089143) (lf 1144013269854748677))) (node (node (node (lf 172037) (lf 123156980039726) (lf 172037) (lf 172037)) (node (lf 31339638464533) (lf 1008926169741606996) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605909) (lf 8191327234213792120864) (lf 68725718605909) (lf 68725718605909)) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 14362116182) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 17114325167) (lf 6789095450437302304780) (lf 17114325167) (lf 17114325167)) (lf 1013431976714764496) (lf 3285391)) (node (node (lf 14564139161) (lf 9371954890327439704108) (lf 14564139161) (lf 14564139161)) (node (lf 44535388872717) (lf 6789095454835348815892) (lf 44535388872717) (lf 44535388872717)) (lf 138554371571884) (lf 17046741118)) (node (node (lf 15637749925) (lf 963870381587464246) (lf 15637749925) (lf 15637749925)) (node (lf 5704933395) (lf 8191327228716233981974) (lf 5704933395) (lf 5704933395)) (lf 1007675) (lf 102261292744709))) (node (node (node (lf 139271) (lf 113261912113206) (lf 139271) (lf 139271)) (node (lf 11437260579116744491030) (lf 1008926170010091610) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160135155916) (lf 8560118009296671146032) (lf 123160135155916) (lf 123160135155916)) (lf 3227975)) (node (node (lf 14026940559) (lf 16912449636) (lf 14026940559) (lf 14026940559)) (node (lf 13624729795) (lf 8191075021639542636556) (lf 13624729795) (lf 13624729795)) (lf 13208364209366475784230) (lf 3416479)) (node (node (lf 6241394709) (lf 7527091336166825705524) (lf 6241394709) (lf 6241394709)) (node (lf 8707854109071898132676) (lf 6493992585651732906004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040714415) (lf 1008900883457245228)) (node (node (lf 26941055082509) (lf 8265060181606887161914) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 8117315074638915878938) (lf 48934106488855) (lf 48934106488855)) (lf 1040481) (lf 119852807913477))) (node (node (node (lf 1646725) (lf 12483067962) (lf 1646725) (lf 1646725)) (node (lf 16711622809) (lf 855765299705135124) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 8560181070686570725444) (lf 140202833862871) (lf 140202833862871)) (lf 3490135)) (node (node (lf 5704687637) (lf 9371756731943835041836) (lf 5704687637) (lf 5704687637)) (node (lf 8486466157489772093574) (lf 7674701295563557027852) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1117020816129196200) (lf 12080685108)) (node (node (lf 88253503491431971867082756) (lf 8043699249423435006004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609573945487) (lf 8117450179329202356244) (lf 122609573945487) (lf 122609573945487)) (lf 8389599349) (lf 1135002772535476270)) (node (node (lf 91277957880799342247591950) (lf 1144016568390025274) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 66526426865737) (lf 8117504225823265783834) (lf 66526426865737) (lf 66526426865737)) (lf 3244303) (lf 123154362826848)))) (node (node (node (node (lf 1597573) (lf 11543412780) (lf 1597573) (lf 1597573)) (node (lf 11215841098488869093392) (lf 9372081008709192351820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825607806998102042) (lf 7969849211738563002400) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506477)) (node (node (lf 81000834017446539126980612) (lf 138552290541646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 138550948823212) (lf 7969660049559096819724) (lf 138550948823212) (lf 138550948823212)) (lf 6510288929) (lf 3359079)) (node (node (lf 5972893717) (lf 9371873825534146887724) (lf 5972893717) (lf 5972893717)) (node (lf 15638143177) (lf 7969885230639977381902) (lf 15638143177) (lf 15638143177)) (lf 1024109) (lf 15033491552)) (node (node (lf 7046766631) (lf 8043618185729653817398) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573321) (lf 8191093041535610290198) (lf 123709085573321) (lf 123709085573321)) (lf 2039929) (lf 981884783251111990))) (node (node (node (lf 1220741) (lf 100067638165556) (lf 1220741) (lf 1220741)) (node (lf 11363716797751741415444) (lf 1144034160575987796) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332555767885) (lf 8560289137286418513952) (lf 53332555767885) (lf 53332555767885)) (lf 3227961)) (node (node (lf 2214731791) (lf 123159932829786) (lf 2214731791) (lf 2214731791)) (node (lf 1564857) (lf 7969687071156861091852) (lf 1564857) (lf 1564857)) (lf 1013431976446263456) (lf 3391859)) (node (node (lf 102264984453258) (lf 7527091332868290822190) (lf 102264984453258) (lf 102264984453258)) (node (lf 100344237589254090412032012) (lf 8117261028144852451348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 909391) (lf 810742499852582956)) (node (node (lf 3154485291) (lf 1035927976699134006) (lf 3154485291) (lf 3154485291)) (node (lf 51133264076821) (lf 6789122479731647971354) (lf 51133264076821) (lf 51133264076821)) (lf 16980476124) (lf 1144016568860000314))) (node (node (node (lf 139269) (lf 123157516910646) (lf 139269) (lf 139269)) (node (lf 66524279136309) (lf 9371981937213971415130) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 8117504237917893689392) (lf 69825498701915) (lf 69825498701915)) (lf 3440973)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (node (lf 55531042086981) (lf 8560027917512914272268) (lf 55531042086981) (lf 55531042086981)) (lf 128108608413863) (lf 3383707)) (node (node (lf 1279072873453092876) (lf 8264961099116549947444) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8707854109071898083468) (lf 8560027921910960783380) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315726417) (lf 1035922481221517356)) (node (node (lf 11879686315) (lf 9150512904345811009594) (lf 11879686315) (lf 11879686315)) (node (lf 12617969311018801217558) (lf 8191147086930162090010) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3162371) (lf 8926298196))) (node (node (node (lf 1384601) (lf 139650460008506) (lf 1384601) (lf 1384601)) (node (lf 11585104751532957909018) (lf 936833391532834842) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 8117504250012521594950) (lf 140202699612367) (lf 140202699612367)) (lf 3342681)) (node (node (lf 98966046916740) (lf 9150404810258172526636) (lf 98966046916740) (lf 98966046916740)) (node (lf 5973286983) (lf 7969930265536739541004) (lf 5973286983) (lf 5973286983)) (lf 892971) (lf 12483338298)) (node (node (lf 810742502202318980) (lf 9371873829932193398836) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 122609439662223) (lf 8117504222524730900500) (lf 122609439662223) (lf 122609439662223)) (lf 8389566565) (lf 837768495663366196)) (node (node (lf 97318524477583) (lf 963882476215369804) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709622509769) (lf 8191345245313766752282) (lf 123709622509769) (lf 123709622509769)) (lf 3326231) (lf 136348368306276)))) (node (node (node (node (lf 1204363) (lf 136350985551916) (lf 1204363) (lf 1204363)) (node (lf 11879686313) (lf 9371927887421373104206) (lf 11879686313) (lf 11879686313)) (node (lf 122060556427466) (lf 7969876233336327274528) (lf 122060556427466) (lf 122060556427466)) (lf 3244337)) (node (node (lf 918828891447050372) (lf 15033172052) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 69823216705583) (lf 5903633720499123699724) (lf 69823216705583) (lf 69823216705583)) (lf 123710025212065) (lf 3506535)) (node (node (lf 10268893333) (lf 1116987273641623596) (lf 10268893333) (lf 10268893333)) (node (lf 13893214411) (lf 8191345238716696985614) (lf 13893214411) (lf 13893214411)) (lf 7315693645) (lf 15436128358)) (node (node (lf 3825606697) (lf 918834385179476022) (lf 3825606697) (lf 3825606697)) (node (lf 1008921229322191048) (lf 7674674279463350894614) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8120901689) (lf 1135007170581987382))) (node (node (node (lf 188423) (lf 12080283700) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 1135043453861691476) (lf 1499191) (lf 1499191)) (node (lf 68725718556749) (lf 8560172045895129923620) (lf 68725718556749) (lf 68725718556749)) (lf 3391803)) (node (node (lf 3288473613) (lf 138553095848026) (lf 3288473613) (lf 3288473613)) (node (lf 1515681) (lf 6125039685380314759180) (lf 1515681) (lf 1515681)) (lf 57731139018789) (lf 3539315)) (node (node (lf 981886983751221386) (lf 9371864819434403758126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 114912724082829) (lf 6493974571253223391252) (lf 114912724082829) (lf 114912724082829)) (lf 7449927727) (lf 918828887084204037)) (node (node (lf 11745468587) (lf 8486484158687564480566) (lf 11745468587) (lf 11745468587)) (node (lf 102762089264516544363790356) (lf 8117288053041151606810) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114587327) (lf 112156897542149))) (node (node (node (lf 79791760605869320014184452) (lf 138550679928886) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11511308765289616048152) (lf 1144037459110953056) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 7969930289725995352120) (lf 69825364451415) (lf 69825364451415)) (lf 3457359)) (node (node (lf 1543675923) (lf 7527055302971760164908) (lf 1543675923) (lf 1543675923)) (node (lf 112163609419908) (lf 8560036924712169029644) (lf 112163609419908) (lf 112163609419908)) (lf 66527500755045) (lf 3506559)) (node (node (lf 15100813457) (lf 837768492375031860) (lf 15100813457) (lf 15100813457)) (node (lf 52232238784527) (lf 7231916391796985692180) (lf 52232238784527) (lf 52232238784527)) (lf 663601) (lf 810743599364210734)) (node (node (lf 15906250925) (lf 1116994970223018042) (lf 15906250925) (lf 15906250925)) (node (lf 14564384967) (lf 8191183115727181119514) (lf 14564384967) (lf 14564384967)) (lf 3547567) (lf 981902372551442437))) (node (node (node (lf 9597722763) (lf 119860458373196) (lf 9597722763) (lf 9597722763)) (node (lf 12819325083) (lf 6124958620587021942796) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621446862) (lf 8117540284307098763344) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3473755)) (node (node (lf 84023517546404981246148614) (lf 7896044227642150830124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5973352521) (lf 8191345237617185357836) (lf 5973352521) (lf 5973352521)) (lf 811051) (lf 13691314252)) (node (node (lf 88859811084653856798556166) (lf 98962758074420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191291231262545068174) (lf 8560262109091584475156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852564533) (lf 963869285229969460)) (node (node (lf 105015105904783) (lf 1144026463994544204) (lf 105015105904783) (lf 105015105904783)) (node (lf 1117015867454570696) (lf 7969732118148251156512) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3178785) (lf 139647037456484))))))
set_option maxRecDepth 524288 in
private def p19397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286e06680b08daf06dc343437f8a160dfa367c67d08211b1e08c8cbc801f003c2f1461b8636186a362c5ad19851b062d48ca88d7f011468b46bd8032286a2b5c31b0ad504f62d7813c8bb7149c2ed46bb897a344a359c14f1a0d1abe2d78b3c8d5312f467846a78b5633fa34bc047197d186e2d6861a84f316bc13c44c189761302265c4bd099505be018816e812f00b404b40ff807e03fa07ec03f01f9040601f810081f700fc07d40a5807a02920bfc04102fd05f6020817c830301040c0468f8b5e322a172c04305c90b9e02182e6899b12f4266468d8d9e1a32344c6d70d4d194636b86968c1b1abc30646218d5e1882327c6af0ca1182e360860a8c9b1b04327462b8c9a18aa30cc64d0c3117f632685fc8cdf1a24337466b8d1219aa32dc6890cb517ee34485fa8d0f1acc35446258d8a1892333c6c50ccd1a16362868e8c97192c34346778c9619da331c64b0cc5194e32586528c1f1a14307400f8d8e003a324c6c70c91182636386088adb1afc2b646b58d7a15b2356c6bb0ad91a9e35a856c8a071ab428145eb8d4e140a02fc5eb00bd17a62f4805e8bc7178c02f42758b5e09d213ec5af04f909de2d7827684f716bc13d45b38b5216ca2dec5ab0b79104e2d68412882f16b420b440f8b5a103a208c5ad082110562d68414898712ec26144c589761312263c4bb098d32be2938cae859f012c1674d0f808a343a662c0471989338e0228ce2992f11dc64b409981a60262084c047021132e60d28cb881e300dc07841878092061a0c4c0490311062e024818a831f01240c742ed80960bb2175c04b05d50ba602582e885df012c177418d809206320b9c03902e5027e01a809e813700d404d40f7806e03da079c03701e502be02280ae816701140594ca3806e328a082c0470209041e02381068163011405840ab808a02aa056c0450159027601a809c814300d405040f5806e03d2081c047020503e601b80f882e300e40b84177807205da0bac03902e90b6601d82d885bb00ec16e42db80760b6a16fc03b05bd342e0228d108baf16a4685400f8bae003a68bc0ab011234560458510970b11ac09d4b21883604ea54fca9f1642051c5c24d138a761332688c0cf06ce343a167c2cf05d5343e04580ac9a1b225c23188b283a314840b681d09a1716b42d58a5a9a13012c1f04d03984212fc6004a1b80460c9c50d4ceb95e22db40a68c1894170fec67549fd9a0627f42188a0a9a0f05040a68ab89a0b2b145a181531831340e2208433146918f65b78be7028e2bca2e4c5c90e2914fe25e853f02f613322f0c5e10c790eee2bb851d097616a434586230d96131c11a83bb0b65340631386158d661852648c31d09d12ece5da8b3f028e2b0259ec1bb19212afe5d98abf028e2cf20ebc1d70a2133fe1d8845f0821197e359865e99ef00dc01c8cf699fb16bc0dd829b04e933ee11886918d221acc3134cf98d1e1b143094ca5994a15b2679c037007233ca5aec22f16b933de135823c99eb1acc3484cf384ce08f2678c53b0995179636085e500bd33be34786c50da133b60ca8cbc8ce3056c33883f28be31b1c2f84ceb87fa01f250ec69d0cfd1ade36786b70ad9286e17683848c5f1b1431747ff8afe1ae636286b90ad919c633886c10c011b263648a1b148d1b2622f8463143917b636485ec8fcf1f9c3f2807c8fdf19941e046df8fda1fbc03e45e780be179c33946078d82181a340c7fd0ffe01f209ec45f0762104434086890c8a1b7c13c84fb0b7904ee09e801f0275286e2308a1a8c8f191c32686828cdb1b14336456b8b5e04d4219856a99d319343234ce7862a13c2318c6310d3b1acc34e4cc78b5e0a746634ce5993a1b2a665c4bd1995338e06680ac99c30b8c2654cdf854a0a0a66ec31f069d336e2f3805e99b3180431bc6c10c6d19d633a863b8d0a18ea2f0c5e10c211aa635485028d9b15e44c045d98bb21b3266bc1c50a2119e636b8678880701d403c81608213039c08443ff87fe01e420144cf897a133a351c5e10d46140a66ac5b30a061b2c36b86a28c2f196c34486168bbb1774340467b8d9e19ea1d1c3a30cf5334e013813899a31b4c32cc6b30cb1333e28d8389199b0c6404a83388c370eac216840e8bbf177c30d469b8d8a1a6a352c6a50a05332e17184ce9993140c33f86b30d51331e1148274998b048c0814cc3881e0ce433c86d70ca9330633c86d70d9532fe05980b1003e01c40824cbd84ba017c31c85e78d5e179a04cc03503ba026265dc4d90a2132e60b28172838301240df81c1031103c607280f09857156c2af8c2a996f00d404c46058d921812659c049196532d60d2804902ca062a659c18b002a01f2658c049034e06322b5c27b0ad61052657c16d0bb532b6136826f00f932ae18a807c995332a42d986cb0bc218f435a827509fe15b2654c4f309ee329e2b68275194b1ae436286409947038c07b4ca188d2325a2edc44105ae15f404a84bb098e1a3c2ed86130cae0754280833a8d57196c28185dd0d55327e2a78384993b1b5c31e43a38bb21b621cfc39f00ea0e8a0eac52703a9323e25d857f0a42323a64dc321084932662398c97864a107a64ac4731919324e36c863f8d9e18fa0eac09503a932461138274991f05b42634c8d864a109a352c6cf0d49322e114827a89d316b41d5842f081d139e273807b09d1) (ReplayFast.packedGroup 6 0x149622185249a3711a468d4e6d819239b24fcc07f13f139f60928da89bfb03246fe4d4b860a352a65cc039197139ee0dc829d04e939e61d88a289cef191c13d43a3874616f273ac317081106c618a81b109e139ce06a80a09ce30c4c2024e6f879e038407f4e6d80fe194c2a780aa9cd7153c69f400d80860f3c000c00d000a00042f980fe9c1f00fc08885e49a2b03340578e0f1a2939a60e382031a29399e28383809ccb0fe41f04e6380e20e92730c0d902c1397e09681608c43162c27346038c42180a655c1b11955397606c83a682e700a40b94e5b8a0213ec32f869d06c6156426541f583ea396606686be9caf0c6419a4e559ad608946b14e53860e0baa728c8b5113211744604db98a9a1442106c0751b71081e106850d040d10f621e889f087a110c463434b86960fd221ec4390879393e0658d2e887b10f44534e4d824a36a42124e4b8046009c09b84249903034463dc081196d2c7658e8c8106ba31ea71cccdb0ce60fca166c2d91c720b341be4e4982c605f2723c03305f6336a174c30706d60ba2700c0d51c0139161b780cf0159390e1b580ac9c83007c65b4e3f86160bb271ec317080938ee0688cb69c730b2c18282d89c6f0c3c2004de98b1e15342c58de9041138d617a82e49c6706cc03e4e318c7617d2717c58f08f938b618482e89c5701fc064809a9c53038c08247318e621cbc03e4e278a96170a70bc313095a101a072c0e51c2d3896009801b00f9388e008801900f9133e35b8699099d27f62c3858505d919d61ca83fe87eb020c0428510834b0fd433a825e82cb06940b249f9819232da1b3c36706e214421b9c9fd088610d422289f883f70dcc1bc851083eb07d40fd85109c43035419f808501390b3e18584d7059d387e0208e1d8bd2386e31d8258998b039c6624e198336090c12c4e17825203ca70ac37705d1384e23e847f064a1092708c189004202aa002c64f19b60014172460181861802707c08903ea02ba655c0db195538360fb8189004202ba705c4c31c131a3434c400b801605ba703c0c900fe02aa702c30f05b5380e08f80e301e538061a4809a9bff0064030809a9beb37d40794dfd80fe02ba6fdc12501f137e607280f69bef32743114df5803e026a6f9c10d01f937c628084149bdf049c07c46018bca18026f6c07900ee13aa2f3c0db07490fc62f383f08c9b19341c9420b8a0a14241054deb864a0e02300c60102b537a60d4818a82cb05940b84dcb8ae2372a6f3c0cb1a7d37961908447084506b60d6817699c312f46704de38ab20d8a6f0c4670841377e2338d109bbb33d433f4ddb89820cd46ecc65b0d25375e0d781769bab0c4416f4dd3844a1a226e8c31105b1373e0dc82749b9b0c541d24dcb89ca13026e4c39f074e033c1c24dc780fe032465b809b0ca602ac6bac31f0a9e35d21abc54904110d461ab850706a1371609280f29b8700b406085e287070c541d3437f86fe0e0a6e0c043007e2eaa6dfc4ef1b7b01dc2034dbb81b60e9a6dcc071080d36de282850b06a536d66da83ed07d624626dac91f07ca249a6bac52d1ae936ce03d8073074936c619f834b0a2136be0cd8031007e043c66d4dad8d3a1ab26d5c02705b536a607280f29b4f020404d4b5185960b62329c07f019202b2006ccdb00be17cc32980ff001a0b924c0c57d0afe15c44c04a3587620ea451a464b805e00cc0188b5088cb119432585f69a9b15ec6a64da585b60d3a6d1c12901f136860e28cde9b3f0f940778d9d87520f026cdc0d10141366609081069b2f032c0584087810e04e26cac0c90141364e2a185bc9b2318941194d8f81de08ca6c6c2251ac9362e1598d888a4b15e42924d718a3e35c26c4c1c50505361e25d857d0d71361618d833a9b0703bc1e245f98cf217e26c0c50d050535fe07781569afb01c40794d7b862e13c26bcc16d0afe130a6bbc50104f935d60df85109ae70eac2084d7185ae131a31bc61f0c6e097a6b7c4fd081d35b62bd8524827b04d409e4d6b8af616ca6b4c3e70779359e08f81028c6318c41254d65897a1ae236bc5450dad358e34486ca9ac313fc6a041238246041a6afc62b0ad93576039807702c10a0614085109ab701c41d34d598242040a6a1c3a91a85355e113827a9aab153c2884d53810632da688c3211a2135461ca8447096919862c086b88c9b19343304d4f99ea13026a6c0ef078a16cc33586d49a970b2c1744cff8ae20ec41f38cfe9a9311346984d478356061a6a2c67b081d350e1f383d49a83177435a4cff85ae33fa69fc0870155335618c8cd49a7b06cc27741c3841608340e1818a9a77021c0594d3989be32a628f8ca899ff10b467f861a998333042d945258a4a16ca69bc0ff1a6b17c42f14d3389d6169a698c5290b6d34be04380ac9a5b153c1ca844d063e14a41c0829306a602a40538cb69a570e5418f837c9a4f1b7469386da9a53087410d807c9a4f1a7433686a907aa136c692c3e30b4d348e1578d218a9a170a68fc3bd0cd61a4a68ec529089616da68cc1bb1a31346e1928449083d34662d98ce504f1345e06780b09a27197c33f4b5387da03bc0b68b529a23111c20f4cd58b5206ec66a4cbd833e32f2683c3ab04430c74207421f8442087c03e4cff877a199c33e4cf181ce040a661c467083d32fe0d884ea99530b5c2604c8b8a3a16ca59ec1b109dd)) (q (ReplayFast.packedGroup 6 0x8a412b816d1b9e1b0c32046878b5e06e428d8686937704d42d78573075626ea370cce90dc219142ee83b108be16f427c84169d6713846704ddd826a10cc6ee4d4f8d5a166c6a74e099dce1b626f8c1351d6d130e0b685210985206609a88188a83150423185bc937b15cc11489bc9b23329c09784b299cb01cc0388270994f12cc73884b48a7f12f46d6853e877b12ec16b83bc98db06dc10981d294a73c341198856949f15cc25d8f28949706ec04a821304ea178474749bb88623acc75c8df0905f06ec4c542339e0a0a241198f0d14960ad441788c304660a6425d886d0b5e26ec2c688ac9497172c11982af1191291609a88b69207240c4f549bd84ae363a4ddc1bb045215cc1d48ca693573a147048d38934711dc646498b84ea33942d94989897a29823f7c50708491b0e3128230846717441198289118d1ad603882228b4304ac0b044cd9b221b42119cf0d1e0a21b42d782330b4226f421886b5099916861198f0d1e0a172c4e3858d13760ea42c589c509c212f443685af0ae6270c2d086890d6e1a2c34c8dcb19c2268c4d5844b192d168611384cd8522255a119c8c304660eac43682290b5e15cc25d86b90c8219f41d58431026a1054280868e846721b411485cb0b5e15cc2cb898b07fe08cc5298a4f1e3e29142c584bb09ca1adc1f384e70d321b0c63684cd04821682119c98b10da08a42e585af1e0a08cc214844b05260a4477c858b1dfe292c4c48a5d01de12f43f74eff845216bc25d88ad1dfe1fba119c98b10da08a42e585af1e0a15cc1488f2714be292c4c4858b0752095c0778a5d046612f46af4f279e0a0a44149886d0ae616dc28384250266206c77f8df71081262e43682290b963c142b9858d14be14542728293052224bc793898a9e5334146e54f2781de273a792c4df0a42273a791c17b0c8218bc1254f2188621ad277ccef9125d3c7e1d583a914893c7636d85bc9e37009409b4f1381de1a247894d6f8da21b2c35c86791add3c6646385c511913c5e0bd853f0b3a092a78ac4431dc937c609a8df104f93c4e31182329a7315cc69c44fd8d72177427e84149e2304940b04eab8372146c7554f0d8b963c442c78f0c9e233c4446184e50a2a3c142b98f13044e03bc4e782930b1e24ba789c58f13153c461488f049e1f14541098d7919f333e40e84f0d9e0a0a244f649cf82da35e4348c6910469240e4818caf139d3c2e144886c9bef089c0dc816d04f637dc11a47ef8ae60ea41f386890fdd3c2613d8f07993a1a2a782c5d1118d3b6618e8ed88d6b0eac2b98227026a1ad420a850109fa329413d4ecd897a3b32781c45f11591ad6113857309ff1a0c2ee8ce904f613fc35a4e97837e086474b4e0d834e3832780c0cb015929460d38222899b13345284eff81de210277ec2d718413bee04f8e8b010a109277cca0f14be32bc4c54207814e081a77bc4611a0d3b9e2d7863f1dcd3bd6187840899af153466b4ee79dce1ada779c30d05bd347e2b982d71a3e372a1a9c32106a53bc625e853d063a1a1a777c3f5013d3b9611485791dc938e61818e389d573aac13d4eed826a1052775c5790b523ba61d48d649dcf13fc2b482749dcb0ea43604ee380f20e82749c42f1d253b860a38acc9caf0b5c72b4edf81de1e4276ec54f07013b6e1f183c099ab0c6434345458a46151466a4ed98a8a1a1a76bc17d0c1b18342f94ed580f60622757c3ab1d5d133629984e109993b4e67a8dca9da300bc01983c49d970c9423484229bb3376476543bd877a3b3e33586b484f304d4761864704f13b3629e86a29d9710b46c24ec98cf22f6a763c13304f535a61d48d689d8b140413d4dcb85ae372a761c13517b53b0600f80f29d7f153c1be4ebd80f201dc2784ebb96c6334c54c45f997b617e40ab4e779cee2f6a75cc6411d6f105427e86b89d6b04d44604ea38a963a8a759c5af0cfa1a0c35c8ce909fe09f25edc42d17b53ac61d584311d5f0c7420a4ea3863e3a8a756c023004e04da09fc027027d3aae2b48686989b0d7c62641d3812a149c0e94ea986320cea753c31d082d3a9646c83e711653a8e1ca83809d432d8c74fcbd5028e2b925edc3ab1bb92ba65ed8ae90286303274ecbdd1822050c5764ddd86361052260c42d09813416344868a99a7034c05044c18afa145427283ab05ae0c6c2608ddd0829198e74e8e9f029e34121c9c02319a5017e02f86630725341674f8149176933ae6758d05029e05445484e9f965a051459f4e9d98122d8c0a08bd49d372da45ee814715d906a60d48188991310c41f38c889d33035463d4d2f8412081c2a78d2e9d2f06141ab4e95888210c45064e8d8a6e3a32749c3ab08293a4601180ac9d1f146c0e94e8d897a0b8c26786b5049219bc1ec45038636140c3438ce90cfe15aa6a2cd450db13a2e040809e85030c941404e898652107a743c1b703a13a1626f853e9c17145426e8e0b1d0918c60bd86311d0b137429f4dcf844e373a261c57f0c86190467a86250986167411844cf897a133a0d2c11d03493a0e18782de800300fc000400d85ee003270dc19b1c35001602180048d8b0c6c3624e19821a38626dfc3171b7d39ee1148e7a9cdf04447374e4b8652392a706c0cd1c1935462348d509d030c3c2024e7f86de345a714c3151679385e0968e16823f047c7144dcb8a2a372a670c53d19c1) (q (ReplayFast.packedGroup 6 0x73c4fc8aa4814f37040208b9b09ae2ec401e8b0903ee156c5ce408b807a2c240208b9b1b8202bc0678bad011607f410180a70a220b3c1bc408b807a2c2405780cf175a01cc0208b9b1b82022c26c818c8117345401e8b09015e01cc03a8041173637040fd8183031232ec04580b29a2b00f458480af019e2eb40398041173637040b4818909b3135c1bcc1c1176102be01e8b0900822e6c6e084d9015e0de435f41c1838215745ce40af815e008c0108089011632ec76a82ea89b300f45848041173637040fe8e6903f602b20e0c03d161201045cd8dc1019a069c0fb82231eca38340e08041173600f458481f71b823d9426c8d1506d615645d64f6580822e6c01e8b0903ee069c06682231b8214b42ac8bad1ec70c1c7b0c36b074138360fb81fb1c1a136468a4f5f83d6085a6d5cdab01e50b9614780f8858b0b1417249cf8afe273a301c603042d0fc61e783f09ebb0a1c09d4f5b892623127acc12102c10f161d483c49eaf0c4c2034a5394a6227a7aacec1196d3d4e1488dfa9ea30d247394dc5803e37127a7c0450092083a7a6cf3d0f213d2e11c8dee99df15f46774f49889204ea783c9bd1e0e373a677c51d19dd3d1e0d581889a03084c4a64a6789ba299a118c2270afe06e40b681d11a0208c278cc313074928ee51d88c49e1f06dc7874c7f931e03bc5204a439486126424b8c7e948730b42498c28932326440778a42947f172c51f4e679cce3c647a2c5cf11893c662e68f189ccf399c2ea8a3a9ccf23142e98a689477294c51d4c8394a6231263ecb6d18d60ee463141838052060c1754b1f8a0a399a527ca530fa5133626685b28cbb320c58f835d18f9105e1928416875f152c18f8384875b0c24189837c86070abc2388d20833b111c1ca835082af03bc32e86d50bf6055c048809302aa1b4433386d319ea15e429182d719de293c6a683c7033a0c0c0b583ad075e046c00741e58432079279ac2d71e69359e16b8b6e81c7038c6b344378afa10dc1de4277844e09da50eca1d19953c4e2d683ab0b023c4a689c0ef16dd1b8618e8cfd1a260d9227dcce50585105e2a5838484fb117c1d886e1082e09f436c84fb0b793a9e1d88ea69aaf0c1c17646c19b9e324c2a046618756198227ac1351aad0cf62b385630ad21b0219bc33d09ea0cda7a1c6d31e8333d44de4f3f87ea02626f1c57b0a4a03bc3688625046d332e29e8cca94c702540b68ad48d4b160407782348cbb11142918d6a8bd714f417184bd0bd61a9434d865d1bc63382526cf3914c60f945264f3d807200dc11e460790d208cc42945e58466217a0b7c86b04662152004c199042e187c30385e5001205ba36bc4bb0dad0d3e2238321069e0d541ce8c7a869f0c84223834e9e770a1415a4f3987da294a36bc5210dad3cde14288749b3b0f946ce41cd8a02073279ac09515e53b660dd8ed89e6732442178cc09e630eac16b842d0789376616b8dd9149d331e2d58229194a331a797c4dd11a53cb62e988c48a8b11142a24f2b81b60e82677c43f148e33bc2d94f23805e00cc1e34eff90de08cc42c43a388be0e8c3534ee59066084c4104d3380f201dc69941cd839a0cea769c54b06f93a5e1be8e9586120bb2719c3151c651b162198527012a1b1272ac43519f9387e11285810d6d372e26d8a469b0b076c0b24d79824a03c26b8c09f01423a2c6698d9b003e01c407a86629adf2b0c0a98b409ac3291c16b8dd895bf137c0bd8ade9aab07146aa4cfd876211741104cfb88663612654c2ab1d2d293e2be8d70948f15f465449bd8a4235e24ddc57b1ca924d60188e1e8d9f0c6c6ed468f80e613c214ac5211af205b467d42338ba208cc36782950d1e24d4235858b1a46222446788d5135620ca49ac2950d1e13f4119468f84663cac2e582290b5e1a3c67e86cf148d1a3e14a84490d9e172c6f081330526291c49a868f0372208a49ac5cb0c86190467a8625137a372c77f488584523c8c33d44fd889216dc2358507083d0a562e88885075213f414a858d1155221644285af0452293c27e88b8910b13f4367887e89fb08a42b98d61052a1b3c44486cf0ae60eac218822913760a6c14c858b026a16bc79084fd0b86114c6b9867d1aca221227ec54d052224d214ac5cb11820a542b9822909fa35861d585af14b704d47618d611ced13f61d586cf0ae6172c11485af122a06e474a813509f90a5636785cb039635bc5068a5b052a26f43138ed314a935be2e585af051e0a4c79089909a9f10fc7724cfd91a222d41d48a4e948f172c44544f38ae612ec1de82d70a3e353a274c3ab085e35bc2d984f309ea1ae433e84e88d9f1b3c119c5d504651b3e2e88d491e5a1b3c7978cfd075234445234cfd9a923cb43678cfd08d622fa67ec5731a923cb42c58d2319f93cbe6ef88be8d9f15cc11485af075604d421889bb0536162c41988d51a46359422986ce9e5b3524795c5cb11b93ca614d8ee489fb1a3c32084fd0c8933f611485af19f934462358d109e4f10c452d4eb980f23ae278fc169031d3c3622a81351ae53bfe148898c9df30eac1d48a488bc317840ea4eb980e20e8275bc64104f535de27088d499fb235441984e10a7d19ee1148cfc852b24b414a8986882f18fc33d841692271464489438f871e0d8a13bc13504ed105e6bb841699ab148c66a46c3864a11a421345718ae2) (ReplayFast.packedGroup 6 0xd401d8d49033a06fc0b6877d014e1dea0dfc037006a1e1c3eb87c101de0254546419d806e00d401c8ad3169e025400bc0170f7106161098736810f0a3c142873c80a308940c2401781de1dea004c0090b8e0142004c72b05121c1c02885ab00121ec43da84bb0afa0a4c148873d0eee05b40ce8793044a03bc65782350f4a188c02a868907561eaa004c707001200dc01a8039007601b4037808704f21e7c679878d01de072c3ad81bf195207943fc84eb0a5a005c3e282d716e1072e0e5829684f3021c1498279033a1ce213cc08705221c1c0ce87990ee615f40778caf01921e5402a8796833b16240044087810e0a44395408780a20a74043819d0ea606e42e782970e0e01ac034806d00de1e1c3f68d490f8209e422087e70892080a0cec051033a0b3c183875b1a92173c3a743078e0e15f425d8051053a06e473d8cc70c860eac30a83070f1a01543c0430783723c1c2ad81d0859f0a743bd8741037239ec783855b0c8618540e8419d8e0e0b3c3458611148e067439b81b9060b156c0e942cf8e0e15f425d822900a200242d58c9d0d1239ec1d485870e910676004870705ae323c52384dd0b0a1d5a043c2930e55005e26e85931005002602880090b8a1c92004c009002e0c1c1498758802f005c028400980a2002400b40558a5200d401d80868013002402885ab006a00ec02a87d70fee1f0429482910f0e0a243d88f210fca021e190844b06a901561838037006a00e43ed87c30afa0a443c5816d05121ecc07780c91bee2a243f4814b08962d52004c72b00aa002414983070eb20a44657878a80131cac02a800900d601b43fb8799010e0a1414682710f0e1d4c12b8037006a02540778a8e8013002402ac3070fb50026036806b00d201bc00482cf05220c1401b803b00aa1e043f280ef05ae06742788b7080ab01442d5801300220d143c38f2100aa1ec21a2c06d00d601a403780090c3619f4333867f19ea15cc69c8f3101de164c3c443058fee1e2c3f4857d05ae0eac30d842d0cfa199c6c142cf860a110416743078b960142182c0510892173c64142cf85220a4c01a803b04061cdc79a8786840700dc01d820305170b5c6894203806e00d43a9809501de2a620fdc4e50f0d070601f8d36833b13943f2407f80fe0d520c2c4bb0ffd060e5a38acb028e2ef2028c0510b0602ba0abcb491dc22efa082c7dd1dbe1ff43c88581006e00e40b68caf0f8e35243f9843916aa112c3f580c905121eda064c1351bed02be037806d00d601a439840a785ae025457040979a0630d203fc31f0749014603f809700a2029c11582611e99029e03f80970f6e1e44113805110161f7405385d11019029e3c8857305261ff476f875d1e4a164c402409d82322d9a04bc07f0e0e1c9437b858f04661bca043c79904661ec203fc72f1b161cbc2c782b3038a1534035806900da01bc2c585c31966083c03480130022021c23b80ac80a31e843ee880b04661eda015ccf91379005e2e588088013002403e858f1c46389403f8731014e1c1c01581050e1a116c38a80970dfa1c6c16b85930e361c3400b803b05da1c7c275809c80571c1c02886e5005632542c98c9902661c7c21480af0e56172404b86fd0a4616cc3698cf501921bbc0ab871a819333cc3928d390e3502be64c8c9508960a4c37e871b0dce04dc657828b0ddd029e38084630b2a1c3204ec4dd18de0f4c5d34097806a00ec0ce407f80fe163c004807d0e62022e2e3872a80ff163c004807d0e221cc422b84610e2a1c04004807d1c4a388c02a871108a6164c2d687070e3e1bdc38d83ab00a212f402986ef044e1a243458d2d0b121bf469c872480ab04e46d0405384c23cf2028c5730b021c9467986ee8013163c0048730809f0124022850f0a16083a004c0090b2a1c3c23187028013012c022804708a6327c19280090e26115c38b8e65009b172c39340098e1e117c3894007808200f46e08b9b1612022c003804f154a01440268cb900122e5c5d88053173a073c3aa81c1097e2eb41a28ba480a70334528404d807a2c246e0804d175a033c7b1405180822e6c6e080091762014418381c117590146045852d007a2c246e0804d175a033c7b0404d9b8201040268b9a809f001c01e8b0900822e6c6e08dfd06d62eb4026c379001306ac18584d709d5001e01e8b09000e01545524007800e072c01e8b0900822e6c0fb8b9d039e0132003c08b007a2c240038aa5019201fc0f180510139001e01e8b0900822e6c0fb8b9d03ce001c0278053042e18742f680971b82029c0208b9b0012061401e8b09015e2eb41b5859505dd02be053832b065e2d445d240a7860e0c145d6832f17490156715805180822e6c01e8b0903ee2e7404585090a0a36c42af8bac809b32e45cb400983f602bc0e580411736029c65a8b97007a2c240fb8b9d03ce0134027805100aa00240c18b948013120c057808b03c62a9429681cb00822e6c0538cb5172e00f458481f7173a079c026804f00a20154004822b028605345c68b2701e2039403c8071175e0e9c24a8bac83f702bc0e5803d161201045cd81f7173a079c027805100a607ec5ca860302b507ee05781cb00822e6c0538cb5172e00f458481f7173a079c026804f00a201540c1c28f057e00245d0822f1bf62c9a057c0411736029c65a8b97007a2c240fb8b9d0dd2)))) (q (q (ReplayFast.packedGroup 6 0x159628f8dd88a2b0a6c44244d98b021362193c0cf1c850b1617982c480a70c9c02941918322392220bc477082d001e01f8006877b15f41de450f8b5e3aaa285c5a91375140e0cc893489e710cc2fc438f8a6e0e3a276c4311e19137e2d48cd4852b15fc14a44d9844e363a261c5811b1d0fb62bf8df6878f16b479043bf8aea374a006c11100190ede2218d4c876b08ec6c24379833e18021aeca5311890d162c08d9e860f173c38b42cf959a30a413cc32f184108d62948da4845b0f3c58e420397560d745d641fb872a34ac1bf8e6d1b6d07861ee81228397072c79c88c507ca22c20e5c89f11360fac45241c794360dec72c41bf801232b20c4c0091c6504fe2018406820b04541178258815f06640f48e48815300b406085e8814f39cc04d81e107e9023603a807309dd022e2b7857b0d99021e23188aa80df0464245815a80db0c6429b836280d7008c09f40699192215c14e886c80a7071c054808c8073137401ac58510e1005e1e38565077d00566338af1065e318a008c579085e33047494009811600440538053002e00243db82290f41002600880171e7a0af40368009002a014c0c3806b00d2029c01a803900de162c27680af04521d843d9808710e2137c0bd8adf1872073c62240af80d60044029879d0ba2041200bc01100a601ac08280690aee1474053808b0012005c3db87610f261ecc05785b30da61a7474281858b1621c2057c0a7020a110c3d4401780220a3c035810500d215dc28e81bf002e262c05785d10fb502be2218104802f00240358105002e0044029806b020a0a6c2e8879c80d733dc0084069814e1ec40578011011601ac034806d00de1a0402987990cf608a414d86430c821a7431781850b061fda0c2c01100a61e64045806d00d601a403786811e2e162c3fa40af80121daa053c285002100ee58981eb1809004608285d100221c9201bc57b105d00462c18010802f17443b640118022022c40680370116004440687dd002e10fc01d87c6802f022c00b87cb014e1b4c3ee86590022203428b803b0f8e0e2472b87fc8077022c05386d30c2a005c3e580090ee21bbc0358069006a00ec036806f0d0202bc3f58321088e0d54296875d04263a1a057c4bb0116004440685170b5200243b8831d1db21b5c05787b6814f022c37780a70fb902be143875c814f022c008880d0a2e15ec05785b2802f005c05340378ba61fca00bc583002e0a6437781050af6002401b801500da01bc2c5858f031213bc2e8876d0f3a20043fb822502f618c470584dd16b9005e2a5801708e2170a00bc583020a174c00b410580221caa057c0110116110c40640a7811602ba02ac0550926125c5a2405596ea12645a34017949e1fc2008c2910021004e0a68141155900460828583014e01ac037829308120a2401b803900221ec43d687a90f661ddc5a9873c8023061400887870f161df43c0823300aa1dcc3bd8595059d00460c280a700d601bc1498017085210241448013002207ec10181370395080e0538a4f0e0e03bc053806b00d200dc01a83ed152e050c0b08b4683f71fdc3ed87590fd232bc02a87c28397089c14981bf014e01ac0378409006e09ec32285fb039603bc0aa8b351e72125c46241cb8fae1f6c2618744830b0a4c05381850396175452741cb8fee1f6c3ac898101de03220dfc009037606e439940178526005a0c2c0a70f1617543c14017801201a4036806f0b6e14a42788223002e1d7c3c5818503f606fa00bc06900de029c1d3806d09e2029c035806f0812080c00b84e50fb61f0c6578758802f00dc01a80390076072c61f8b5715ae310419780168407029c035806900da01bc3fb85d50dbd072e0b687590e8a08b43a041058522022c08282930eb9029e0e5808b014e160c3ee40a78e363524045800900d201b410187710f8e0a4c3ae82230426029a101c5830397072c045806d00d601a403786811a921f0427887f700121dac01a829304461d4c2c58213012a1fd42708ae683970024036806f03961db427882031a921d8a101c00901161dc427e87670eca139428a8037007613046b082d7028e2dc20e5c2930396022c40584fd0fd21f6c218806d00de13c40048069007200ec11187590426029c3e1844d037e315425f8c3a814f00d401d80a68397352414981cb0f72072c3a2851f0512072c25d81b704061ea429c81e4839708d40458037007601b403784f109ca09e40e58b7105223b7a13cc08b006e0a4402a844d1dbe09e43f54235852208d42c682cf80da01bc27882d700d6101416784e5045b0b5c01b8039007631c45b88c3f14f20ed41db822d09e50b3e01d81fb0efe0f9c638423589fa01ac036806f09e21634202823503f61dec3c0877f089a322211ac06d00de13c427e8037046a1eec3f084e501de113413cc431170508d6037806b080a01b427883e71a9200dc00b84e516fd080e04587dd09fa1f420f2c5ad0a05072e04587c705ae1f720dfc037006a2b9c5b2815318b506760b685e11b9d022e2e380090b9e022c3b7876905260a446a4876b0e661d7c3b28caf0ec5022e04581bf052206720dfc00900d201b41498222833b173c0ce82930b9e00dc01d87530e6e1d3c6a485150afe1d143a080ef08820b5c1018b5f0892156c2af86cf0e99067601b8039042606743f6878302da2d3c07787d2833b) (ReplayFast.packedGroup 6 0x33ac6ca8e73041612e439189da8d47110463e42df8b6e14a47a582bf056e0a4c16f84b91ce633aa16fc2910de625c210dc2bf056e086c16f84391832125c635445585221bcc4b5421b8b061cd421c826704da16142db8505057a0adc10d81c30906160c2948507057e290c1cf836f083e1c1a16fc5830e69086e241858304ce095414882890526086c351406b8b6e14a414482dd1c960a242db852905ba01ac15f82df061a12e414980750142160c7a5858708aa11f439c4333983a0ccc564474d826a2152383c58708aa11f4144813b0e0e1d2c5fd855b17ad1d2e75a88768e9305140a08b808e8b24fc48a89751e1e284a3a1c2270452256a348c2270d211d064a7822912b91cfe0a3814316851c46522886c88ab115438888c88e7b1cf4607849318191cf624c849718bd1cee39d8a95018a2a1a39dc0c1017a2d1239cc73915fe2a6c0a48aba8e731ce45fb815316711ce60a3814b17011cde2e7891d12fa26cc51c819d853a0672391c91d12fa1c8c4a247358b9e22a2399c5831151196e4f78caf13a506ae0d589850aab025428d81b906363b0c09a850f8cfe1a0c32c861519d20ce40e985550a1d06ae16b8a470d261a5432d8619037202540e9855f066d012602481ab00f90ece1d986888e5f357c352453f844a14fa395c5cf12c91c962e7884086f304641bc4723844e292a38fc3a91d9e0f1238ec5cf11d91c6e6f780f90b0a34ca29cc5cf123914ce29c85370a66250238cc399072e01f21c2c5070a0a011402583848e2b15f42c0898c8e233c0c45b470d810e2242385c90313b51c1e2e780688e0323d414e88fc8dd31ba4479423184e622a414e82308dfb01d403d82228d471bf44b489ef120a1a8c01c82948dfb173c380445788ae157c2ad8bf088af2f4c2ac8bd88437086c37d86fc846326544da88f50462254222ac4571182115445a445788b6115c45547058a1214147a747018e0227b44e3829b12951c06380893d05422662380c29f053a24e237ec5cf12751bee14e883484370a7c14d886082cb05940bb821b04111ba614e86e88de7161437986fb0512160c4e946fb8de61bec2c18a148df71b9c379858314261bde26e8f068de7173c44046ef8b0a2852374c58312291b9e149881484ef12ec2d788e512122434113857f0756329413b46e5920e243c670890a84eb0a4c40b40ed8afe089c28f8a4705ae1a2c6ed8c9d0a0209d2007c0ed001d1b8604a88e68a4f149c24b849918c9149e60b8493182907960dc852703c91b7e78989008daf264c112895c8d9f258c1128996881f103c18d88628d83257c11289948d47267411289688d23089447841ff83fe342c28840c981de0322339c289109519a614488668c0704d43018eb6816702cc058802100e6061a328c4dd1379172627289bc8a5714ac2e788c28a5714ac40e81b90a52220c29a85130b9222e4450813503ca15a473b45c98a0e112466188af0522210c334852b103a06e429485ab0a2619442e488930d8217ac14e88cb0b262162328c52b0892141c66188af0a52118c32846698a5614a444183190ca3224c2e4c883103a173c46184491d960a444508df91d16210c2bbc09501de110454c456580f2356a0d9c1af036608f227cc02d017e336a26ac03f1cde0bdc69a44c7825238da262c29f1b2510fe18d8433081d0f0e29d85bc8677084c015415589aa32d2036c3c11ae612240aa405d813e028400f8d7c80b73ae425840598cbe01b202bcd25078500c638c871d0062131428f8059100e15dc36786930cd6015c2b287d880af147c01888070d9e1a4c335865b0d1619442bb8483005a00cc3ec843f06761b5c27c805680b3131438e84c70b92147c36786930cb619ac34586510aee120c01680330d220cec36b84f90cd2015e02b805900ba016c79183f30ce6001426e84ca8d2310fc334c5870f9917262bb851f0d9e1a4c33587050acb00cc017843f0789131638e80310e46131439444c780621ca2262c6fb0e0a14742bb86cf0d2619ac019802f098a377c3858443078913162628033005e110c1e285870fbd131621786de8063131c01887e300621314149856505221e122b2c7d5063600b4019842d0b021b7c33486650cb219e419d852705123b0c39d44c59a921efa018c2931a9200c428f85210e7d00c62638293005a00c42e484c50e9615943a144c58b92131c01884c50bb61f3a262c02d006633ec32b86850989172626382931a921ef439f802f05220a243bc80c90f45131e1498d49005e112427e82910b6e144c14484c70d461e8c3bc85c90f7d131e018802f0e6a1d4439d857f044e1a4426346a3805e1a8c370878f0ff6172626e82270b911a8e29d85ab097a00c437081b903aa184c3088685193a1a8c18c84c50f0a1f241138ec71d951316018803309ba1312370c7750f5e32bc3d344c7806200cc2bf84c68dbf0eac76846d7805a00cc75446cf806200cc2bb84c68d9b334419d4009801232aa340c0091a51087e004821e8cc30024505407d801201f21f8c11107e118762bb8c8a8c37043c07d44e98b5213a2301c5ad0cc104fe096813e817302e47af40c98afe03220cec1b9033900de11380368bf3171c51f44f788ba1b820e6c4f7039917b62d68ed88bd315e479945e188863c9a2e4c521139d0d1621c834480db0e24036402b837200aa2bac5731ad1)) (q (ReplayFast.packedGroup 6 0x3c2a0e6c2890072161c43440398b0e04f40d581d51a92085401c82370372160413a83a90b12161416f827d04ee12ec0e68cc7134d09f64d0827d14110b7e09e81ab042a00e413a85850b120ea42c381d51a9208dc0dc8581195e09dc42a88bb04fb12f466342758b0e04f40d581d51a92085401c823704ea32bc4558277889214ac2db42758b0e04f40d581d51a92085401c823701de280422485b70a0e280c1f68133084908de0dc82270862155419b8585140a12f4301403983aa35240d582270b5e04f407785810b0e0a4414482930072242c220805712460eac52d40579a92112472582dd103a06746b340398526207409e83a903aa35240d582270b5e03bc2c08039052612ec34486b70c46199434c86a5046e09d4218890d04ee136c25f805684ef0a4c6a485870b0a346c3724275827a06ac2c080ef0b5e089c11b83a909761a2431186a50d6e1a640ea8d490b0e0a44149871f097e16242c286e50dd2346c13b42378976110411b421583aa35240d582270b5e04f407785810b0e0a4c10a8929122a110440e84bb046f0b5c38f421583aa35240d5813d05220a4c10a82371a9203bc0ce8a130882155404a8a55089215dc75d8e730abe2dda11bc3a90b0232bc0e686ee842b161c45a41d58b0e075445a81d5035604f410a82370b0a29841d48581039a297a11bc13d075207540d582270b5e03bc2c084391b3a199434484bd0b0a235a10ac13d075207540d582270b5e03bc2c08293125e10e41f28d9d0cca19e4276892d1a3a1b9c21b881c83ab0a4c2e7881b0b12161409e81ab03aa08540dc83a90b02271466384bb14b908560dc83a90b0212f40e68cc7138507562c385cf1159073625d82270b5e341432841ab846e3524241829305120a442c3813d0b1221242d581ab042a253c4ae88e50e820ea473d86411b0e25ca0d5c29305120a442c38589039a254c47481ab12c10736148828910720a4c1488039027a162442483a9088216ac0e688e10452207425d857d077a1ab41f18cf51b96169a0e6c2910b1220dc0d5c095037204f422082370522161c4248e7b053a190c64e8615035607542db81cd0a5508de1488725109108564c18d4912d904f6148883f027a09d20cecda30e3504f609e8668806b194401a413d914222a42bf84bb0b0e06e42c4813d1a9234742e789b3145e39e4663413d914222a42c28589037205b409e86510dee1a5416f861903a904f64db819d13f501ae09a827c807300e403582550b0e0a4c11b8215027a160c1a283ab044e16041824345868a24a449184490b9e24921a2c2270b020ea4182c3050c461362182c5af0d1212ec40e413d842a00e4035842904ce161c148829311c223a42c188ef053a04f447584490e3908562c18039046e01ac2148f4b057e0af413382550b0e0a4418283b309b218a4315866b044e16bc42980ef0b020ea41a283c51da215b41e084bb14da29ac17e83e9042a1e6c30043b38852256c21f83b312a910fe2aa894f0b9e35244ab43b38892173c4ab43058b0a0c1401c8229037208dc2d7806b04aa161c14888490b02136431186290c563274335827b026a0ecc22488b50b020ea41a289890ad90ece52b8ef9097a15b2182c039046e01ac12a858705220a742e78e7b0c86190430a862509b221040d5c4291a9211240d5896d027a25ba0d5c1b9060a06aa11bc733007201ac21482670b0e0a441448293046e0a7438089af12a206e41138337136211242e789b2866f04d413d86470d4d08de2c28535007201ac2c38291066e08dc4bc8a2b1b9e173c25e864314521a1c6a4844913ee0c6c513423780720cdc2c2806b08520a4409e8237146625ec37b8a30866f161c01c806b08520a4c48c813d1236112429c429596622ee40a68ab0846f0a44149826700d600e42248d1d0e6e115201cc26705220a24149803911fa16144af82550d45086e72d85ea8073160c14882890072259c10d8039051227ba10dc0390b0e0a244f1803900d63d2c15e82b704ce0954144821b04630894339421b875216ac07785810986188c34485cf14de29b42dd855f14ea29c424e89ea807301ac133858705220a241498039043625a44ae8d490e55086e14982890522161c12a826700d600e413681771e960af42be84bb01de086c0b68b4f046e156c7a08626843723ec3488d1d0dbd00e610d890511fe23c447185ab0752089401c421b8852025465785db12d225842d583a90072073433c85cf12ca1124367845f087d073616b868b0c2219545238337039a157474740398afa12ec344868b0072291a035c5a500d5082e25d88ca80d7168c2db85830a52099c12a829105120a4c2c2806b0436082c11886c10dd20a543a18975142a0ecc50946c192ba21c436b89d1076623ea14ac26704aa0a7437489a7129e269426e822705290b7e14488a9139a0a744cf4231841616142c18f4b057e0af4133825505220a2414982df115208c44af829d12a108c638082310d4721c436089dd0767137414a423184620a7411389b50ab60a5216fc44105be16bc351858101de089c26c8b6f16f629cc1d986228d471a8c16b898d053a2562351cc550ab631ca16fc4410b6e14a416f896511c6259c25c8095007239cc58042df88821c2c07784b916de39cc16b85771039082e15b85b70a523d2c15f82bd05220a2414982df0d46) (q (ReplayFast.packedGroup 6 0x1bcc55d8ab314f60d8441e44e18cc6156c27046c1894e0e7a353c445088621ea344c3611635180e2ac86028c3318640a18141151d195615c84ed86620e4e2af801286630cc4599865517750cc6198865502862a52198c4ed1689020e1c980e501050cb6198832d158d0e4e1c9858301061a2431a8c7a8d131a9c2358f5d0105101e31a8da687271a9c041846b07261284203849b0d1119a633483b2880f101c0418b850d4d19a605d814d0345101e2c186a7094611c4144849b08d6101c37386cf06e60e2433446899c0a0d4232dc55f0985194e38b83c58ba61cb213ac65b1829020e35380830936128425183c50b0609d231bce8106a109d613a8129080a03cc187801f01320d4213ac58b0c5609d2041c6a70936128425186890105062e42285d1108d020e2c186a708e2128c250849b0c6e18d431486530dd2162c04c81dd0042020c2c782230316153410741c38b16163c0e146378d4e126c25084a30b0618dc2c5862a8d131b0415c86888d0b1a141fa8cb68def077411146858a5a0764288401380262eca313c3b308ae1a140a0862689d315e427446f3829a08bc55446b38d66055c0a2815115091bbe5bb855f16c507e60fc8a1a8dd3198c36fc55f0d811a1e0118e94878b160c203868702521b7c1ff84050946126c2c583170dae0f12373c8970dcb174444a43c587020f14207c6e5157a05445fc43c5881e0f140a58c348dcb050c0a28b008dbf1a1c0948583080e1a9c251849b1c7a09d2367c6cf110d09d61d98457028a1a4205dc0bb0ab609d2353c58307fd1a1e2c1868709360ffa1e0c40f078a051c1e046878b06101c35383ff08d611c425186d70d0d1b3e2e888888c6f055c31b855909c11a9e2c18629080e35ec34884070c5235ec22b83ff094605141d94407862612841a2c565080d068e1a2855b03451a8e04d81e307e91a4635386a28d0f1a1c36b86cf02ad18de34886368d9f1b3c220843110fd087e10f82968daf077466946cf911a0e2443d46a78abe1a9a34ac313074d1a1e34386948d831b04348c6910d291b0661486378c6e2d1235acc29168a054c56446a78ab2316a351cc570ab63212343c6910d0e2d12313c3450aba068a0abc62702ad1a565f78b77028230a2348c14f028a2cca344c55f0cc51a1622b83b30d0a05042ad8b788d0f1acc31b468597a62d840a08c068bd72ddc57c814717dd0ece61583b2875b152c19186bf0156141c01183ad1d2a17aa339c6bf0156141c0118e968cd330a45bb814d15f1196e577814d16d5190e0e78bfc89b313645c1814d1601130e261864302a2053c54646238c06196c59d40138c46004c0a18a8c8cb7053455e46558282053455a464395ca05345b1463782922eea16fc03f05bd18a603d86288c6b01d403884048c570c5c277862980ee10120ebc1df03ad189e3598b3702862a62097c12f04e1188e0098b2c8c332abc0a68b2e8c0b01ec6de46038282050c54e45eb8a96372476945db952a05445bb44c39812130c59f45a590b6137442c456d8a5614e65fc8141170514ae0a781451675138627084f3969a2b440a38bc285df0c2417744ed828e2b22270c6b3170613660a781511539130e0a98ac0897f054c568416782ce05d20e1c54d038508c611888c4818f3184620822f16f1010e28b851b122500f60218041007a2c52017c02f006600b454940b7816e031a16fc04305bd11561768ed2816f030c05b40c7816e031c05f8ac886470dfc184832287030e0446684e1119500ae41b885b1096204442c84dd005510fe21b8c5d174609146254437886e2e7c1208b98886f090c1248c468703139479743238a960e041bf832305d9027608b809c87e30c141f8440f9592156456843f39666156459d43f191b2175446340bb95ce156457140b7816e02f40628ae2816f2b040608c06816b02dc05d80b487d30e441c688788177030405d8a7c816b2b2405a8b10816f02f406280b715050f165e1855917750f065a2855916990ece603855918150d165b2855916c10cde18b8406860b1744796407f80fe0e9a10bc637042d0b7e01e8b0684fb00fc1f8427783d207b458142758abe2bea0d1c55f16f1065e0d181970342064c62441978346310c0cb8c4e834706540d1819f1889061e6018195182103ee0fb81a7030d002e0cd82431c3218cc31a85f10c0a002c07d42599c62096211bc095103d08c61c8838d13e508563a6884a83ab11c471341cd8b02360a0c4c12b01b206220d5c111079e0fca08bc117023604745a0417382e6374209ec0cb1c2a0ddc74840db81b60c541d0405785ae207201cc0770d6900d62c18289052604f40d58039042a00d432d8904806b085409e81cd075200e40d5858105220a2414985ab00ae11044e88035097609d202bc29305120a4409e81ab007207341d482150462075411b8657089206742d580ef0b0229cc02b803504eb1a2c2c486d70d11015e07784491c960b740ce8b6f00ae333c16b857713aa3a2c76542378892067407785810d0a199c01a844100ae0f042bb83e31b3639cc25c403591f600d44e8423180720a2443581cd046e085409e83a900720a24218845f081e19f42d5813d039a0ea401c81ab0b020a242c4858510e208c46b24237842a04f401c81ab01de0a24149890513a627a404a874b09e5085601c828910ee35240eac0390b9e) (ReplayFast.packedGroup 6 0x19ce1d88ddc8c3305e46654545875236b21d9c61907650cf619e85448cd308a435c44bf98522fbc0a18af8853f0a7c25f86ae8cb704a47604217833e085a325c5170af216ca14ac2950e7e2b140a08a9087672d045618147176d02ee22b83b3028602ea0adccd902b5190e634855f18a50c261848400869b0d3435180a0869b0d34342437383460dcc05d4637879a0f2c5c7463580f2398a315c53910610dee1be8e6b06fd07c6188804882d305a40f881c883eb0dec0fa4327864e008c174461b8486186a314c49917d9181e6ea85a68c0303541a5ce73069632da1a9c52906a50c861908325073d176e06a8da68b8701d434745a58a520b6c1aa457b95d62a841228ada8adb226c30388b08923099c2d3448f8dfa36ea246c26504c601f21f5c5cb11b10f965268a2d07d60f94520448b87520ef2243c48d14851216242857b090e122c616448d891e12442468c26890b12142b6457b990e125c619456d891a1244617455d91b621dc4308233115114e641688250466209a156cb6d17ca051c57842778a722d2c5678147178107b613b82ad03d207b453f42ad855a2a0213bc277028e15740f481ed1615157658681eb179509de13b8b5903d62c1229cc5391672050c54d4539829a050455d4515819e0e92061c0c3181202fc56640c3818602f457244e182523bd226cc2570a291336022804b06fd131622185250c3a207225fcc93098910e60108f1a872308c42e5832387220c8c1c689f48857304c602824118350cfe19f82a1104d0e461c883228847161c2c6835d083f17542e788da880f0a4c1f843af8baa173c63f43ad9aee23621b9c14708ad0da60708df286c33c14462407f85b601fa1a3cac90c86301a089c65b01610276089809c868b16b477841ab85ee06aa19fc29b0df5021e2308086820b066c08240b9832602e20b9c1af02e50cce6a483a0865b15ec266432394420e24507427f84fe0b0a179c5290a210bbe5b98beb028e2bd2172c0d907490b3618782cc85bf23142e58a3a859f0b3c215843912850b3e4a4843112890ab60f58ad884f33b2c6878422842b1bbc2f5855f1d3d083635388890882229a0f9c5d30b9e23720edc1db059d04fe09f8bee83b70cb4199415782ae076c0a281511575076e5e0814b159d065e0cb81db178205245a541db8e92053c59c419797ee2e040a08c3282af2bfc5fb8143186504fe5ea855d17f1048e13c8acc81a7055c35980d3154e054c59440d38296052454340b18d6a176c0a6814f15f1026e0678d3e8107020c04d81290b0602c431486351a460b9411140b18b06026c0948635016203e41478f54816302c42c1809b0252101418783ff1ce2162c31580bb06a20394254845702860eca058c5830c6a026c0948df50b06026c0948e710b1618ac05d80b1076603940a184568163160c04d81290106162c3158e7107fe12a43488e7d025203e4210829106e5029e3448c768137048c09f80a70b06020c058809b069a0d040f980d30c521bda09fc0b10dae026a053c583027e020c0ed81970162026c069808303b6152c09f8583041a029c25a420d8b160d1469183ac83e734840f98db883b702c409f85830106026c0ed83130bce348c0ee8039194d065e33a819683b7020c0cbc4b507fd026e2c180b10106162c04d81971b8e0c8c1a485c2832f026c2c1813f0162162c17981970c560ffc22386350c4e3d7463d41978b0602c420380b1027e160c04d82f30b1618ac313409b8b0604fc05880830b16076c20f8313032e0bbc1b4836b0d7a026c75183fe832f107c18980830162160c09f81db0b16348c70381970a960eba0cbc41f0626020c0588583027e076c1d0833f032e08341438c7a832f107c04180b10b0604fc0ed8f1909060c4c1d083470b1618ac6918e0705be37941b0828905220a4c3148ca71b221bcc0bb838102160ab43258663031a065c10a8c35178605245a642158a5608521b0c6e70cc6156c2b68360883f160c09f80830b1612d46df83b30346053c34843af875e1af404d42f386921b0210ac601042a2f9c1798bea842b050410a8b5b16d2091459243c18a7230d2106c41f027504fe16083c10b0602c4041813f09520834640828702760c8420f420d8b06162c315820c8783162c2c184e7016203446d38583041b04fc2548e17018d076e10680d50969031e0d186910292115a058c0c70b06020c2c58d2307fe18d40ed80b10156152c3438d2a83b712fc063858307fe111c25384a90c6a18a4041858b0c563a8c1778d230cd2088c143813b057a0a3c0ed83c0897f160c2c580c70c5612fc2c58436897f04b470b8636886f0e0413ac4d9186a12fc5a640c7818e048e2c78122818f020c0638e270572160c21b8083018e170c64b858b1a4609d471382a90c5604ec27044378106162c2c18d23018e152c19186350ce50eb610683ac84eb152c70b8323019619ca063c5830e0e1c2c30180831a46162c31486350c56088c1498d230b161b9c367838905720af414781db0b1e09d40c58cb1086e1694063470b85821c1e041858b0b060ffc31a862b0e0e1c2c2e186688e17329c77184b48e0f160c1ff858b0c56385c25487018176068c0a9869086c330dc589836118491bce2c7812f0585180e1898f2a868b0c4c1a245c38626129c1a243f39b02170a1e0c3310782180c30c83f3029a))))) (q (q (q (ReplayFast.packedGroup 6 0xec0a5840302d313c40d1414b8056106c20e8ead0176100c72e85a51ccd03562cf8f5a817700ec015814b08e602ec20d80d5098605a42ad82751d7a0cdc1c74169805602ec20d803b01aa399c2618ead00ff156c13a83150b860e0c294807e81ab00ac05d841b1d5a052c2f78c7b1d323a2c03a82970a520b6c66e40bb807602ec015814b08e60ffc13140bb829602ec1b680d50bde0d2a0a5c03b0056052c20d81690986156c13a85c31b9a06362af80b082d3052c0b485ef1d3105a6015814b0836107475685ef18f60a5c74580750469052e01d802b0296034c733844b05be0e7c19883230b9a08c20a5c02b01760c841cf8349084902ee015803b1cce0a4c05d844b0c2e028205dcc9b1df50266412884b106e0a7c430403b9bf237ec04c803b01f2159475e80ba81a3303c60b861b17210266015850f0896399a01dce670526078a015c03b057a00ec160802a810b0d34439402b81a200ec09d802b076617fc0428099029a0f7471781e08133162c09d859f118a124c1988e29070213ca042c1ed0bfe034409d802b052a0ecc2c78085029a108c04140858276167c4628497153e090c42e402b8076026436b81dd0046021414b8529031a00ac79f854d0a961bf42f38da4805700ec0f680d1031a04ec0a5858f00560d720a5c58d07fd00ae2c581dd052e026401086d70a52139c7a882111e7e15340c78055070200ac2b4842a81a300ec06880d71e21034601d82cf031a162c068813b029503460c6858f03da162c203829700760b3c09d8da30b6a03442c6854d08f6014c2278ca304220c7c07c81cb0a2201e40b48b3d0702158c01542cf83ba078a0f6c2b90075034601c80f8811b124c2cf81c3159100ee0f6803b0b1a38ba01dc1ed0076034409d808d057e004c2af8331046e11e409782638396053211bcdb30c6a09c2097c605025d07b601d80d10276023415f82b7052a01a4131801309da339c2ad84f28353157c1984069883e01a2068cdef011b00ec09d81a901a217fc0f680d90b16023421f41ed8026156c2e184f281a303440d441c3846e221a0d4c03b03520b3c6ae840303860e9c1fa41c3859e397c2018d5d0bfe06a4203803b02760a5c15d85290b16163c277843f05ca0db41b78479063e070c2888f1f039618ac1c081ed18b1115e2ea835c887f04ec1b943f582760f062788372859f06a409d803b0bfe0b3c009434188460ffa167c55b0c4213ca0d4cf11058616fc0c6c47d0b2a0b7c2e7855c81a301c407c403b8bfe182c068803b0276035415f858b011a189a01dc0d1056e101c30585ff196e354c0108de90b1600840d482bf13f204ec0c6866309ce156c1e0852b00760b3a0c6c13b1ea21262068c407052e27e42ff813b0682357420180d105763d646cd8e3b0386162c294858f031a13bc1fa854b05ca115c38885d5087e0d3609a88bc8683101c14b860b0bfe04ec16185c10682027c73983f50b6a1ba21a0c5ff05861704203860b02760d0433186010dbd0d0620385ff058617043058f5106820d3409d86178b86189a308c0d10b41182e20381e283470b7c1d781a28bff108c23e45ef8526399a2cdc01f01ed126627386268297139c1c0840f186a2f0c0a58ad08307173c0c1438f890e0b7a0d0c59b034107ae2e58f4483070e3c4f8414d829a060a0bfc499092e2bdc0a186288173064c0f580b902fe182c30f44f38c4613ca2b1c563186117b661e8c51039e2bc22bdcb2302822e1a2b5c14315f915a624c849702822fb22aac4d71e8d078e07c80f700e239020eccae317a6050c6034117822e2afa0a9c1d903c614420a4ce9b02a6052c0a48a8e82a72abc0a98b2e814f029c1ad835f163105360a68a9702862cd20a6c14d02822ada08bc1171516050c5954117829a05045554115822a309c17e8c1c822b0bfc17d8c1e813b027408b8114887f155421f899a822b303c08a8119168d159e1af8b168343068471c45638af6050c5f18bcd04922e222abc11b0ce115561c689d689a313442a84543828e2dea29eca33046626fa287cdf9193513fe2ea89f089ef288c4bb89f5122e32bc50c414589ee13fc0a88145155913fe5ea814315c913de5da8c0902962b02222ce9d088a05440a28aae888b11145db44cf899e2da4608814d15d9133e6b7814f02a22a3a222c14b158500a601482ec849f05ec150853b097a089422286b7099e18b41e9824e89c70ea41db421b85c6086a222c543054208946b28f1c87af16041eb40a388ba16b429e80a283a706e40e986110cf232742b544158a3606e409a867308660c6c04a850e83cb0c6c1b181e487b310c42aa436588820d940e943d7897605b4397438f926229944c78c7f07d90e2e63683658c2e333a1b1c56306c501be2ff806e841f0a6c78a40a385c612f41d8822109ee1a1433f80a3036a1a7430c820e86c7159c2b484ff08290d161718d26867b111419e41bd886a33f40bd8a1c814b0b8c29e84bd0762117418e86750cfe19f432f869d0cda0d941b1838f19c20f541ec85570716138c70785ed068a17bc0de80a4848f0ea417186d30da21a743368eeb19c2332c12384db1a4a0f5a351c5a90af2110c6b1864a8d1f0ea411285811d1919d622e86748d131b2c33c86d10b520ec421a8df08d0f0b0c06d85a6843f087c1614685863a332467e44ff8b5e13fa33ac1351d4d) (ReplayFast.packedGroup 6 0xc445e88b1014a234a017c02f096d00f609a81e4805f00bc021803b08a2119c23482d1031a02ec0b9809f022e171c45388b3112e217c423887507521504114803c80870a1c021409f9116237445a88a91092148c2714043805e010c01d80bb02e60a5a021c02f01ba00ec16880bb050a114423384690086026418882d90046027c0c183308087237445a88491152010c27141a58652109a0d1c3251d7d05ce13581730b4d0636133860682e709ac1478173047902ee6ea80ba82ff12dc235845082e322a444c88dd111621dc41a8579067905960a6859f0765056e459845f117d055618c85230b52137c766820a816b148c454882311a22264262809505ae0c64366405d941a0e2450f402f80ba00bc05a80bb8176169a0a9c22502c902d601780b508a1052e42288a5038635fa05bc3251db902d625b841b0133189c04c86d709e502662ac86270dae0cc2017c02f00bb114425b846b007703dc034402f805e114425b846908d6106c2298587090610a405a80990b4616142c4822b1c0608ec147805d00760b0c10880b7022e226445488771116208c0dc8364822f171c43a829d10bd02de08b8aef17c2050c60a403b856a0ae40f380b70b2e045c57481d90076067c10b825f02b60d1a04ccdef0b12026208bc183022e226204cc4db052e052c10c81a3013205a20a5c4db05860a640d140b588a212dc234846b050a02d208bc389142e0e244ff8a07135224540a58a14816b114420d80f91bde02d421482c3050e0a9c0c640b5850e0ae46c48038805f11440178467096d0286439829d10b902764ff8a19199e2482020c9d90712274a017c02f08a212dc235846908a2106c0348183008101a646d85d111b901062e385f91d4a01a2017c0a1096e1144241846b08d200ba01ec5811c1100be228841b005e165c0a6833105fe054c04e83b3007a08ac2c4823d02aa045c0208195034a097c31c863b19b602a4062873b07722b1a01ec45108360cc40a983b3083200bc2cb84db02e20b0c14a817f052e077c0eb8219038e154426880b509a600f408b824119d905fe1438283038a060c27b83890e8905c6228841b0ca9054e15e83928143054c050416581de0cb20a9c5050a0e054c29740a188a212dc235846708d2114420c817108a6136c21486d70142168c16182990a6206a42a482ab02ca22d444588a911ba21dc6a7886082cb16f40b2817e8353162415a41a382d205fc2e388a7119e225c43a8847071203b20b4c88b02d222a204cc33f01310286228841902e210a41438285014201d403984eb0a9206360d1817f0b8e229c467818d108d068e41a888b11320e2c411418d995e20820c1c17f0b8e0e2444b417f8b8e22220b8c1531ddd05a64688cef11b9059636e86d919ea1a742ec8165148e22bc4658ce111250596450861d114d052e1238524816302c46f7400b821a002a0a0c4430c9504be0b38164824f044426a411985ee09f208ac3130665044e1488df881ef171c1f540dd8836114206ac3f9084503462118400817709ac6f7408d80360232058c12704d23894079408d80c603ca03fc14315b901de013829107e100ee08c803a80e32bf42a18bf280d3309c5f6814116e901566cd80a119a613ea013c02705120fc201dc10f023a2e42015c13510e5009e02a8ca3005600ec15e82b905820b3c03f8407052e03e407b8da300f201dc0388027004a007c06e8171044602c416c8565011a07dc671825313460b7c0348526811b02d41ae873d02fe023408a8b9117fe03446d785f28163112c287407f9bf2015601d82c1007600ac203829700aa347436b4055805600ec2038297057a02c406983b30896015423a847707fe0e7c03f4055805600ec20382970162034c22582df075e02ec10e80d50682015206ac2df073e1a54239814d0b9e0f9205dc6fd0072123c2048054816300ac20d80b10b16139c21b40b1807600ac20d82bd099e101c14b8133017602c41a9839108e60b7c1d783ff00a902ee0d882750b3a060c462407f829a0354198403b817600ec3088def017600ec015812f19ca044c03f80a0822700ec097802b0bde11dc03d81130b1608dc69e862680f701e403d8270825f163c01580bb022600ec13285ef025e0a5c3138e75071e112c2e180a0825f3d447108424822702ec015841b0076068c23a84770b1e3394097823718f6121c1498360817700ec6f7802b017611dc089814b1aba100c172858b09de0dca0a5c0130352034c1cf844b07e1044e01d82bf007600ac20d80bb08ee130c0c6858f046d02ee01d814b0176357420185a101b237bc1e040bb829600ec6f7802b01a6399c15b844b052a0b7c03483af04ca02ec198805507fe11cc1f440bb873e11cc7ab8262807702ec01d802b080e366c03fcd1d052d00ee015803b08ee02ec20182e51aba01fc6fd83c081e31fbc2db40bb807616fc16140818ad630b203fc02b007611dc03f84031af2357420d858b05ca13bc0408c81052610f4348408188060b94380407f887200ac20e803b00fe020416185c1055e054c14b809f03920bca03fc02b00fe106c6fc811280ff00ac20d841d1d5a00ec23b8db30c6a0e7c07884c3017601fc14b40bb898614b41aa830d0ab6162c2778274807702ec01d81cb080635740b441cb880600ac72e8d1d1ccd068e0a580bb0bde32020a5c0bb1aba)) (q (ReplayFast.packedGroup 6 0x5fe22e83b107a905ce2b38c7482e3012c022804717520d7c583416f845a31e2053c0a70cb905a645e84e51171054e2c08ee880b3127c02c414d82a6231c0a688c90b061744462414d82a605320aacedb0b4d054e01a835c829b171c46340e781ce35620a5c2ff1b8504c60ca82450381046e27080d5098d04261e6810080530c2c2aa84d70051041e18a8048807b04ec756803d1c5903b61018b088177057c0ae807c816b1c242f48712813f234c11988a2813b163423880830117001c259408785ea0cbc32682c480f7011c684405d897a151467040598936001a01ecdeb06fe151c74a402f9ca21c34728808708be223a003c007005e00f402c8449113a00d42c7809e80b3113402c886310f600d444382330b1e213202cc059052200d402e83d9082a163444d405d9072219c439805d0b1e212a02ec22504ae3c4c25e818480b3163c1498813102e20441198043806a207a01ec289000d00be003844d089200bc1448035007a0106020888a807b00d421480430a6a172c45e803500560a44149803d17b61a0c2fe814a807b277c01e891e808710a44608519070e1d2c18d804305220a4c02c8bdb0cfe196419c8095120a0f1c477405993c2248401e855303a5010e01a88da806300d4452402f896e1134224842905122c840178031006a01062e58886806300bc01885cb006a22f2018c0350a6a172c018803d0526207a018c03510e500be44584b7008614640178a3713d216bc75a8031052611b4496805d143e06e453b8ccd0a6e0c64355402f88a6010c3a5831b082619fc32c829300b2130401783d9103900be1d58453005e2794482846d00821b1202cc9e1013a248423684151459010e01a8a59148227c41ec8293126100c65248ef907ce347c52a402f99fe27ba004c14d008609da003c031088e0024017849d000e162c69180590b1e01ec045862b0a6602c4372818d03ae05040dd86d30d96327433d81551099022e15483f280f700bc24e800700b200240188447085201ec099858f1a46162c2c6862b011602c643a88d90bca229a045c56d0dca063428b857903ae050468c86d305361a7442e8eb310b501ee6918285050e163c03d83a11e56339413f407b8dfa01ec13f403180620024017800700b2162c04588bf0e5221d446a8897014a1634459408b893a348c2c582850b1e0eb445388bf10be20cc46a88d9108e15cc1d585ad0a7d010e1e683cb0af618da018c009005e001c02c849d1a4610a4018858d0b1e02c414283f30116145c09985b30d9619e40c680431d621b92018c2a90b1a00c2058c0430dca15b422e80ba80b3160c0034009805e12740038397073200244d18e270b1a162c69182a91a7e045c1768416801300bc1ca8450800f00ec2c38589005e001c05a811b117e111c24e80b100123ae408380f90b562224453885f112e22cc42383a908c616040778225164e2df453a86ad079e0162004c02f093a02d408d8007117e111c058838708520e5c1cc81bf0b4e136c64681091bf20024098821f053221d444488a7108e03b446740b18b0a09ac2d3831501623cac1618299114e225c45988d50752118c1a285408163323408480b0823702d446e41179d5a069207bcd1701b708140ff40b5800e036c2e380b50b22235c46884dd02d102d600380b501b7111c06e40b58b8e00ec01780f7016a099c2d380db05860a6415282ab02e102d601780f7085202d445a88a910ee222c4308f150a460a6408b8686816b10a444582870169045e12a826b02a6212207bc02f00d20e641cb81bf0b4e136c0b440b1816204c40d98718816337b46d440098b4e0a146fc8131001209fa003c02f093a10a40b9816f06860e541ce839b069203dc24180070792072c205813b11ba05fc13b8bc117ea2fa455d80b105fa02f40e48556800f072c205813b022e08fc24688dd0d9209dc5e08bf517d22aec0e48bdf1c06046c01982fd017a001c65e86c717ae066c0ca8bc7076a2f420bfc461112d03de017816f072a05cc0bf88dd0b1203da0bfc42911ba16b41428183114e217c33e83ab02fd072e09a887483932fd42cf8bde82e7171c017816f072a05cc2c3806882e7102c728817282df102c228409f82de22f2017c1c9005e111c45f81c9013e00bc22385830085072604f8429096e114c238846f0392225c45388b31a0e19f433681ca83b3163c42f41cb8396162c46a41cb85c6350c2c188d88393027c25b846f08e200bc22381c90b0600c62c58030817715b405d81ca83af174443941cb876216b444688a510ce214418e82210ade04d411483631a8102ee05d888f10ca213c794882a839312dc23884530852160c0c686e51922177436a85171ad6071e142818a831b1744452409f813e00ea0c1c8a71dee225a04fc587013d05fe4238051119d05ce45488990177145c2f4409f807600bc2238429013e02ec2c488bf022f237429a88751166217c09a829d074502ee2238589050a175c4598a35114e217c4238225050e20841eb88ce813f00bc22384b70852027c05d80dd8b8e230205dc5c708a6037405d8ef9145903761d885c701771d2c20885dd0daa0504454409f805e111c21482850b12027c2c482850b8e218425b84530b8e22a427482251091027e28b85c7146e261c4e08ef90a1612ec52a402f82fe00ba021c5d1117900c62e886e710e6) (q (ReplayFast.packedGroup 6 0xf3c5fb813d05dd0236074808f01a60aec074808f01a6051c15680e3029202341218b8b0242035c074808f02c2034a071c08f01d20afc06940d781ae036410a40bb8abe17aa046c0e9028e0232052c04917f1023604780d305820afc15d815f02ba3a840a482ad0482156c2af8bcf17f2041c5f7408b84a2038a034c19f09f1018609684a301a1014625580068023004405d828710ed00464118061011600d40088d01011a0184424882311520eac38a806880230234424882302da148404580bb115201446b686d30da2185431281d1036a14040db8011104e04cc66f81151275014603080351092208c04588a9129a029401a83ab0b5a01442c489ca814b06dc30981d0811b018401a88a908161782034c0ef02da02346b68de309b61b4412a866702a901860348849017622a4052840b086203bc14489f10e9604ec2728061089a2cdc5fc8ebd01f1022e045828908161d2c05d80a5011614a442488a9075612ec2d6840b052624140b680ed13b20c7c2a7851102ce00d44f884e50b921a2c1df899d0b26139c09d8bc881db02ec454884901160a4c48280ed0cfe3ac2076ccf50b9200d44f8408b817621dc14388dd0a3a022c42488a901e604cc08f80ed122d047e099842f0a3a05b46b680110da61b4418e8cf50c4a19445128593135a045611286a481e70714153828281db10bc75785dd0daa35aa045c8dd1152212407680a5011622a42178d6d0da20eac2d6805110c1022e217808b0a2635d41d585ad11f235ac02886d081db16242a780a51aea2124454871501e63684158859309ce03b427285d1126605b409789911bf22d5a076c93114d2299c07640f3875612ec2d680f3126229a44e4816d044a374c1dd40f3875612ec2d684e501e60efc34585d1137a24ca079c8f9139603b6217808c817722a421881351092089c06480a910461b2c30e829311b902a633c8c9d1d8a02a2052c8a9111610b416b83ab1092102c05281cd0e963b2433240a5814a222c1d5884905ae147c1db828d11b902d61d58431039902a61d584311dd9029e6ee864709e9029642480a91152029448a80c913a502964548849195e22a416b851f0756212405380a509ca00d449840a990920a24445851f11520eac16b8caf014f0edc49940a59116212445483ab05ae10b452386930cd6073204ec17d0c1e02a2046cf431ad9022e18f8d5480fb172c452407b806a221a033cda31bf6001a032c43b088210cc1ae84fd1139018e01a81ea80c313fc4f6405984c2094c2ca811e809f139419d404d8a1a142406786be8013002402c404b8012022a023c00901750116004809c800f002400340378012062200ec0090e31006e004868080330024330401380fa0026022804b0012006c1bf87030032162c01b8013003a053427e86e30e1e1c8438980a505121be200ec0190026011c22c80830039011e009870e8033018c030806500ce00643984037831a004c02380370e1d011e022804b0012006c1bf8702806f004c041858b078a053400d8009009601143968721037e145c17180a7006e31e41c486ff088e02d201bc009009601140b883cd02e5007600d800900960114023838d02de03b200dc01b003a00d403b401d8ca6006e009800900c60184032806700321b8c38787310b1611ac0c187210e261c0c05286f9009e163c0de82890e5900662e3801b0e59004e03180610096011c032806700261634398801907c2070400dc5cb03090066031806500c2019c2c6873100260fe402640098012074a009c06100ce163403180650391002600480370026006408a84a700f50066004803700c2019c23683328027002425284ad00f5002601b81d30012004c25281a4802700240e98037022a006c00c8013011a04dc00481d3006e1284234801c811b00240e9803700c2019c76583a10a5206ea009c063003603cc031806500c2019c00987310e1e1c4c22f8019003604e400481d301a6065c6ff8395090100260e9870f006e012c00d8019008e12ac70084a70892127409c808d0011074e031806500c2019c00981c9860e1cc20b2c5cf0299004e0b280130e25059601b80610096011403384fd082e0e92009c01300360064205813902ca160c393858f0dea0fcc38482330df105960b2858300ed059601b806100ce11c419940378ca61cb40b28037038206342c5847108d6163c0de41c188de063201bc1650e5a194c031806100ca019c0e0846f006d070639680190036072409c81bf0e26194c0b284a1093a1c3c0c681c1009e04d437c41c982ca194c235818c82cb06342c6858b0e5a194c009806100ce389c690858f074234440de40138026006c00c81370512006c0098019026e0aa40c640138576004a01bc5c70e61004e0e4806300c2006c00c801301ea1bc437c82b7006e00d41498727196e059406984a708463d5a01bc2990e5a06fc28b80370dda0abc0c64013851e018400c8cb7011a0ae414880130dd6063410982af0dd90726154828903190076030801d00ce12e416d83a10a520a341a741c18096011c5f98beb079e2e2a0dfc4430e1106f637a87210e1e1c0c37681bd0e2506ee22485b6822b12cc03085b7070a0452027c2b3009d069603080670b6e35241c283a08263043c098418d80c6018403280670e62171c3964185806a1c9a027c04f0e0a335a0c1c4710999) (ReplayFast.packedGroup 6 0x66c05e810d007e00b470e82ff00522fca006c1f71435000602680030026001411c8bdd04762f140cd822b177e380c5c58ab900022fbc012800d17e600a45ea80cd034e07dc0558e110042164c07d4029833602f4086803f005a073c70e800b05ea0c045f28beb17f208041ef8028804b000c000804d0026001411c8bdd1c062e2c11f824317ca080402f8021004a35f4055405f800603ec6a3813e800301340018013000a08e45ee823b178a066c7018b8b019e000411f824317ca08040558021031e162c79d400197160dbc5fb836b17d60f4c067835915722efc05e810d001a00045f982f9025202845fc404d8006004c002823917ba08ec5e2822b15722efc7018b8b021a00fc5e78245009a2fcc02f806917de0dbc1b58bf717d60f4c0808e1b0be901a603482f105ea0bec5f58be707be0b2c4fe80de80d3066c05e802d1c39017e0b18b8b048a066c5df80bd021a00fc0348bef00be0bd417d8beb17ce0f7c6a54069971609145df83131a2e14540f384a103222fdc304806e809b2e2c5e7824503362ae45df80bd021a00fc016800d00d22fbc0678d1703ce064430486330bc6096c17883ef015a008c026406982c6066c17f805f813a140c0f38a1b17a9003655c8bbf017a2e2c086803f005a0d640068beb06d60ddc5f78bf700e20422002c0130b360012026c515090604645f582e90b220baa00bc00d17d500160018bbf000a39145f7801717e61254019c4b90299005e6d18012800b004c0018da317ee2efc5f9848909660532001c069056e034c03480050006005c242814c802f01dc2df858708fe11f41ba8424800b000c0098129000a0c4c06840058026034c0948003000a038c1ef8308800b034c0098069011602940018445000a0f241e981570b7e384a002c4bf023602ec1a880050246108c43e400585f600cc08780e1007e03141b481310be601e40578e468007034c2228069002601342838e03014a0384087801703f20514061819f000612fc06d84b9084a017c1e483db07be055c071835b01fa0bd400285f280bf00bc24081568007034c03481f9028a067c06180131c06029408780e1019e345c05681e70402008c03c824500be020400180e3064e394c1e484c901fe18340c04003824e39bc0018ed680bf004c067865b0159005e06984450026013470180a5021e0384283850506b2005c1e4846d01fa17cc327805f06d60f8407180f3058a02ea02fc46d09620f7c1be40178026034c222804d1c0602940878513002e017c1bb84b480bf034c0268513088a004c70180a5021e005c25f80ed1d960d6401f85070a0a120c034837d01c6114c17a80e9079e0204079805f02862bcc01983790572051202fc445159a00b4060812300be02bc0c340f382520c3c6d540e981a6004c70180a5021e0384034829905ea22d445580fd0be6193c71a82e7058e0b246a283c2802f004c0698e0301da3b2c1ac80a501c2120c074838706d60dbc1ca80e302ae0f4c43e88b5115603f420685f30bee193c33b82c5066a195c33385cb0356005c44d40ed86b2034c05280e1090601a42dc847101b6055c1b580e307a6119407e40e39846050c57a40db8b7e12d2026c06901a6013407b84b500d2038c06d8e7e81c7013406984bf00d207e4076404d81a601a402684bf01c60dd40fa80ed8abe0512071c06901c601361b881ff009a0d9a071c0d30969037e0948e8081af371478040d3857601a2057c19b033e02bc1da814480e30bfc2f985f119b6052c0628acc80d3004c0348af1028630646fd806900262bc40a18c19047601c404682c1051e17b403fc819102501e603f8c0280d301a400980791e96111205dcc2102862bca03cc069002601e465180a501c20954121810f0c3617d431d80d3017609740ca819f028a0ed403f8186817701a400980790175034e034801300f2328c05280e10c3617d431d810f048602bc0cd825d0177167c6d1808080f301a4009822b047608e422280af033601e470180a4815f30040a18ad4814b2a8c0a18b9281430c5c024407981c2090c08782590c3501a60098071011a02843a580690b1201e2050c0cb1e2207546e280ac811b032c7888ecb1a1e393203cc5cb010901a603480a1006a171c0e588be80e3032c092828501ea007c6c480aa80d3165c2e28f5307d5004e06980cb00260b0415f82bb1d42052415680a500d204840b08071047e09040818d9900f2007c6f0858d01563c040fe846d05061ce42dd874a80e3034c00980cb05823a8415f814905760ab40528069024205840cf808d00e2167c08e825d0c6619242af85eb094a1ce413c80af0b763ad42dd82a2811b034c00980cb05823a8415f814905760ab40528069024202340b040af83aa348c2c68696814b067c06980e1021e090c30d85f50c7609742cf80711cbe023625680ba80f32b740a38b5a80d32c940a38aa2802701a459b8ab9011a034c06582c1057e0aec7508149055a004c03c8bf9062e0c4418a80710c7a0d442f583b9065e21ea03cc0d30582156c7504013802601e45e281050c6618240578bcf0ab6029203cc1af0ab62fe2034cb3715720234069810b024204ac5c58149007e037c06b80ff0be601e416080691d4101e607180d3025a01c403c82ff05ee2fbc177836b0a29038e0ae80d281af034c096807102422e2c03c83c9079a)))) (q (q (ReplayFast.packedGroup 6 0x172c00385d103b217442e5800708ae163443a88b3055207542c5889711aa12f41718eb30d321a7c337801108d622fc2d6817f0762166435b8225038d00462e580070ba2115c2c6808310ea0aa40ea88971166162c46a8eb30d361ac435085df0a6e0eb4691804b050e0a1441982c1057e2084772818b02f6146c0db856104ae31340f7400f88e2389c2a586c30502325c6f3800d163d000600785870002163401180248003377c0088587095216340208001007500962338e89193216441f08e53095d0046012858708ce377c02583f701ca004400685db1932180c1d080730986156c27882748023119c00884b4804b119c00884208047112401d400f801e0046224858d0b0e00ea007c4671bbe32646f080e7198a016c67840098006172c003c293005e003c0008449000e0a2443b88c110460f644544007800e0044205800f065600b2003c291004a1634007832b006a00042c782930046002403380551a46009c16086fd0072101400340278b16139c0068372804b003c19580010b16019c1448011081604ec01a800d09ce0aec04c4011802200ba009cd230b1a152c19289a3022e00a46f58d57082d0046009800f000210a42c780110512000c27e8997113a162c29e82d71a721a4c33585750b1a26e2009c0110026003c000832b0512000c227889d001208cc2c58d23104e26ac4384013801e0004224802e80230a442c788590022004c01a80271a46162c144800313ba25fc51e84d9128d004e2c782891dfe000a008c00309fa004444e82330061004627e828913cd003e144801100260a44441886f000600d4018823f0466003c22680270b16348c41f802509b214e2018c58f10b1004e445801100260a4400240139a3a2952008c289002200c443140118022004c018cd49005d004e148883b005e13f40018293002611bc43e887b044e16bc1d483c707ae2432009c58f0b16348c009402f800600d422b4013802623cc02789368027004c14d88288027095c1138571121e18c446f40119116347400982910021004e0018293125a0a444c38eb5044e17240dc8f0880070a4c0188013051200d414885b1010a00cc214844d118a00bc00181b9117a2114113827b0c8a17ec2ee86410cce22942c080ef075601b2019c28900620a4401a8085108a003c077804310e60fb446640319a3a004e00985b10512000a009c035002600c401f80370066231201fc035052600044884037806a1124149892a806700d44438033006216bc01a843b0526207448f89310b1e23dc114858d1b6a122c49340338906018a018c07b006a0a4442288a5195e2332017c2930085004e1488031005e00d442282270026199405a829300ae2442017c1b900620eac01a8291108a03240538a10805b113c000402b8276328472740299a7e34ec04d807508a9009604f887080470a247a4402182b6237200bc0070971003e0008d3110f50006149832b052200040ac800f1d1639cc0f186df1ae1003e0008159001e0cac148802504ea00a426781ad002e00840118ef31d06121c01940298b3a010c0148577006100a601a8844804b0cac6eb8dd5002e0084011c023103a0a2c4074023812a15dc57982d71085008640b883f14c6228200bc441029e054440b883f114205b4544400f822600040ac82911bde111407c80f1033a0cac75e840f0ab616740b481c305120082000c001006a0194220807d11510006011800f004a025404782c1006a00041488029002e0364016842100562c3c5ea855b17f2375c75e84e7178a041c2648bcf02c602e2016c4a5004d005e16080350d223af42e18161002e00ac27e891f0b962482015c28900fd005e00b8bd480530b0440e832b05220b5c6fd863d1baa3bcc0634025801e008c04a881d06560a446bc8817101e0b5c0778b6f1baa3bcc5c1855916ed003e1448025052200d40118095103a023c1958ead087205d460082dd03b6308404b82d505ae0b4c0d88c09033202540488093005a1b846fc874702d62d24075800e804b008c04a881d06562efc03f8e4b05ba3bf440b402386560a4401480351b36008c1608af90abe2b92011cd9b052203640128d5d0b423c440bb8aed1532008c56a402582ba366c1608ae5004a156c58040258522375c01b8ad5004a2bb40118a98804b0a4407c4023804a3984256802280532b347398d710abe30a2012c12b025a2bb4011cafd0b3e08bc4224021881600ac219813b15721b5c5ea401f8b5e19a2009c135015100362538050801716ac127400580222342001c873006a21d2000cdc700020aec0018013000200145e7800b17aa032c0928f11011a380c5c58be5049207a40068023003e022407a80590042365c10483570a9a00945f784a5095a394c5fb83e1005d00962af8bd48043014c412400d8006002c5ea8013000200145e78be51c062e2c1248193157202fc0658f111e02003400bc55f17dd00361ac84ad06d6005c5f9400b85820002002c2c1019604947888e0317162ae40168bd5017e00140058bf301421a42005c02d1c062e2c06581251e222f5405f800517de120c09f804903e20c2c5f38beb079e021c1ac80d6800b120c01f84a5095a041c5fb8bf317f204441e681a08003000c0098e0317162ae45df8005045608ec11c8bc517ba0134000800d028a073c0058be5040202cc11f8d1717de) (q (ReplayFast.packedGroup 5 0xd400680d5003a00dc0208031053a0ff41fd8049003612b403084a90c8600240218023007e153c05b8029059a38ac00a401d807619ec3208033001f003c012400d8b0e003400bc14d0082173c018400d801a0a642c2801d007a00ac01c82c3008a005a01ec00d008200c42c48285006a0a7401740398072057c16085a709b6003414c8585005a0104018829d054200bc01b81c5050e0a0c0138d2f02f21aec34c80250d1a194200ec00d0b0a00b4133826b04da09bc01582bf006a00ec02080310b56005c025801d08a6004c3478032801b16140168041006216ac00685a7092209ac01a802b044a0afc2c3803b008e114c22d804b029900360198589006a00942c2802d097a0104018857d001a00ac2c38285007600bc14783a9198e06e4013400d804a162401a8041006216ac112800d005e161c01d83a907ae0a1c013400d8b1200d400680250afa0c542c2858704e6089426d802d008200c42d5803b075201742e7800b00d6004c0a68037003e11a4026400d801a00e62c48034801b01040188585005a00e42d38587001a0f0c36c863f009e00ac01e8e7b051e009a027c0390b0e00ec02080310b5608942c2802d0b4e0034023c04f0785003601d84db008200c425e85ab08a6116c0048043029a32841928c8d00960034019804702be39f41bd83a903660b8401586a91c3e1a62027c6db02a600ca01cc26b005608941368255008200c42c2802d0a7616ac012857f0b0e00ec01c84dd0dba1b6c34e862f1b1a132c1e8824c807314d42e785bd029a114c023804a802700e40208012809b045c71f81a2801f12ec007404980360b0a022c5a7062a32fa020c58300050086020814c80130024010404380123432020c00903e500fe004820c807b002479b403b801222ca01cc009112d00de0048832806b002442f40338012229a018c00911b900be0048874805b002446a402b8012211a014c0091111009e0048820804b0024467401f801222fa009c5c71131003e1d4857d003d001e1138ee68007001c00880030a2e0c1401283c90106009c4188013117a11ac2c7858b00962174469800f02f6225466586990bb200a46b58845050a21cc10788a48053000c00384431149004e00380030022009400988950052162c469402988ba0c7428b85a9043619fc72a401380060c1400881d505760112007c46b001e004a013c011055e162c00183051a4611ac181854d004a145c0038895117a234c21a80a2804b0044003858d1161008e1ca8ddf088e3b2c6a88469005607ec01e84ae8007001c00188d88023001c001803a800f172c2e8800711ba172c00385d1002209cc2c780b08023) (ReplayFast.packedGroup 3 0xa3c015400f8016010400482870569002e0048041001606a400480410062003401983f90076002c0178027055600d473d800f0c81002e2c4800d07f2002c142802a801700d4013803b00660ea402080310b56089400a4009808200c42d580090b1200d4005803b050a00ac1128287004e00cc1d4801587ae0092005c041001a0fe40104009802e005401b800904d600ac0068589006a010401883f9007600cc1d48581001616140164015801209ac015826f04da09540178589006a08a40208031053a003400b83f907f6006401d803300360ea42c08ee70c5a1b64125854102f2081c0094009808200c40b2802f0b12))) (q (ReplayFast.packedGroup 2 0x161c45a800d10c222a4007828510ed003e2bc82290d120502006c5890005002e0a685d3000f010400380108013037400f4007802e002c00a8009001e0aac01a82a7005e08a400683f900760a641f180330b0200bc1d48041006216ac0358007003e1b642a08013004600a401f83bd0049003e2c4800e802b) (q (ReplayFast.packedGroup 1 0x3c424828510ee08a400286a2801f001c00585c70006002400680011152110c45a83a910c2145c285800589762342001c0070b8e001400180070b8e) (ReplayFast.packedGroup 0 0x104003800b0b8e00340018009000222d445483a910c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19397 : (runProg 6 (evenMask 217) (s19397,get4 s19397 0) p19397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h94 h96 h106 h114 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19397 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4698,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1172,Z5672,Z1172,Z1172⟩,⟨(R Z2290 u106 106),Z7407,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3471⟩,⟨⟨(R u65 Z206 65),(R (R Z4995 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1487,Z6722,Z1487,Z1487⟩,⟨(R Z2453 u79 79),Z7834,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3739⟩,⟨⟨(R Z518 u15 15),Z5107,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u4 Z1837 4),Z6879,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2735 53),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨Z942,(R Z5379 u106 106),Z942,Z942⟩,⟨Z2027,Z7167,Z2027,Z2027⟩,(R u57 Z2956 57),Z4282⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4919 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1222 96),Z5737,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7464,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3548⟩,⟨⟨(R Z280 u78 78),(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1571,Z6759,Z1571,Z1571⟩,Z2485,Z3792⟩,⟨⟨(R u68 Z577 68),(R Z5156 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u117 Z1905 117),Z7038,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2760 53),(R (R Z4104 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z5446,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2079 u120 120),Z7245,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3076 u59 59),Z4366⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4945 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1346,(R Z5787 u106 106),Z1346,Z1346⟩,⟨(R u14 Z2366 14),Z7555,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3593⟩,⟨⟨(R u4 Z347 4),(R (R Z5035 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z6781,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2581,Z3854⟩,⟨⟨(R u14 Z653 14),Z5263,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1959,Z7071,Z1959,Z1959⟩,(R u53 Z2820 53),Z4142⟩,⟨⟨(R u117 Z1056 117),Z5487,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2159,Z7304,Z2159,Z2159⟩,Z3257,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4965 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1421 96),Z5846,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2415,Z7721,Z2415,Z2415⟩,Z3691⟩,⟨⟨(R u1 Z398 1),Z5073,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1765,Z6821,Z1765,Z1765⟩,(R u56 Z2671 56),Z3886⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5331,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1995,Z7112,Z1995,Z1995⟩,(R u56 Z2882 56),Z4198⟩,⟨⟨Z1118,(R Z5550 u106 106),Z1118,Z1118⟩,⟨(R Z2237 u105 105),Z7364,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3341,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1177,Z5682,Z1177,Z1177⟩,⟨(R Z2294 u106 106),Z7430,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3498⟩,⟨⟨(R u65 Z213 65),(R (R Z5000 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6734,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2461,Z7844,Z2461,Z2461⟩,Z3763⟩,⟨⟨(R Z545 u79 79),(R Z5128 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u68 Z1853 68),Z6914,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2741 117),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨Z966,(R Z5397 u114 114),Z966,Z966⟩,⟨(R u56 Z2033 56),Z7183,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u123 (R u121 Z3029 121) 123),Z4294⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4925 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5754 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2348,Z7475,Z2348,Z2348⟩,Z3569⟩,⟨⟨Z323,(R (R (R Z5020 u15 15) u79 79) u106 106),Z323,Z323⟩,⟨(R u96 Z1583 96),Z6765,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2493,Z3806⟩,⟨⟨(R u68 Z587 68),Z5164,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 Z1914 117),Z7053,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2787 117),(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),Z5453,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),Z7272,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4951 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1358,Z5795,Z1358,Z1358⟩,⟨Z2377,Z7586,Z2377,Z2377⟩,Z3606⟩,⟨⟨(R u68 Z361 68),(R (R Z5041 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u1 Z1674 1),Z6787,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2613,Z3868⟩,⟨⟨(R u14 Z659 14),Z5285,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1965,Z7078,Z1965,Z1965⟩,(R u117 Z2845 117),Z4154⟩,⟨⟨Z1070,Z5507,Z1070,Z1070⟩,⟨Z2189,Z7318,Z2189,Z2189⟩,(R u64 Z3267 64),(R Z4529 u114 114)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4970 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1431 96),Z5872,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2429,Z7784,Z2429,Z2429⟩,Z3712⟩,⟨⟨Z440,Z5079,Z440,Z440⟩,⟨Z1813,Z6833,Z1813,Z1813⟩,(R (R Z2714 u114 114) u120 120),(R (R Z4051 u15 15) u79 79)⟩,⟨⟨(R u65 Z849 65),Z5339,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2009,Z7124,Z2009,Z2009⟩,(R u57 Z2927 57),Z4226⟩,⟨⟨Z1134,Z5565,Z1134,Z1134⟩,⟨Z2246,Z7374,Z2246,Z2246⟩,Z3357,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4906 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,(R Z5695 u114 114),Z1182,Z1182⟩,⟨Z2318,Z7440,Z2318,Z2318⟩,Z3527⟩,⟨⟨(R u14 Z237 14),(R (R Z5004 u15 15) u79 79),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6739,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,(R u64 Z2470 64),Z3780⟩,⟨⟨(R u4 Z555 4),Z5135,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1860 68),Z6940,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),Z5417,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u56 Z2044 56),Z7197,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u123 (R u121 Z3039 121) 123),Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4934 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1310 u30 30),(R (R Z5762 u106 106) u114 114),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u14 Z2355 14),Z7481,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3577⟩,⟨⟨(R Z332 u79 79),(R (R Z5026 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1590,Z6770,Z1590,Z1590⟩,Z2502,Z3828⟩,⟨⟨Z595,Z5191,Z595,Z595⟩,⟨Z1939,Z7059,Z1939,Z1939⟩,Z2806,(R (R Z4120 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R Z5465 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),Z7290,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3158,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u123 Z1386 123),Z5818,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7656,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3647⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1712,Z6791,Z1712,Z1712⟩,Z2645,Z3876⟩,⟨⟨(R u14 Z667 14),(R Z5317 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1972,Z7087,Z1972,Z1972⟩,(R Z2857 u120 120),(R Z4165 u114 114)⟩,⟨⟨(R Z1098 u30 30),(R Z5526 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2204,Z7329,Z2204,Z2204⟩,(R u64 (R u56 Z3275 56) 64),(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4974 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1444,Z6145,Z1444,Z1444⟩,⟨Z2435,Z7810,Z2435,Z2435⟩,Z3727⟩,⟨⟨(R Z487 u78 78),Z5088,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1818,Z6852,Z1818,Z1818⟩,(R (R Z2718 u114 114) u120 120),(R (R Z4060 u15 15) u79 79)⟩,⟨⟨Z911,Z5356,Z911,Z911⟩,⟨Z2013,Z7150,Z2013,Z2013⟩,(R u57 Z2948 57),Z4250⟩,⟨⟨Z1156,Z5585,Z1156,Z1156⟩,⟨Z2264,Z7386,Z2264,Z2264⟩,Z3422,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4913 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1210 96),(R Z5716 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2323,Z7457,Z2323,Z2323⟩,Z3534⟩,⟨⟨(R Z275 u78 78),(R (R Z5011 u15 15) u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1553,Z6744,Z1553,Z1553⟩,(R u64 Z2474 64),Z3786⟩,⟨⟨(R u4 Z563 4),(R Z5148 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u53 Z1874 53),Z7018,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u56 (R u53 Z2756 53) 56),(R (R (R Z4097 u15 15) u79 79) u114 114)⟩,⟨⟨(R u4 Z982 4),Z5424,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2065,Z7221,Z2065,Z2065⟩,(R u64 Z3064 64),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4938 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u94 Z1326 94),(R (R Z5768 u106 106) u114 114),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u14 Z2361 14),Z7499,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3585⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6775,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R Z2506 u128 128),Z3837⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5215,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1948,Z7065,Z1948,Z1948⟩,(R u56 (R u53 Z2810 53) 56),Z4130⟩,⟨⟨(R u53 Z1032 53),Z5473,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2151,Z7298,Z2151,Z2151⟩,Z3211,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1415 u32 32),Z5836,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2406,Z7680,Z2406,Z2406⟩,Z3675⟩,⟨⟨(R u68 Z378 68),(R (R Z5054 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1760 u106 106),Z6809,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2658,Z3882⟩,⟨⟨Z758,(R Z5321 u114 114),Z758,Z758⟩,⟨Z1977,Z7098,Z1977,Z1977⟩,(R u64 (R u56 Z2876 56) 64),Z4178⟩,⟨⟨(R u94 Z1110 94),Z5541,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2215 u59 59),Z7341,(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3331,(R Z4577 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4991 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1471 u30 30),Z6623,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2444,Z7820,Z2444,Z2444⟩,Z3733⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5101,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1828 4),Z6870,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2728 53),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z917,(R Z5373 u106 106),Z917,Z917⟩,⟨Z2022,Z7161,Z2022,Z2022⟩,(R u57 Z2952 57),Z4265⟩,⟨⟨Z1163,(R Z5664 u106 106),Z1163,Z1163⟩,⟨Z2274,Z7393,Z2274,Z2274⟩,Z3451,(R Z4686 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4702,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1174,(R Z5674 u114 114),Z1174,Z1174⟩,⟨(R Z2291 u106 106),Z7419,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3472⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6725,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2454,Z7837,Z2454,Z2454⟩,Z3741⟩,⟨⟨(R Z540 u79 79),Z5108,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u4 Z1838 4),Z6888,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2736 53),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨Z958,Z5383,Z958,Z958⟩,⟨Z2028,Z7168,Z2028,Z2028⟩,(R u123 (R u121 Z3026 121) 123),Z4286⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4920 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1231 u120 120),(R Z5742 u114 114),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2345 u125 125),Z7470,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩,⟨⟨Z281,(R (R (R Z5016 u15 15) u79 79) u106 106),Z281,Z281⟩,⟨(R (R Z1576 u15 15) u32 32),Z6760,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,Z2487,Z3801⟩,⟨⟨(R u68 Z581 68),Z5157,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u117 Z1909 117),Z7046,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2761 53),(R (R Z4109 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),Z5447,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2080 u120 120),Z7259,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u123 Z3087 123),Z4373⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1347,(R Z5788 u106 106),Z1347,Z1347⟩,⟨(R u14 Z2367 14),Z7567,(R u14 Z2367 14),(R u14 Z2367 14)⟩,Z3594⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6782,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2582,Z3859⟩,⟨⟨(R u14 Z654 14),(R Z5269 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1961,Z7073,Z1961,Z1961⟩,(R u53 Z2821 53),(R Z4149 u106 106)⟩,⟨⟨(R u117 Z1062 117),(R Z5488 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2160,Z7305,Z2160,Z2160⟩,(R (R Z3261 u125 125) u128 128),Z4502⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4967 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1425 96),Z5851,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2418,Z7772,Z2418,Z2418⟩,Z3696⟩,⟨⟨(R u65 Z415 65),Z5074,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1782,Z6823,Z1782,Z1782⟩,(R u56 Z2673 56),(R (R Z3898 u15 15) u79 79)⟩,⟨⟨(R u1 Z814 1),Z5332,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1998,Z7114,Z1998,Z1998⟩,(R u57 Z2916 57),Z4206⟩,⟨⟨(R u94 Z1122 94),(R Z5553 u114 114),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2242,Z7365,Z2242,Z2242⟩,Z3351,(R Z4625 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1179,Z5685,Z1179,Z1179⟩,⟨Z2295,Z7432,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u65 Z214 65),(R (R Z5001 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u94 Z1533 94),Z6735,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u64 Z2464 64),Z3775⟩,⟨⟨Z546,Z5129,Z546,Z546⟩,⟨(R u68 Z1854 68),Z6919,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2744 117),(R (R Z4085 u15 15) u79 79)⟩,⟨⟨Z967,Z5402,Z967,Z967⟩,⟨(R u56 Z2036 56),Z7184,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u123 (R u121 Z3036 121) 123),Z4302⟩⟩,⟨⟨⟨Z35,(R (R Z4926 u15 15) u79 79),Z35,Z35⟩,⟨Z1288,(R Z5756 u106 106),Z1288,Z1288⟩,⟨(R u14 Z2352 14),Z7477,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3570⟩,⟨⟨(R Z328 u79 79),(R (R Z5021 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1584 96),Z6766,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2495,Z3808⟩,⟨⟨(R u68 Z589 68),Z5169,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1924,Z7055,Z1924,Z1924⟩,(R u117 Z2788 117),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),Z5457,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2089 57),Z7275,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3116 53) 57),Z4390⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4952 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1363 u59 59),(R Z5796 u114 114),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2382,Z7599,Z2382,Z2382⟩,Z3613⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u65 Z1689 65),Z6788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2634 u59 59),Z3873⟩,⟨⟨(R u14 Z661 14),Z5297,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1966,Z7079,Z1966,Z1966⟩,(R u117 Z2846 117),Z4157⟩,⟨⟨Z1076,Z5508,Z1076,Z1076⟩,⟨Z2194,Z7323,Z2194,Z2194⟩,(R u64 (R u56 Z3269 56) 64),Z4550⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4971 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1433 96),Z6109,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2430,Z7787,Z2430,Z2430⟩,Z3713⟩,⟨⟨(R u14 Z446 14),Z5080,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1814,Z6834,Z1814,Z1814⟩,(R (R Z2715 u114 114) u120 120),(R (R Z4052 u15 15) u79 79)⟩,⟨⟨Z873,(R Z5353 u106 106),Z873,Z873⟩,⟨Z2010,Z7139,Z2010,Z2010⟩,(R u57 Z2928 57),(R Z4230 u114 114)⟩,⟨⟨Z1135,(R Z5566 u114 114),Z1135,Z1135⟩,⟨Z2248,Z7379,Z2248,Z2248⟩,Z3359,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4907 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1186 56),(R Z5697 u114 114),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2319,Z7442,Z2319,Z2319⟩,Z3530⟩,⟨⟨(R u14 Z243 14),(R (R (R Z5006 u15 15) u79 79) u114 114),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6740,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,(R u64 Z2471 64),Z3782⟩,⟨⟨(R u4 Z557 4),Z5136,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1862 68),Z6944,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2753,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),Z5419,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2052,Z7198,Z2052,Z2052⟩,(R u123 (R u121 Z3040 121) 123),Z4314⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4935 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1311 u30 30),(R Z5763 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u14 Z2357 14),Z7483,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3581⟩,⟨⟨(R Z333 u79 79),(R (R Z5027 u15 15) u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1594,Z6772,Z1594,Z1594⟩,(R Z2503 u128 128),Z3830⟩,⟨⟨Z599,Z5192,Z599,Z599⟩,⟨Z1942,Z7062,Z1942,Z1942⟩,(R u56 (R u53 Z2807 53) 56),Z4122⟩,⟨⟨(R u68 Z1016 68),(R Z5466 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2138,Z7294,Z2138,Z2138⟩,(R Z3183 u30 30),Z4410⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4957 u15 15) u79 79),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1388 u89 89),Z5822,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2401,Z7657,Z2401,Z2401⟩,Z3651⟩,⟨⟨(R u68 Z372 68),(R (R Z5048 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1718,Z6794,Z1718,Z1718⟩,Z2646,Z3877⟩,⟨⟨(R u14 Z670 14),Z5318,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1974,Z7090,Z1974,Z1974⟩,(R u64 (R u56 Z2868 56) 64),(R Z4166 u114 114)⟩,⟨⟨(R Z1100 u30 30),Z5531,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2207,Z7337,Z2207,Z2207⟩,(R u64 (R u56 Z3278 56) 64),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4976 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1447,Z6153,Z1447,Z1447⟩,⟨Z2438,Z7813,Z2438,Z2438⟩,Z3729⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5090,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z1822 4),Z6859,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2722 53),(R (R Z4062 u15 15) u79 79)⟩,⟨⟨(R Z913 u114 114),(R Z5357 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2016,Z7154,Z2016,Z2016⟩,(R u57 Z2949 57),Z4254⟩,⟨⟨Z1157,Z5660,Z1157,Z1157⟩,⟨Z2267,Z7388,Z2267,Z2267⟩,Z3427,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4914 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1213 96),Z5723,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2325,Z7459,Z2325,Z2325⟩,Z3543⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1564,Z6745,Z1564,Z1564⟩,Z2481,Z3787⟩,⟨⟨(R u4 Z564 4),(R Z5149 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u53 Z1879 53),Z7023,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u56 (R u53 Z2757 53) 56),(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨(R u4 Z984 4),Z5428,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2067,Z7224,Z2067,Z2067⟩,(R u64 Z3069 64),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4940 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1331 94),(R Z5773 u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u14 Z2363 14),Z7508,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3586⟩,⟨⟨(R u4 Z341 4),(R (R Z5031 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6776,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3839⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5221,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1949,Z7066,Z1949,Z1949⟩,(R u53 Z2817 53),Z4133⟩,⟨⟨(R u53 Z1038 53),Z5474,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2154,Z7301,Z2154,Z2154⟩,(R u64 Z3221 64),Z4478⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4961 u15 15) u79 79),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1418,Z5837,Z1418,Z1418⟩,⟨Z2407,Z7683,Z2407,Z2407⟩,Z3677⟩,⟨⟨(R u68 Z379 68),(R (R Z5055 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6813,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,Z2666,Z3883⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5326,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1982,Z7103,Z1982,Z1982⟩,(R u64 (R u56 Z2877 56) 64),Z4182⟩,⟨⟨(R u94 Z1113 94),(R Z5544 u106 106),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u123 Z2221 123),Z7347,(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3333,(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1472 u30 30),Z6715,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2449 u79 79),Z7824,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3735⟩,⟨⟨(R Z514 u15 15),Z5103,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u4 Z1831 4),Z6872,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2729 53),(R (R Z4073 u15 15) u79 79)⟩,⟨⟨Z935,(R Z5374 u106 106),Z935,Z935⟩,⟨Z2023,Z7163,Z2023,Z2023⟩,(R u57 Z2953 57),Z4266⟩,⟨⟨Z1165,(R Z5667 u106 106),Z1165,Z1165⟩,⟨Z2285,Z7395,Z2285,Z2285⟩,Z3456,(R Z4689 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4706,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1175,Z5675,Z1175,Z1175⟩,⟨(R Z2292 u106 106),Z7421,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3489⟩,⟨⟨(R u65 Z208 65),(R (R Z4997 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z6732,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u64 Z2457 64),Z7838,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3756⟩,⟨⟨(R Z541 u79 79),Z5114,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u68 Z1848 68),Z6892,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2737 117),(R (R (R Z4081 u15 15) u79 79) u106 106)⟩,⟨⟨Z961,(R Z5391 u114 114),Z961,Z961⟩,⟨Z2029,Z7173,Z2029,Z2029⟩,(R u123 (R u121 Z3027 121) 123),(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4922 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z5746,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7472,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3566⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5018 u15 15) u79 79) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1580 96),Z6761,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2489,Z3803⟩,⟨⟨(R u68 Z583 68),Z5158,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u117 Z1911 117),Z7049,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2762 53),(R (R Z4110 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),(R Z5448 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2081 u120 120),Z7269,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u123 Z3088 123),Z4374⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4949 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1349,Z5789,Z1349,Z1349⟩,⟨(R u14 Z2368 14),Z7576,(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3595⟩,⟨⟨(R u4 Z352 4),(R (R Z5039 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u1 Z1663 1),Z6784,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2583,Z3861⟩,⟨⟨(R u14 Z656 14),(R Z5270 u106 106),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1962,Z7076,Z1962,Z1962⟩,(R u53 Z2822 53),(R Z4150 u106 106)⟩,⟨⟨(R u117 Z1064 117),Z5489,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2161,Z7316,Z2161,Z2161⟩,(R u64 Z3265 64),Z4506⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4968 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1426 96),(R Z5861 u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2426 u15 15),Z7782,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3707⟩,⟨⟨(R u65 Z418 65),Z5076,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1787,Z6825,Z1787,Z1787⟩,(R u56 Z2677 56),(R (R Z3899 u15 15) u79 79)⟩,⟨⟨(R u65 Z840 65),Z5333,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2003,Z7116,Z2003,Z2003⟩,(R u57 Z2917 57),(R Z4214 u106 106)⟩,⟨⟨Z1125,Z5558,Z1125,Z1125⟩,⟨Z2243,Z7366,Z2243,Z2243⟩,Z3353,(R Z4626 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1180,Z5686,Z1180,Z1180⟩,⟨Z2310,Z7438,Z2310,Z2310⟩,Z3503⟩,⟨⟨Z225,(R (R (R Z5002 u15 15) u79 79) u106 106),Z225,Z225⟩,⟨(R u94 Z1535 94),Z6736,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u64 Z2466 64),Z3776⟩,⟨⟨(R u4 Z551 4),Z5130,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1857 68),Z6923,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2745 117),(R (R Z4086 u15 15) u79 79)⟩,⟨⟨Z968,(R Z5407 u114 114),Z968,Z968⟩,⟨(R u56 Z2038 56),Z7185,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u123 (R u121 Z3037 121) 123),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1296,(R Z5760 u106 106),Z1296,Z1296⟩,⟨Z2353,Z7479,Z2353,Z2353⟩,Z3574⟩,⟨⟨(R Z329 u79 79),(R (R Z5022 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1586 96),Z6767,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2498,Z3809⟩,⟨⟨(R u68 Z590 68),Z5171,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1935,Z7056,Z1935,Z1935⟩,(R u117 Z2789 117),(R (R Z4116 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),Z5463,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2091 57),Z7280,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 (R u53 Z3122 53) 57),Z4394⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4954 u15 15) u79 79),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z1364 u59 59),Z5815,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2388,Z7640,Z2388,Z2388⟩,Z3620⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1692 65),Z6789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2635 u59 59),Z3874⟩,⟨⟨(R u14 Z663 14),Z5312,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1970,Z7080,Z1970,Z1970⟩,(R u117 Z2847 117),Z4158⟩,⟨⟨Z1082,(R Z5522 u106 106),Z1082,Z1082⟩,⟨Z2196,Z7327,Z2196,Z2196⟩,(R u64 Z3270 64),(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4972 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1438 96),Z6121,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2432,Z7789,Z2432,Z2432⟩,Z3719⟩,⟨⟨(R u14 Z452 14),Z5081,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1815,Z6835,Z1815,Z1815⟩,(R Z2716 u114 114),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z882,Z5354,Z882,Z882⟩,⟨Z2011,Z7141,Z2011,Z2011⟩,(R (R u57 Z2929 57) u59 59),Z4242⟩,⟨⟨Z1137,Z5571,Z1137,Z1137⟩,⟨Z2254,Z7383,Z2254,Z2254⟩,Z3373,(R Z4650 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4909 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 Z1195 56),Z5701,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2320,Z7455,Z2320,Z2320⟩,Z3531⟩,⟨⟨(R u14 Z248 14),(R (R Z5009 u15 15) u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u94 Z1544 94),Z6742,(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2472,Z3783⟩,⟨⟨(R u4 Z560 4),Z5137,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1863 68),Z6964,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u56 (R u53 Z2754 53) 56),(R (R Z4094 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),(R Z5421 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2058,Z7199,Z2058,Z2058⟩,(R u123 (R u121 Z3041 121) 123),Z4322⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4936 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1313 u30 30),(R Z5766 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u14 Z2358 14),Z7484,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3582⟩,⟨⟨(R u4 Z335 4),(R (R Z5028 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1605 u79 79),Z6773,(R Z1605 u79 79),(R Z1605 u79 79)⟩,(R Z2504 u128 128),Z3833⟩,⟨⟨(R u14 Z609 14),Z5196,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1945,Z7063,Z1945,Z1945⟩,(R u56 (R u53 Z2808 53) 56),Z4125⟩,⟨⟨Z1023,(R (R Z5467 u106 106) u114 114),Z1023,Z1023⟩,⟨Z2140,Z7295,Z2140,Z2140⟩,(R u94 Z3204 94),Z4414⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4958 u15 15) u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1394,(R Z5827 u114 114),Z1394,Z1394⟩,⟨Z2402,Z7663,Z2402,Z2402⟩,Z3671⟩,⟨⟨(R u68 Z373 68),(R (R Z5049 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1724,Z6802,Z1724,Z1724⟩,(R u123 Z2648 123),Z3878⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5319,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1975,Z7091,Z1975,Z1975⟩,(R u56 Z2869 56),(R Z4167 u114 114)⟩,⟨⟨(R Z1101 u30 30),(R Z5536 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2210 u59 59),Z7339,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u64 (R u56 Z3281 56) 64),(R (R Z4565 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4977 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1469 u30 30),Z6157,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2439,Z7818,Z2439,Z2439⟩,Z3730⟩,⟨⟨(R Z490 u106 106),(R Z5092 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u4 Z1825 4),Z6865,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2724 53),(R (R Z4064 u15 15) u79 79)⟩,⟨⟨(R Z915 u114 114),Z5362,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2018,Z7158,Z2018,Z2018⟩,(R u57 Z2950 57),Z4257⟩,⟨⟨Z1158,Z5662,Z1158,Z1158⟩,⟨Z2268,Z7389,Z2268,Z2268⟩,Z3428,(R Z4674 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1216 96),Z5730,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2336,Z7462,Z2336,Z2336⟩,Z3546⟩,⟨⟨Z277,(R (R (R Z5013 u15 15) u79 79) u106 106),Z277,Z277⟩,⟨Z1566,Z6746,Z1566,Z1566⟩,Z2482,Z3789⟩,⟨⟨(R u4 Z566 4),(R Z5150 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u53 Z1885 53),Z7028,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2758 53),(R (R Z4101 u15 15) u79 79)⟩,⟨⟨(R u4 Z986 4),Z5430,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2071,Z7235,Z2071,Z2071⟩,(R u64 Z3070 64),Z4358⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4941 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5774 u106 106) u114 114),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u14 Z2364 14),Z7535,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3589⟩,⟨⟨(R u4 Z345 4),(R (R Z5033 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6777,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3840⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5228,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1950,Z7069,Z1950,Z1950⟩,(R u53 Z2818 53),Z4134⟩,⟨⟨(R u53 Z1043 53),Z5481,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2157,Z7302,Z2157,Z2157⟩,(R Z3237 u59 59),Z4481⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4963 u15 15) u79 79),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1419 u32 32),(R Z5838 u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2412,Z7699,Z2412,Z2412⟩,Z3682⟩,⟨⟨Z387,(R (R Z5056 u15 15) u79 79),Z387,Z387⟩,⟨(R (R Z1763 u106 106) u114 114),Z6814,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,(R u56 Z2667 56),Z3884⟩,⟨⟨(R u96 Z803 96),Z5328,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1984,Z7105,Z1984,Z1984⟩,(R u56 Z2878 56),Z4186⟩,⟨⟨(R u94 Z1116 94),(R (R Z5545 u106 106) u114 114),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2222,Z7349,Z2222,Z2222⟩,Z3337,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4993 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1473,Z6716,Z1473,Z1473⟩,⟨(R Z2450 u79 79),Z7827,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3737⟩,⟨⟨(R Z515 u15 15),(R Z5105 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1833 4),Z6874,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2731 53),(R (R Z4074 u15 15) u79 79)⟩,⟨⟨Z938,(R Z5375 u106 106),Z938,Z938⟩,⟨Z2024,Z7164,Z2024,Z2024⟩,(R u57 Z2954 57),(R Z4274 u106 106)⟩,⟨⟨Z1167,(R Z5670 u106 106),Z1167,Z1167⟩,⟨Z2287,Z7405,Z2287,Z2287⟩,Z3458,(R Z4690 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4721,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1176,Z5679,Z1176,Z1176⟩,⟨Z2293,Z7428,Z2293,Z2293⟩,Z3491⟩,⟨⟨(R u65 Z212 65),(R (R Z4999 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6733,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u64 Z2460 64),Z7843,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3757⟩,⟨⟨(R Z544 u79 79),Z5127,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u68 Z1851 68),Z6910,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2740 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨Z964,Z5396,Z964,Z964⟩,⟨Z2030,Z7181,Z2030,Z2030⟩,(R u123 (R u121 Z3028 121) 123),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4923 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R Z5753 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7474,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3568⟩,⟨⟨Z317,(R (R (R Z5019 u15 15) u79 79) u106 106),Z317,Z317⟩,⟨(R u96 Z1581 96),Z6764,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2491,Z3805⟩,⟨⟨(R u68 Z586 68),Z5162,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u117 Z1913 117),Z7050,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2763 53),(R (R Z4112 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z5449,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2082 u120 120),Z7270,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3104 u122 122) u128 128),(R Z4381 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4950 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1355,Z5794,Z1355,Z1355⟩,⟨Z2376,Z7582,Z2376,Z2376⟩,Z3596⟩,⟨⟨(R u4 Z353 4),(R (R Z5040 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u1 Z1672 1),Z6785,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2585,Z3866⟩,⟨⟨(R u14 Z657 14),(R (R Z5271 u106 106) u114 114),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1963,Z7077,Z1963,Z1963⟩,(R u117 Z2844 117),(R Z4151 u106 106)⟩,⟨⟨(R u117 Z1065 117),Z5493,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2162,Z7317,Z2162,Z2162⟩,(R u64 (R u56 Z3266 56) 64),Z4510⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1427 96),Z5867,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2428,Z7783,Z2428,Z2428⟩,Z3710⟩,⟨⟨(R u65 Z424 65),(R Z5078 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1790,Z6827,Z1790,Z1790⟩,(R (R Z2713 u114 114) u120 120),(R (R Z4050 u15 15) u79 79)⟩,⟨⟨(R u65 Z843 65),(R Z5334 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2007,Z7123,Z2007,Z2007⟩,(R u57 Z2926 57),Z4222⟩,⟨⟨Z1129,(R Z5560 u114 114),Z1129,Z1129⟩,⟨Z2245,Z7373,Z2245,Z2245⟩,Z3355,(R Z4628 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4905 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z5692,Z1181,Z1181⟩,⟨Z2316,Z7439,Z2316,Z2316⟩,Z3505⟩,⟨⟨Z228,(R (R Z5003 u15 15) u79 79),Z228,Z228⟩,⟨(R u96 (R u94 Z1537 94) 96),Z6737,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,(R u64 Z2468 64),Z3778⟩,⟨⟨(R u4 Z554 4),Z5133,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1859 68),Z6928,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2751 117),(R (R Z4088 u15 15) u79 79)⟩,⟨⟨Z969,Z5416,Z969,Z969⟩,⟨(R u56 Z2040 56),Z7195,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u123 (R u121 Z3038 121) 123),Z4309⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4930 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1302,(R Z5761 u106 106),Z1302,Z1302⟩,⟨Z2354,Z7480,Z2354,Z2354⟩,Z3575⟩,⟨⟨Z330,(R (R (R Z5023 u15 15) u79 79) u114 114),Z330,Z330⟩,⟨(R u96 Z1588 96),Z6768,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R Z2501 u128 128),Z3823⟩,⟨⟨(R u68 Z592 68),Z5177,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1937,Z7057,Z1937,Z1937⟩,(R (R Z2805 u114 114) u120 120),(R (R Z4118 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z5464 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2093 57),Z7284,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4397 u114 114)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4955 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1367 u59 59),(R Z5817 u114 114),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7641,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3645⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1698 65),Z6790,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2639 u59 59),Z3875⟩,⟨⟨(R u14 Z665 14),Z5315,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1971,Z7083,Z1971,Z1971⟩,(R u117 Z2848 117),Z4162⟩,⟨⟨Z1088,Z5525,Z1088,Z1088⟩,⟨Z2198,Z7328,Z2198,Z2198⟩,(R u64 (R u56 Z3272 56) 64),(R Z4557 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1439 96),Z6133,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2433,Z7801,Z2433,Z2433⟩,Z3722⟩,⟨⟨(R u14 Z459 14),Z5087,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1816,Z6850,Z1816,Z1816⟩,(R Z2717 u120 120),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨Z885,Z5355,Z885,Z885⟩,⟨Z2012,Z7148,Z2012,Z2012⟩,(R u57 Z2947 57),Z4246⟩,⟨⟨Z1152,(R Z5576 u114 114),Z1152,Z1152⟩,⟨Z2256,Z7384,Z2256,Z2256⟩,Z3385,(R Z4652 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1203 u32 32),Z5707,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2321,Z7456,Z2321,Z2321⟩,Z3533⟩,⟨⟨Z251,(R (R Z5010 u15 15) u79 79),Z251,Z251⟩,⟨(R u94 (R Z1551 u78 78) 94),Z6743,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,(R u64 Z2473 64),Z3784⟩,⟨⟨(R u4 Z561 4),Z5147,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1864 68),Z7017,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u56 (R u53 Z2755 53) 56),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),Z5423,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2061,Z7212,Z2061,Z2061⟩,Z3052,Z4338⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4937 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1314 u30 30),(R Z5767 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2359,Z7486,Z2359,Z2359⟩,Z3583⟩,⟨⟨(R u4 Z339 4),(R (R Z5029 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6774,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R Z2505 u128 128),Z3835⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5210,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1946,Z7064,Z1946,Z1946⟩,(R u56 (R u53 Z2809 53) 56),Z4126⟩,⟨⟨(R u53 Z1027 53),(R Z5468 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2149,Z7296,Z2149,Z2149⟩,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4418⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4959 u15 15) u79 79),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1398,Z5831,Z1398,Z1398⟩,⟨Z2404,Z7674,Z2404,Z2404⟩,Z3674⟩,⟨⟨(R u68 Z377 68),(R (R Z5050 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1729,Z6804,Z1729,Z1729⟩,Z2649,Z3881⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5320,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1976,Z7093,Z1976,Z1976⟩,(R u56 Z2871 56),Z4170⟩,⟨⟨(R u94 Z1104 94),Z5539,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2213 u59 59),Z7340,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3317,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4978 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1470 u30 30),Z6269,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z7819,Z2441,Z2441⟩,Z3732⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5099,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z1827 4),Z6869,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2725 53),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R Z916 u114 114),Z5372,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2021,Z7159,Z2021,Z2021⟩,(R u57 Z2951 57),Z4258⟩,⟨⟨Z1161,(R Z5663 u106 106),Z1161,Z1161⟩,⟨Z2273,Z7392,Z2273,Z2273⟩,Z3430,(R Z4682 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4918 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1219 96),Z5731,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7463,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3547⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5014 u15 15) u79 79) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1568,Z6749,Z1568,Z1568⟩,Z2484,Z3791⟩,⟨⟨(R u68 Z574 68),(R Z5154 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u117 Z1900 117),Z7031,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2759 53),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),(R Z5444 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2077 u120 120),Z7242,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 Z3071 64),Z4362⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1341,(R Z5786 u106 106),Z1341,Z1341⟩,⟨Z2365,Z7544,Z2365,Z2365⟩,Z3591⟩,⟨⟨(R u4 Z346 4),(R (R Z5034 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z6780,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2576,Z3841⟩,⟨⟨(R Z651 u79 79),Z5257,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1954,Z7070,Z1954,Z1954⟩,(R u53 Z2819 53),Z4141⟩,⟨⟨(R u117 Z1053 117),Z5483,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2158,Z7303,Z2158,Z2158⟩,(R u123 Z3256 123),(R Z4489 u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4964 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1420 u32 32),(R Z5842 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,Z7718,Z2413,Z2413⟩,Z3684⟩,⟨⟨(R u1 Z389 1),Z5061,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6816,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,Z2668,Z3885⟩,⟨⟨(R u96 Z804 96),(R Z5330 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1986,Z7110,Z1986,Z1986⟩,(R u64 (R u56 Z2879 56) 64),Z4190⟩,⟨⟨(R u94 Z1117 94),(R Z5548 u106 106),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R u123 Z2223 123),Z7350,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3339,Z4589⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4994 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u94 Z1476 94),Z6718,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2452 u79 79),Z7833,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3738⟩,⟨⟨Z517,Z5106,Z517,Z517⟩,⟨(R u4 Z1836 4),Z6878,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2732 53),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨Z940,(R (R Z5376 u106 106) u114 114),Z940,Z940⟩,⟨Z2025,Z7165,Z2025,Z2025⟩,(R u57 Z2955 57),Z4278⟩,⟨⟨Z1169,(R Z5671 u106 106),Z1169,Z1169⟩,⟨(R Z2289 u106 106),Z7406,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3469,(R Z4692 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19397 ok19397)
