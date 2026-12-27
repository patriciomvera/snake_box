import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36645 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375405) (lf 7010456384819777716246) (lf 155653)) (node (lf 95119098552483) (lf 1026938371710943318) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 14362001486) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 1022435873675477028) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646745) (lf 3424599) (lf 7969714100451206758426) (lf 1646745)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9298194953222417596492) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 124809468690524) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 3408255) (lf 891800694129475616) (lf 1812127763)) (node (lf 33538930286629) (lf 7527091336166825705524) (lf 33538930286629) (lf 33538930286629)) (node (lf 117112149942421) (lf 9150621006130030886998) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 7231799294908138962958) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 13691297868) (lf 8191327247407931654200) (lf 12550627475)) (node (lf 136901614280873) (lf 139650191573046) (lf 136901614280873) (lf 136901614280873)) (node (lf 1126021967331803290) (lf 78071970103310) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 69826975227999) (lf 891790797719519246) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1335431) (lf 3522869) (lf 7305649325995941199894) (lf 1335431)) (node (lf 56628540203047) (lf 1135032459483644004) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 119861129461846) (lf 125908377182403) (lf 125908377182403)) (node (lf 893003) (lf 1022424879364341808) (lf 893003) (lf 893003))) (node (node (lf 11476885643) (lf 3195229) (lf 855768598575562778) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 1035927976698888238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104534087) (lf 1144031961552699470) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584161841) (lf 666609717644263436) (lf 7584161841) (lf 7584161841))) (node (node (lf 10182981044251920580612) (lf 963864887317676076) (lf 828752498369429540) (lf 10182981044251920580612)) (node (lf 101716973625493) (lf 131953475846196) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 9150621013826612281444) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 6493974567954688507918) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684796045) (lf 15301910628) (lf 882809986743828542) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 8486529194683838267446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 1022424877485293588) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 693635712649740308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3522875) (lf 828744800982728726) (lf 1613957)) (node (lf 3825541159) (lf 98967589650476) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 138553766936676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056431) (lf 138001058168888) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3260777) (lf 747685506053357600) (lf 1171471)) (node (lf 62125695688749) (lf 16643981358) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1144052852273938510) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 6936714439023520940044) (lf 2056437) (lf 2056437))) (node (node (lf 963853893275631750) (lf 119855827861550) (lf 7231952430489609371686) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 9371909858729212428340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 15234719848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 738668411193950222) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375858209) (lf 16912539772) (lf 122052770775132) (lf 6375858209)) (node (lf 1423205656064065580) (lf 9150503897146556252218) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3195149) (lf 6789194534027151147028) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3440973) (lf 8191237156723686408214) (lf 598041)) (node (lf 3154485291) (lf 126455380754476) (lf 3154485291) (lf 3154485291)) (node (lf 1646791) (lf 7896161338824648720460) (lf 1646791) (lf 1646791)) (node (lf 8389501005) (lf 1022435875420307518) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 3506547) (lf 846764697050382368) (lf 3288604689)) (node (lf 3691405331) (lf 1035945568885194798) (lf 3691405331) (lf 3691405331)) (node (lf 51133264076883) (lf 9298194957620464107604) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131109) (lf 891789699013197836) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 1116991672560844852) (lf 96764003319856) (lf 10805780631)) (node (lf 7010591510958326464662) (lf 837769591484006454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 124803965845516) (lf 16711885013) (lf 16711885013)) (node (lf 2056379) (lf 828740402936217614) (lf 2056379) (lf 2056379))) (node (node (lf 1319065) (lf 117656804573262) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 9298239979323086733370) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 846764697520144416) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490079) (lf 8191210134026410508308) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 8191048005539336503318) (lf 155659)) (node (lf 125905692565667) (lf 1135024762902249558) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 16107044942) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1022413883576811558) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1006739467) (lf 3178841) (lf 7010555466210603302938) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 819754091852234798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 9372026965513663807564) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 5682236762817187397644) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 3539327) (lf 87967910297632) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 9371765743541136310324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9372026971011221946454) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 8191029986742780477454) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 1105998) (lf 855787289467928636) (lf 14698373275)) (node (lf 1116994424628740248) (lf 981884780365332534) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725718605909) (lf 124804100063246) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204310257855) (lf 999877188910809102) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3506487) (lf 7010510428015306260502) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1117019160485757030) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7822338331541218279556) (lf 136353804124246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909387) (lf 124806381666352) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3375461) (lf 999883785980575770) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 102259816349742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 1135026961187029070) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507124990128) (lf 7969669056758351577100) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295408787) (lf 1116987274648551468) (lf 846766896073637924) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 918833285265195060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 9298276031209849946212) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 7231844330904412749838) (lf 17114783959) (lf 17114783959))) (node (node (lf 103364831690892) (lf 15436144742) (lf 972881980096708670) (lf 103364831690892)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 1022439171136667668) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 7231844334202947633172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3547567) (lf 7305757412386998288406) (lf 319495)) (node (lf 7046766629) (lf 9371756731943835041836) (lf 7046766629) (lf 7046766629)) (node (lf 1035937878814244998) (lf 138553901154406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859755) (lf 891816086956720188) (lf 1859755) (lf 1859755))) (node (node (lf 5301985295) (lf 3391851) (lf 7969786161343779700768) (lf 5301985295)) (node (lf 132503030833321) (lf 1117004865827602478) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586579) (lf 9298122900026426048596) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 7969786150348663422988) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 138547525812270) (lf 7969849215037097885734) (lf 1253401)) (node (lf 105015777091763) (lf 8855464075059188760628) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691760790363645214744) (lf 1022401787203895308) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 136905708437688) (lf 747675609643401230) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228079631) (lf 17046757502) (lf 4228079631) (lf 4228079631)) (node (lf 12685107373) (lf 1080966172667134010) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 124804636934166) (lf 1892579) (lf 1892579)) (node (lf 3326221) (lf 8191147083631627206676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3408207) (lf 972859989058846742) (lf 1187975)) (node (lf 3959808043) (lf 139649520484396) (lf 3959808043) (lf 3959808043)) (node (lf 1777865) (lf 9298113888429124780108) (lf 1777865) (lf 1777865)) (node (lf 16980517101) (lf 1022425980218163268) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187983) (lf 3449251) (lf 7969849211738563002400) (lf 1187983)) (node (lf 12148170899) (lf 1035947767908483118) (lf 12148170899) (lf 12148170899)) (node (lf 64327672078421) (lf 9372026969911710318676) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389566549) (lf 5682263785514463297550) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 12214919222) (lf 846777891995222072) (lf 12416393365)) (node (lf 9076653869361651826838) (lf 9297996782744185028662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150562459341049888920) (lf 1022401787338113038) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8389501021) (lf 7969840194643703595022) (lf 8389501021) (lf 8389501021))) (node (node (lf 87650737709102135901454371) (lf 138547525812302) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341871) (lf 9372080998813587701818) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1022425977802244128) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 7969885233938512265236) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3522863) (lf 7010483406417541988374) (lf 548899)) (node (lf 125906229469349) (lf 1035947770123173978) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 117661971955796) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 1130507971215212582) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812062219) (lf 3293529) (lf 8191183115727181119514) (lf 1812062219)) (node (lf 103915460059277) (lf 1080962874132037678) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285601153036) (lf 981901273039798350) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 6936615359831718608908) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 810742499852582956) (lf 7010510435711887654948) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 9371783757939645825076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 9150621008329054142554) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 6789095451536813932558) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797005) (lf 14228185172) (lf 7969885255928744820796) (lf 10805797005)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 1567320846287667276) (lf 1022407285298987028) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 1148555360443547838) (lf 5903633724897170210836) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7969786155846221561878) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 1144052852273938437) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670172896167501956) (lf 126458467762266) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 614443) (lf 855785090914435128) (lf 614443) (lf 614443))) (node (node (lf 9731940491) (lf 3506533) (lf 6936714450018637217824) (lf 9731940491)) (node (lf 34637904994319) (lf 13690830894) (lf 34637904994319) (lf 34637904994319)) (node (lf 1974477) (lf 1135032458745249870) (lf 1974477) (lf 1974477)) (node (lf 974947) (lf 693631314603229196) (lf 974947) (lf 974947))) (node (node (lf 7822230218758660702340) (lf 1089582) (lf 972867685640241188) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 981883680853704756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 9298276032309361573990) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 8191075022739054264334) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214813711) (lf 16107233392) (lf 972885278631592004) (lf 2214813711)) (node (lf 9224218816401005428890) (lf 119859250413626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139652943790294) (lf 1022405086409916438) (lf 139652943790294) (lf 139652943790294)) (node (lf 3383707) (lf 720657311219318804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3342661) (lf 7231979443291280621590) (lf 1368199)) (node (lf 11342766245) (lf 7822257251347178405932) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1022435875286089788) (lf 1941613) (lf 1941613))) (node (node (lf 9664848006) (lf 3539307) (lf 6936804522011184791584) (lf 9664848006)) (node (lf 1080961228892078224) (lf 126450682937390) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14295916691) (lf 9298140914424935563348) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 828739304229896204) (lf 2056419) (lf 2056419))) (node (node (lf 5972893719) (lf 12080685108) (lf 8191183127821809025072) (lf 5972893719)) (node (lf 135802505339063) (lf 8855473082258443518004) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384981) (lf 1022413881831981068) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 7969786151448175050766) (lf 2056315) (lf 2056315))) (node (node (lf 6375530511) (lf 1035940073541779532) (lf 6375530511) (lf 6375530511)) (node (lf 16980091053) (lf 9150539925943575281722) (lf 16980091053) (lf 16980091053)) (node (lf 59930430971941) (lf 1022424877887946778) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227925) (lf 7969822183543728963604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3539279) (lf 82470352158742) (lf 1187973)) (node (lf 11611234467) (lf 963864884029276204) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 8486484170782192386124) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 124807723941956) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879587985) (lf 3391869) (lf 7305793446681575456800) (lf 11879587985)) (node (lf 12550824099) (lf 1080990361923141678) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 8855419057754612645974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 666610816350584846) (lf 7852433461) (lf 7852433461))) (node (node (lf 14564139161) (lf 1035927978913873974) (lf 855785091249979448) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 116560447045686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 792711606386950158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 7305766415188206534670) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476983971) (lf 1026937272333533268) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044470) (lf 119860458373196) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563847118798918) (lf 124805308022816) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 972858890352525332) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 720658409925640214) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1035953267681312868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 131955623329876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 124805710577702) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624254603) (lf 3440987) (lf 7305766421785276301338) (lf 13624254603)) (node (lf 103915728511117) (lf 918834384642424878) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480325) (lf 1035945568885194830) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 8190993956846249820172) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 11543830572) (lf 792723700545093668) (lf 1220629)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 9372026973210245202010) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 7305604285601620901902) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684845197) (lf 14630469637) (lf 972880880585080892) (lf 12684845197)) (node (lf 94905178124558541550665770) (lf 9298122883533751631926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087639) (lf 846758100450377748) (lf 6376087639) (lf 6376087639)) (node (lf 8523849841) (lf 675621314140225556) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 565253) (lf 3391803) (lf 7010591492808599076886) (lf 565253)) (node (lf 1035927981061849222) (lf 810742494416715820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 139652607492186) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056429) (lf 101161714286648) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 3457383) (lf 6494001599448057430048) (lf 11611021453)) (node (lf 91277957943850287122169870) (lf 14630469678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955087179920) (lf 1135039055815114830) (lf 131955087179920) (lf 131955087179920)) (node (lf 811059) (lf 7969714092754625363980) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 116557158711342) (lf 7231916401692590342182) (lf 84023517546404981246148614)) (node (lf 65425170178103) (lf 8412670159695316156468) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571270) (lf 9372081028500401651824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121032793) (lf 6936714440123032567822) (lf 8121032793) (lf 8121032793))) (node (node (lf 4228128791) (lf 16644104312) (lf 999907975236386886) (lf 4228128791)) (node (lf 68723570860085) (lf 136351925076026) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777825) (lf 846759199962005526) (lf 1777825) (lf 1777825)) (node (lf 3260681) (lf 738671709728833556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3260743) (lf 8191210135125922136086) (lf 204817)) (node (lf 12416524453) (lf 116559775957036) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1035940071326990412) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 124807187071036) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731791) (lf 3359091) (lf 8191183119025716002848) (lf 2214731791)) (node (lf 1466419) (lf 139646433083438) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 9298185950421209350228) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 8191210129628363997196) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 963869285229969460) (lf 855780692398161968) (lf 3825475609)) (node (lf 100617327796375) (lf 9372026952319524274228) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 1022425976460066828) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 6936804512115580141582) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613844508686) (lf 1135019265344110668) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228341815) (lf 9371909862027747311674) (lf 4228341815) (lf 4228341815)) (node (lf 107598382910851810972958756) (lf 1022407286104293408) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211543) (lf 846758100785922068) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253521) (lf 3473749) (lf 6936696432321592819738) (lf 1253521)) (node (lf 12550758539) (lf 9150539918246993887276) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 124807858159686) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 3506557) (lf 882793494874718240) (lf 1543675923)) (node (lf 31339638579221) (lf 1135043453861691438) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 8486529212276024311894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712114357) (lf 6493929531958414721038) (lf 16712114357) (lf 16712114357))) (node (node (lf 3959644171) (lf 12483338298) (lf 7969885253729721565240) (lf 3959644171)) (node (lf 101717107974297) (lf 126456051843126) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066907) (lf 855762001170251790) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105000063164) (lf 855762001505796110) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 88253503491431971867082756) (lf 1117009264881107028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 136353133035596) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 1022420480512458788) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211559) (lf 5903651740395191353366) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 7231817313704694988822) (lf 548869)) (node (lf 99517145063587) (lf 1026938371845161046) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 14630469710) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 124805576359972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646761) (lf 3473751) (lf 720660608948895770) (lf 1646761)) (node (lf 33538393350157) (lf 8855473077860397006892) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688581) (lf 9371981929517390020684) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 15234564188) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570224147) (lf 3441023) (lf 972865486616985632) (lf 5570224147)) (node (lf 33538930286613) (lf 819754093462863924) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 9298194958719975735382) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547829) (lf 7305586271203111387150) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111123) (lf 13691314252) (lf 999900278654992440) (lf 14698111123)) (node (lf 136901614280857) (lf 8486421108292781178934) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126020317460381850) (lf 124804099964942) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457101795695841518534718) (lf 8191246159524894654478) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597575) (lf 3408183) (lf 8191093041535610290198) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1144039658604183652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 125358687682646) (lf 117111747322053) (lf 117111747322053)) (node (lf 892971) (lf 1022425978875985968) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 3342685) (lf 8191237158922709663770) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 1116992771199516718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 1035947767908483150) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 5903633720499123699724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981059645083369476) (lf 981879285827190828) (lf 7010609514903689986084) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 136351522422836) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 9298194966416557129828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 6789122473134578204686) (lf 16712130775) (lf 16712130775))) (node (node (lf 846764701211852940) (lf 15301927012) (lf 8191237178713918963774) (lf 846764701211852940)) (node (lf 105016045559963) (lf 9298185933928534933558) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376054863) (lf 1022425976996937748) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 693635713455046676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3244349) (lf 8191183113528157863958) (lf 1105927)) (node (lf 7046766631) (lf 7527082324569524437036) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 139653278580836) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 855787289937690684) (lf 1958091) (lf 1958091))) (node (node (lf 3154255887) (lf 3309929) (lf 6789194540624220913696) (lf 3154255887)) (node (lf 62125695672337) (lf 16912449582) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151171) (lf 8043744303011894837332) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 738667311682322444) (lf 2007267) (lf 2007267))) (node (node (lf 7896026202252887867526) (lf 126452897726510) (lf 828753597075750950) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 8486484157588052852788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1022395190134030348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 6494001589552452780046) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127759) (lf 17046683653) (lf 1812127759) (lf 1812127759)) (node (lf 103916399665325) (lf 9298077849736501100602) (lf 103916399665325) (lf 103916399665325)) (node (lf 811075) (lf 1022435872735952918) (lf 811075) (lf 811075)) (node (lf 3244301) (lf 7305703368091958116372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3457357) (lf 7969885235038023893014) (lf 598057)) (node (lf 3959791659) (lf 131952938975276) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 8412670172889455689804) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 104460249169982) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 3539315) (lf 8191201133424225517600) (lf 9731956877)) (node (lf 12282405043) (lf 1080981565829988398) (lf 12282405043) (lf 12282405043)) (node (lf 51132995625029) (lf 9371981933915436531796) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 972854491500707852) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393367) (lf 1144013270325116980) (lf 7010609525898806263864) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 7896044233139708969014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 1022398488803180558) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 8191183109130111352846) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 119855827861582) (lf 1319057) (lf 1319057)) (node (lf 4228309039) (lf 9372026955618059157562) (lf 4228309039) (lf 4228309039)) (node (lf 1062975421309026468) (lf 1022420480244023328) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522847) (lf 855765300040679444) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286731) (lf 3408175) (lf 6493974572352735019030) (lf 286731)) (node (lf 125906229436579) (lf 1144031962157006934) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412128323) (lf 16643981390) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454227529) (lf 1022418281623388198) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812045835) (lf 3211609) (lf 792718202986954778) (lf 1812045835)) (node (lf 97318390292645) (lf 12080021550) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468941) (lf 9298276018015710412876) (lf 59929625468941) (lf 59929625468941)) (node (lf 8523735119) (lf 5903597691702104670220) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 3211649) (lf 999887085186564128) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 102266661453876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109380) (lf 9372062999808240975958) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 675618016410648590) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868939) (lf 14227767301) (lf 8191210156016643063868) (lf 120409073868939)) (node (lf 9150418326558640242840) (lf 1116992771199713334) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 68725718605901) (lf 1022399588717477908) (lf 68725718605901) (lf 68725718605901)) (node (lf 140203773386943) (lf 78072305647630) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3522871) (lf 747680007689912342) (lf 1335443)) (node (lf 100616656707747) (lf 1135033558995271782) (lf 100616656707747) (lf 100616656707747)) (node (lf 8412634141899923931268) (lf 138552827412566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 124806381764656) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3391845) (lf 84669375414298) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 981886979388424238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879339913230) (lf 1144034160575987790) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 958563) (lf 675616916093714444) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 1144008872278605868) (lf 8191201135623248773156) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 8412634130898297126964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 9372063007504822370404) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 7305631307199385174030) (lf 17114783927) (lf 17114783927))) (node (node (lf 103364428988556) (lf 16107044869) (lf 999903577189875774) (lf 103364428988556)) (node (lf 9224227824150620029098) (lf 12482887738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 124804502716436) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 7969714097152671875092) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3195205) (lf 7969840199041750106134) (lf 581639)) (node (lf 3825606697) (lf 100067101294636) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 139653412798566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 1022425979681292348) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723237347941498886) (lf 3441003) (lf 792721501521838112) (lf 81605370723237347941498886)) (node (lf 132503030833297) (lf 1135019264605519918) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 8486484175180238897236) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 792710506405560332) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 139647037456430) (lf 855775194840023078) (lf 1677910037)) (node (lf 101717107957911) (lf 9150611980239078457396) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048106303450790821912) (lf 1022405085738827788) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521802424) (lf 8191102044336818536462) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6375563279) (lf 112159246368844) (lf 6375563279) (lf 6375563279)) (node (lf 16980091067) (lf 1116994970222968890) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1022405086678351898) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 792714905257377812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253511) (lf 3440975) (lf 8191327228716233981974) (lf 1253511)) (node (lf 3154468875) (lf 8043699245025388494892) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 1022435875822960708) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 3187075) (lf 855771896305139744) (lf 10805715085)) (node (lf 12550856883) (lf 1080983764853276718) (lf 12550856883) (lf 12550856883)) (node (lf 51133264076821) (lf 9298276022413756923988) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 5903624714399380570126) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 918834388602028086) (lf 7969849224932702535736) (lf 14563877013)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1022405085873045518) (lf 1794139) (lf 1794139)) (node (lf 8389500989) (lf 846754801445732366) (lf 8389500989) (lf 8389500989))) (node (node (lf 11208532131) (lf 139647037456462) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 13690847308) (lf 140200551866551) (lf 140200551866551)) (node (lf 65427989127207) (lf 1022435873407041568) (lf 65427989127207) (lf 65427989127207)) (node (lf 3359011) (lf 891794096254402580) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 7231844335302459260950) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1135026961791287386) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 119860995244116) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807456308923179341512744) (lf 1022424878693253158) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3342681) (lf 828747000811290650) (lf 9597722763)) (node (lf 103915728511141) (lf 1135006070465789998) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 1080980466318344270) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 7010402336126691033100) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 810742499986800684) (lf 7231871364596804927524) (lf 12013756563)) (node (lf 101716973740197) (lf 112162266251316) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 9298194960918998990938) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800679) (lf 6936669404126758780942) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894363) (lf 14362001413) (lf 8191246184813662093372) (lf 12684894363)) (node (lf 34638710399003) (lf 8043744286519220420662) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 1022408384810631188) (lf 1826911) (lf 1826911)) (node (lf 1148555359906676926) (lf 6493929535256949604372) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 106501) (lf 3309881) (lf 792716003963699222) (lf 106501)) (node (lf 1035920284480454790) (lf 1144052852743716988) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 1022424879901212728) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11610988683) (lf 3539301) (lf 738678305993293856) (lf 11610988683)) (node (lf 34637770711055) (lf 639022) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679505) (lf 1080990361923141710) (lf 1679505) (lf 1679505)) (node (lf 974899) (lf 6051252709085342334988) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1105966) (lf 999889283538714660) (lf 1237015)) (node (lf 1499191) (lf 1080962874132250676) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 9372063008604333998182) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 720654012684435470) (lf 2039929) (lf 2039929))) (node (node (lf 4228128795) (lf 16643981317) (lf 999906875724759108) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 125356808634426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827033) (lf 1022407285433204758) (lf 1827033) (lf 1827033)) (node (lf 3178761) (lf 6493992585651732906004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3162439) (lf 7305766419586253045782) (lf 1630343)) (node (lf 11879653543) (lf 7896044227642150830124) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 138555109113976) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 103360737542204) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597698182) (lf 3285391) (lf 7010591498306157215776) (lf 9597698182)) (node (lf 131953275011216) (lf 131948912164910) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698602707) (lf 8486529211176512684116) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 846753701934104588) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 12080701492) (lf 828759095439196208) (lf 2214797333)) (node (lf 101717107859607) (lf 9150620987438333214772) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 1022418279878557708) (lf 136903762043093) (lf 136903762043093)) (node (lf 1024123) (lf 792711605917188110) (lf 1024123) (lf 1024123))) (node (node (lf 6375858199) (lf 1117004866700378188) (lf 6375858199) (lf 6375858199)) (node (lf 1135011022429913260) (lf 8855401027962940342330) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139018789) (lf 1022425977399590938) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 828743701471100948) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3375445) (lf 999881587628425238) (lf 1253509)) (node (lf 12550774955) (lf 1026915279751987244) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 9150566957436944203852) (lf 6107521035) (lf 6107521035)) (node (lf 15906676909) (lf 1022435875957178438) (lf 15906676909) (lf 15906676909))) (node (node (lf 1319057) (lf 3416479) (lf 7969876233336327274528) (lf 1319057)) (node (lf 12550824083) (lf 1135033558256893998) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 9150566962934502342742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980582645) (lf 8191020979543525720078) (lf 16980582645) (lf 16980582645))) (node (node (lf 7969822190145161576596) (lf 1135007170716205110) (lf 7969876246530466807864) (lf 7969822190145161576596)) (node (lf 11511308765289750265880) (lf 117659958689846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825608357357895706) (lf 1022413881966198798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105000128748) (lf 7969849201842958352398) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8338730055520019054755) (lf 1035944471588290644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17047216314) (lf 125358016593996) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563847118798886) (lf 1022408385884373028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 999880487445692436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8191075027137100775446) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1080989263955099748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 136353669906516) (lf 125907571876035) (lf 125907571876035)) (node (lf 909421) (lf 124805710676006) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3473755) (lf 7969849208440028119066) (lf 10403045515)) (node (lf 130304812916909) (lf 100060793061422) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 1080981565829988430) (lf 13758931085) (lf 13758931085)) (node (lf 62129856913457) (lf 639588119879991308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122323) (lf 918828891043889196) (lf 792723701350400036) (lf 46732801122323)) (node (lf 103916265447589) (lf 119858847760436) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 9298276025712291807322) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7969687072256372719630) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747853) (lf 14630821978) (lf 999902477678247996) (lf 10805747853)) (node (lf 94905178124558541550665754) (lf 9371909859828724056118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451407) (lf 1022420479438716948) (lf 69825364451407) (lf 69825364451407)) (node (lf 8523817073) (lf 8191029990041315360788) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1155205) (lf 3440955) (lf 7231952421693516349462) (lf 1155205)) (node (lf 1384489) (lf 11543101484) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 126459138850916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941707) (lf 124806918537272) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 3506535) (lf 6789149504627947126816) (lf 13758505101)) (node (lf 91277957943850287122137102) (lf 15301640238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 1144046255204073550) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 720652912367501324) (lf 679987) (lf 679987))) (node (node (lf 118209782161559) (lf 117656670355502) (lf 792724800056721446) (lf 118209782161559)) (node (lf 31339772698647) (lf 9298113875234985246772) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 9372081032898448162936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121032761) (lf 7305649321597894688782) (lf 8121032761) (lf 8121032761))) (node (node (lf 6375612439) (lf 16912449541) (lf 999917870841036888) (lf 6375612439)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (node (lf 14899937440) (lf 1022420479572934678) (lf 14899937440) (lf 14899937440)) (node (lf 3293449) (lf 6494001592850987663380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3293511) (lf 855766399552307222) (lf 335889)) (node (lf 12416589993) (lf 117659287601196) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1080976068271784012) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 138001326604348) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 3391859) (lf 828750299346173984) (lf 3288473615)) (node (lf 3691421747) (lf 1080980466318344238) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 855760901994168332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 981883683739484212) (lf 882802290162434096) (lf 5972959257)) (node (lf 105015642742935) (lf 9372080995515052818484) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 1022435872064864268) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 7010591488410552565774) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613441822734) (lf 1144026463994478597) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 69823216705591) (lf 8855419042361449857082) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 1022408385615937568) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 7231979442191768993812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384593) (lf 3490133) (lf 7010483408616565243930) (lf 1384593)) (node (lf 1417261) (lf 8043744281021662281772) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 9371972922318135263308) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 124809066020952) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 3539325) (lf 7969885240535582031904) (lf 1812111379)) (node (lf 33538661834789) (lf 1144050653250650158) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400518164) (lf 8855464093750886432854) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549861) (lf 6789077437138304417806) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107389979) (lf 12483354682) (lf 8191246182614638837816) (lf 6107389979)) (node (lf 136901614297269) (lf 131953610063926) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 1022424877082640398) (lf 122610245001371) (lf 122610245001371)) (node (lf 1139548161054703804) (lf 7969876223440722624526) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88255274414891845003001860) (lf 1135023663256404052) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 138552156323916) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 1130506871569350692) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227943) (lf 6493947550754970746902) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 7305604289999667413014) (lf 90119)) (node (lf 125905424130211) (lf 1035945571099918422) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161633475) (lf 15301640270) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 1022439172210409508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7379454317793767374980) (lf 3490135) (lf 8191075029336124031002) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 9298194935630231552044) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 124809468772446) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 3473791) (lf 972865487422292000) (lf 10134659219)) (node (lf 31339638464533) (lf 8043600170231632674868) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 9150666042126304673878) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443416757) (lf 7969669057857863204878) (lf 16443416757) (lf 16443416757))) (node (node (lf 12550627467) (lf 638981) (lf 101162049830968) (lf 12550627467)) (node (lf 833265998702641304) (lf 9298077847537477845046) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956382669815962) (lf 1022439170734014478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204310388959) (lf 972855591012335630) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3424567) (lf 738672809240461334) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1144039658738401380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 126458199326806) (lf 125908377215173) (lf 125908377215173)) (node (lf 909411) (lf 1022435874480783408) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 972862188082102298) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1135007169977434158) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879339946054) (lf 1080983764853276750) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194289) (lf 6051207673089068548108) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182981059645284720644) (lf 1035922481355735084) (lf 7305757420083579682852) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 138550545711156) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 9298240002412830916708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 6936696425724523053070) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971266199692) (lf 15435874309) (lf 891817185998585918) (lf 87971266199692)) (node (lf 103916399648923) (lf 9298276005921082507318) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523604055) (lf 1022435872601735188) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 6493974571253223391252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122887) (lf 3309885) (lf 828744801788035094) (lf 122887)) (node (lf 3288670245) (lf 7822230229749414133804) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 131956831289446) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 882808887701962812) (lf 1958059) (lf 1958059))) (node (node (lf 5301739535) (lf 3342697) (lf 7010555469509138186272) (lf 5301739535)) (node (lf 11215841098488869093392) (lf 17046683694) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151123) (lf 8412679184486756958292) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 7231871351402665394188) (lf 2007251) (lf 2007251))) (node (node (lf 963870386017198214) (lf 136348368306222) (lf 828753597881057318) (lf 963870386017198214)) (node (lf 93696104730989123407757334) (lf 9371927873127721943092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1022398488668962828) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 6789149494732342476814) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4228079639) (lf 17046741118) (lf 4228079639) (lf 4228079639)) (node (lf 12685107381) (lf 9371864826031473524794) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 124804636835862) (lf 811043) (lf 811043)) (node (lf 3260685) (lf 7969786154746709934100) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 891795195766030358) (lf 79791760605869320014184452)) (node (lf 3020251147) (lf 136350985551916) (lf 3020251147) (lf 3020251147)) (node (lf 1646789) (lf 8486457149184428113996) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 999903577525436478) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 3252619) (lf 846764697855688736) (lf 10805715087)) (node (lf 12550840499) (lf 1117010363385823278) (lf 12550840499) (lf 12550840499)) (node (lf 51132995624981) (lf 9150666041026793046100) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131061) (lf 972854492306014220) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 12214255621) (lf 7969840217733447778360) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 8043618185729653817398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 675618016075104270) (lf 16711885001) (lf 16711885001)) (node (lf 8389566557) (lf 828740403741523982) (lf 8389566557) (lf 8389566557))) (node (node (lf 1335331) (lf 126452897726542) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 9298276008120105762874) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 1022421579755667488) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211553) (lf 882786896999645204) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3440943) (lf 6789122477532624715798) (lf 286739)) (node (lf 99517413531813) (lf 1026940570734198874) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042021443) (lf 16912449614) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454227497) (lf 846767996055027750) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885787659) (lf 3227993) (lf 7010591495007622332442) (lf 2885787659)) (node (lf 103915728511147) (lf 918833285130780718) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285601153092) (lf 9372062994310682837068) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735087) (lf 6051171644292049518604) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 1105925) (lf 6789149506826970382372) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 7527109350565335220276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 972894631594852500) (lf 9372081014206750490710) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 5903651735997144842254) (lf 8121147495) (lf 8121147495))) (node (node (lf 981886983751221386) (lf 14228168788) (lf 882808887232200764) (lf 981886983751221386)) (node (lf 1116994424628641944) (lf 1135007169977630774) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718556749) (lf 1022401787740766228) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443678942) (lf 999877189581914126) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3178809) (lf 6789194535126662774806) (lf 1597587)) (node (lf 127005875314855) (lf 1144040758250029158) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 139652339056726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811083) (lf 846777891659677752) (lf 811083) (lf 811083))) (node (node (lf 9887797121270128132100) (lf 3424613) (lf 6125057710773940551712) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 1080966172666970158) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 1035953265466703950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 8191029985643268849676) (lf 958547) (lf 958547))) (node (node (lf 14295441557) (lf 98964972404782) (lf 855774095328395300) (lf 14295441557)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 9372081021903331885156) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 7969714093854136991758) (lf 16577781975) (lf 16577781975))) (node (node (lf 103364831641740) (lf 16107217008) (lf 891820484533469252) (lf 103364831641740)) (node (lf 9224227824150620029082) (lf 116560715481146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 137998642249748) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 720657310414012436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3260741) (lf 846759199492243478) (lf 1171591)) (node (lf 7046832169) (lf 102266124582956) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575462789254) (lf 136355548954736) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1663147) (lf 1130512370738184252) (lf 1663147) (lf 1663147))) (node (node (lf 79174434898054) (lf 3457387) (lf 8191147090228696973344) (lf 79174434898054)) (node (lf 97318323159184) (lf 117653516173358) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698586323) (lf 8855419056655101018196) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 792710507210866700) (lf 2023635) (lf 2023635))) (node (node (lf 2214797335) (lf 837768495663366196) (lf 972868785957175334) (lf 2214797335)) (node (lf 105015777091751) (lf 9298185932829023305780) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900403601495359512) (lf 1022407284762116108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905708208312) (lf 6936768483318561112078) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 6375858203) (lf 963882479503720524) (lf 6375858203) (lf 6375858203)) (node (lf 12685058221) (lf 1135009369000886330) (lf 12685058221) (lf 12685058221)) (node (lf 1859747) (lf 1022407285701640218) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 7010591491709087449108) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3457359) (lf 972859989864153110) (lf 1384583)) (node (lf 3959775267) (lf 9150503889449974857772) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 8486466156383682871372) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 124807723843652) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 3219847) (lf 8191210140623480274976) (lf 11879456909)) (node (lf 12282388643) (lf 1117012562409111598) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 6493920524759159963662) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 963870384875814966) (lf 855785090444673080) (lf 12416458905)) (node (lf 1515577) (lf 112162400469046) (lf 1515577) (lf 1515577)) (node (lf 52232909905995) (lf 1022407284896333838) (lf 52232909905995) (lf 52232909905995)) (node (lf 8389369917) (lf 8191201123528620867598) (lf 8389369917) (lf 8389369917))) (node (node (lf 11476967587) (lf 963886877550231636) (lf 11476967587) (lf 11476967587)) (node (lf 12819316918) (lf 116561923440716) (lf 12819316918) (lf 12819316918)) (node (lf 57731273252903) (lf 124805307924512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 891794097059708948) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 7305631311597431685142) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1135026961925505114) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 125358553464916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751456828358694338600) (lf 1022425978204897318) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403029131) (lf 3359067) (lf 7010609509406131847194) (lf 10403029131)) (node (lf 97318390243469) (lf 1144013269854748718) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 1117009263874179150) (lf 13758980293) (lf 13758980293)) (node (lf 17114718439) (lf 7969633027961332547596) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 11543085061) (lf 6936768495413189017636) (lf 14161240211)) (node (lf 101716973740181) (lf 12080234548) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070629994644) (lf 9150666044325327929434) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800663) (lf 7010456380421731205134) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094669) (lf 14362386518) (lf 972880879779774524) (lf 10403094669)) (node (lf 33539064487979) (lf 8855401025763917086774) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232909938767) (lf 1022413882368851988) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 7010438369321756573716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3326265) (lf 8191147084731138834454) (lf 172037)) (node (lf 8486322021408760414342) (lf 1144052852273938439) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687899719) (lf 136354072559706) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1022425979412856888) (lf 1958125) (lf 1958125))) (node (node (lf 13758472331) (lf 3408231) (lf 8191093047033168429088) (lf 13758472331)) (node (lf 91276186993368266130636814) (lf 14227767342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1974473) (lf 1117019159478976590) (lf 1974473) (lf 1974473)) (node (lf 1007699) (lf 6493974566855176880140) (lf 1007699) (lf 1007699))) (node (node (lf 5838659603) (lf 112159246352430) (lf 90166933553188) (lf 5838659603)) (node (lf 34638441930791) (lf 1144013269854961716) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 9372081023002843512934) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147481) (lf 6125057700878335901710) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375612443) (lf 16644087928) (lf 107759119597636) (lf 6375612443)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (node (lf 14967054497) (lf 1022408384944848918) (lf 14967054497) (lf 14967054497)) (node (lf 3211529) (lf 7231862348601457147924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204807) (lf 3211591) (lf 7969849206241004863510) (lf 204807)) (node (lf 12416524455) (lf 112161729380396) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 139654620758136) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 999902478013808700) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 3408241) (lf 7969822190140798730272) (lf 1187857)) (node (lf 131953274978448) (lf 136347495546926) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134467) (lf 8855464092651374805076) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 846753702739410956) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 98964972617780) (lf 7010609521500759752752) (lf 3825410069)) (node (lf 135802102669463) (lf 9371981916323250487348) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 846753702403866636) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040507) (lf 8191147080333092323342) (lf 1040507) (lf 1040507))) (node (node (lf 6375858191) (lf 1117004866834595916) (lf 6375858191) (lf 6375858191)) (node (lf 1564735) (lf 9150548933142830039098) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 124804905271322) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 828743702276407316) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3391829) (lf 6493974574551758274586) (lf 1384581)) (node (lf 11611234443) (lf 1080958476085739564) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 9298140910026889052236) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 124807858061382) (lf 16980484301) (lf 16980484301))) (node (node (lf 1450129) (lf 3441021) (lf 882793494069411872) (lf 1450129)) (node (lf 1482805) (lf 1135039055815114798) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9298140915524447191126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 5682272792713718054926) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1144014369970962486) (lf 882806688208945208) (lf 1269787)) (node (lf 11511308765289616048152) (lf 119858981978166) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584816600607743361050) (lf 1022418280012775438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054703804) (lf 855762000700489742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 1080980467727859796) (lf 1351717) (lf 1351717)) (node (lf 17047216310) (lf 126457528238156) (lf 17047216310) (lf 17047216310)) (node (lf 108203214782563297027211302) (lf 1022418281489170468) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 81370840530964) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 720658410730946582) (lf 1138823)) (node (lf 8412526040113757855876) (lf 1117018060839911524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117111747289283) (lf 138552693194836) (lf 117111747289283) (lf 117111747289283)) (node (lf 893027) (lf 1022418282294476848) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 3490139) (lf 855768597770256410) (lf 11476787339)) (node (lf 130304007577741) (lf 963870381587218478) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 1117010363385823310) (lf 15906480269) (lf 15906480269)) (node (lf 7584210993) (lf 6051198665889813790732) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801155093) (lf 94567060324396) (lf 6936804524210208047140) (lf 46732801155093)) (node (lf 103916265447573) (lf 125356405981236) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 9372063002007264231514) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 693632414114856974) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894357) (lf 14630838362) (lf 103361073086524) (lf 12684894357)) (node (lf 94905178124558541550600218) (lf 8486484158687564480566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087631) (lf 855765299705135124) (lf 6376087631) (lf 6376087631)) (node (lf 8389599345) (lf 675621314945531924) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1220741) (lf 3473723) (lf 7305739397988488773654) (lf 1220741)) (node (lf 2751782949) (lf 981879282806931500) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 131956697071716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 1022439173552586808) (lf 1941675) (lf 1941675))) (node (node (lf 13758734477) (lf 3178857) (lf 7010510433512864399392) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 15435874350) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 1135043453861691470) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 8191075021639542636556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782145171) (lf 117656804573230) (lf 792724800862027814) (lf 118209782145171)) (node (lf 34638307581975) (lf 9371900851529957670964) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 138001326563388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8120901689) (lf 738668410388643854) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228128783) (lf 16912523388) (lf 118754235875416) (lf 4228128783)) (node (lf 68723570810925) (lf 139650460008506) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 855766399216762902) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 7010510426915794632724) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3342663) (lf 7969876227838769135638) (lf 598033)) (node (lf 828759099802173604) (lf 119858310889516) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047159881) (lf 1117004865827618892) (lf 7047159881) (lf 7047159881)) (node (lf 7315693645) (lf 1022424880303865918) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 3424627) (lf 7010609512704666730528) (lf 2214731789)) (node (lf 3959857203) (lf 1117009263874179118) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 8855473099850629562452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7969876222341210996748) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 1026919680013271092) (lf 891809489417191472) (lf 5973155865)) (node (lf 135802505322647) (lf 102266795671606) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043081) (lf 124803965747212) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 7305739393590442262542) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1144026463994478599) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 9298140900131284402234) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 1022413883174158368) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277079) (lf 7969849205141493235732) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3359063) (lf 7231844337501482516506) (lf 1646737)) (node (lf 24741897609229) (lf 8855401020266358947884) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504331) (lf 8855473095452583051340) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1022439175700070488) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422724115) (lf 3359103) (lf 891800693324169248) (lf 3422724115)) (node (lf 33538661834773) (lf 1144052852273938478) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530437) (lf 9150611998930776129622) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549845) (lf 6936651389728249266190) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707987) (lf 1144016568860000314) (lf 891813888269008952) (lf 50031738707987)) (node (lf 136901614297257) (lf 136351656640566) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126021967331868874) (lf 1022425976594284558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2089087) (lf 882783598464761870) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 1135023663390621780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 139651667968076) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 1022424878559035428) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309863) (lf 6789095455934860443670) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 693636812161368086) (lf 155655)) (node (lf 99517413499043) (lf 1080981567373705302) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 15435874382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 124805576458276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3539287) (lf 738675008263716890) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 9372080991117006307372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688525) (lf 9298239989218691383372) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927759) (lf 5534662810227242549260) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 3506559) (lf 999887084515459104) (lf 10403094675)) (node (lf 33538661720085) (lf 8412535051706494795828) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 9298239994716249522262) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040562678857908) (lf 675618015605342222) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14698111115) (lf 1089614) (lf 999900279326097464) (lf 14698111115)) (node (lf 1116994424628740264) (lf 963870381587415094) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 51133398294605) (lf 78072305704974) (lf 51133398294605) (lf 51133398294605)) (node (lf 140204310388927) (lf 8191327224318187470862) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3473719) (lf 6789149499130388987926) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1080990363466727526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 131955757547606) (lf 125908377247941) (lf 125908377247941)) (node (lf 1007727) (lf 96763667775536) (lf 1007727) (lf 1007727))) (node (node (lf 1155085) (lf 3514795) (lf 8191327230915257237530) (lf 1155085)) (node (lf 8707709976289488486540) (lf 12482723886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 1117012562409111630) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177905) (lf 7010438364923710062604) (lf 16175177905) (lf 16175177905))) (node (node (lf 12147925139) (lf 1116987274514333740) (lf 7969840206738331500580) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 9372026978707803340900) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 7010483402019495477262) (lf 17114783975) (lf 17114783975))) (node (node (lf 103364831690900) (lf 15436128358) (lf 972881979291402302) (lf 103364831690900)) (node (lf 105015911276699) (lf 9372080996614564446262) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 124804502618132) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 7010483405318030360596) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3350935) (lf 7010609507207108591638) (lf 188423)) (node (lf 3825541157) (lf 8043591158634331406380) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 136354877866086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859787) (lf 1022424880169648188) (lf 1859787) (lf 1859787))) (node (node (lf 5301723147) (lf 3359083) (lf 7305703374689027883040) (lf 5301723147)) (node (lf 11216124826914660876304) (lf 1080976068271767598) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 8855401042256591503444) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 747674510937079820) (lf 2007219) (lf 2007219))) (node (node (lf 963870385950048390) (lf 136348502523950) (lf 7231979452087373643814) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 8486529193584326639668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 1022399588180606988) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 7010510423617259749390) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375563287) (lf 17046683655) (lf 6375563287) (lf 6375563287)) (node (lf 139100906021045) (lf 1026922976333381690) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 1022439171270885398) (lf 1876195) (lf 1876195)) (node (lf 3293453) (lf 792714904452071444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1106053) (lf 3359055) (lf 8191246163922941165590) (lf 1106053)) (node (lf 3154468899) (lf 138550008840236) (lf 3154468899) (lf 3154468899)) (node (lf 14564270277) (lf 9150539935839179931724) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 124807321288766) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 3375481) (lf 7231979448788838760480) (lf 11879456911)) (node (lf 12148170915) (lf 1135024762163740718) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076869) (lf 9298239993616737894484) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566565) (lf 5534689832924518449166) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 12214902838) (lf 846777891189915704) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 9150422830154240180278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 1022399588314824718) (lf 16711884953) (lf 16711884953)) (node (lf 8389566525) (lf 7010609502809062080526) (lf 8389566525) (lf 8389566525))) (node (node (lf 2617548835) (lf 138547391594574) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 9372062984415078187066) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 1022424878290599968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 882786897804951572) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3457327) (lf 6936696430122569564182) (lf 548883)) (node (lf 125905692598437) (lf 1026940570868416602) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 17046683726) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 1130506871703568422) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033271307) (lf 3277145) (lf 828747000005984282) (lf 5033271307)) (node (lf 97318390292621) (lf 981883680853491758) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 9372081008709192351820) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 6493893502061884063756) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 94566925844524) (lf 6936723459416915230756) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 8855274923874838855732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070630109332) (lf 8855473103149164445786) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147479) (lf 6493947546356924235790) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797013) (lf 14227767303) (lf 882808888037507132) (lf 10805797013)) (node (lf 1116994424494424216) (lf 9298113876334496874550) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1567320846287716436) (lf 1022405086275698708) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1148555360443678910) (lf 5682272796012252938260) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597603) (lf 3227961) (lf 7010555464011580047382) (lf 1597603)) (node (lf 127005875298467) (lf 1144046255204073477) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 125358956118106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811051) (lf 1022420481854636088) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3457381) (lf 6493992592248802672672) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 1116994970222805038) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679561) (lf 1080989262411497550) (lf 1679561) (lf 1679561)) (node (lf 1007735) (lf 675616916899020812) (lf 1007735) (lf 1007735))) (node (node (lf 14295670933) (lf 376837) (lf 855774096133701668) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 9371864822732938641460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 9298240003512342544486) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 720654011879129102) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214813719) (lf 16107044871) (lf 972885277826285636) (lf 2214813719)) (node (lf 9224227824150619963546) (lf 117660227125306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612375) (lf 1022401787874983958) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 8191075026037589147668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3293509) (lf 8191201127926667378710) (lf 1237127)) (node (lf 7046897705) (lf 7527109346167288709164) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575395639430) (lf 138554572243056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023323630321834) (lf 972880880249536572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 79174434898054) (lf 3506539) (lf 792721502327144480) (lf 79174434898054)) (node (lf 131953275011240) (lf 119852807864366) (lf 131953275011240) (lf 131953275011240)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 7231952416195958210572) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 12080021509) (lf 828759094633889840) (lf 3825410071)) (node (lf 105015777091735) (lf 9371972909123995729972) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900403601361141784) (lf 1022408384273760268) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 136905573990584) (lf 7010555459613533536270) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 4228046863) (lf 981896878013235276) (lf 4228046863) (lf 4228046863)) (node (lf 16980091061) (lf 7896161328929044070458) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 846761398985261082) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 7231952420594004721684) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3490127) (lf 999881586957320214) (lf 1646727)) (node (lf 3959775243) (lf 9371864818334892130348) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 9150548943038434689100) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 1022439174357893188) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187981) (lf 3375485) (lf 855771897110446112) (lf 1187981)) (node (lf 12282388627) (lf 1135026961187029038) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 9372081013107238862932) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 7010429358823966933006) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 981884783385329718) (lf 8191210153817619808312) (lf 14563942553)) (node (lf 66524279136309) (lf 12214452278) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 1022408384407977998) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 7231979438893234110478) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013838499) (lf 1026937272199315540) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 117661435084876) (lf 139650796044470) (lf 139650796044470)) (node (lf 65427854647335) (lf 1022439171941974048) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195173) (lf 972858889547218964) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 7969714098252183502870) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 1022435873809694758) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476770955) (lf 3391835) (lf 846761398515499034) (lf 11476770955)) (node (lf 130304007577765) (lf 12214255662) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980237) (lf 1135023662652096590) (lf 13758980237) (lf 13758980237)) (node (lf 139654084813030) (lf 639588119074684940) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 7748434236364146507923) (lf 11543814188) (lf 7231916400593078714404) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 116560312827956) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 7231817309306648477710) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845205) (lf 14362402902) (lf 8191327249606954909756) (lf 12684845205)) (node (lf 34638576115755) (lf 9150548930943806783542) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 1022418280415428628) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849849) (lf 7969669061156398088212) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 303109) (lf 3359035) (lf 6936804516513626652694) (lf 303109)) (node (lf 1035927981128999046) (lf 1144052852877934716) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 47834057990211) (lf 138553095848026) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941731) (lf 1022435875017654328) (lf 1941731) (lf 1941731))) (node (node (lf 112711552835723) (lf 3424615) (lf 738678306798600224) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 14362001454) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1974417) (lf 1135033558256894030) (lf 1974417) (lf 1974417)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091))) (node (node (lf 5838921751) (lf 9060335662) (lf 6789194543922755797030) (lf 5838921751)) (node (lf 34638441930775) (lf 7896161325630509187124) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 9298276037806919712880) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440295481) (lf 6493992582353198022670) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214780943) (lf 16643981319) (lf 972886377337913414) (lf 2214780943)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826977) (lf 1022413882503069718) (lf 1826977) (lf 1826977)) (node (lf 3227913) (lf 738671708923527188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3227975) (lf 855766398747000854) (lf 204805)) (node (lf 11879653541) (lf 11543363628) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 139654889193596) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 103361073143868) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 3482023) (lf 828750298540867616) (lf 1140973581)) (node (lf 1080961228892078224) (lf 138546787237934) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 9150611997831264501844) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7231979437793722482700) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 954862085975212084) (lf 7969849220534656024624) (lf 5972893717)) (node (lf 105015642841239) (lf 9150666023434607001652) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384969) (lf 1022424876948422668) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 792711606722494478) (lf 1007707) (lf 1007707))) (node (node (lf 10551960982613844508694) (lf 1135019265209892940) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 34638576148527) (lf 9298122885732774887482) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 124804905369626) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 846758099980615700) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3424597) (lf 6789122479731647971354) (lf 1646725)) (node (lf 12550758563) (lf 7896161321232462676012) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 9371927886321861476428) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 1022439174492110918) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 3473789) (lf 8191237162221244547104) (lf 1204243)) (node (lf 33538930286643) (lf 1144046255204073518) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974708232082422267924) (lf 9371927891819419615318) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114389) (lf 5903633721598635327502) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959644179) (lf 12482723845) (lf 882806689014251576) (lf 3959644179)) (node (lf 101717107974313) (lf 125356540198966) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825607806998102042) (lf 846754801915494414) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105000128700) (lf 8191210130727875624974) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 55528894341157) (lf 1117009264746889300) (lf 55528894341157) (lf 55528894341157)) (node (lf 139650796044470) (lf 131955086458956) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143297191) (lf 846766896543399972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 999880488116797460) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 6936714444521079078934) (lf 1204359)) (node (lf 1368103) (lf 1117018060974129252) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 139652204838996) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007725) (lf 846773493613166640) (lf 1007725) (lf 1007725))) (node (node (lf 13624270987) (lf 3539291) (lf 8191210137324945391642) (lf 13624270987)) (node (lf 103915460010125) (lf 981884780365135918) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1135024762163740750) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194609) (lf 6493920523659648335884) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182836929063844724740) (lf 954857687928700972) (lf 828752497564123172) (lf 10182836929063844724740)) (node (lf 134702859493557) (lf 126455917625396) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 9372081016405773746266) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 8191048001141289992206) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684894349) (lf 15301640197) (lf 7969876249829001691198) (lf 12684894349)) (node (lf 94905178115550791936065562) (lf 9298140897932261146678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604059) (lf 1022421578950361108) (lf 8523604059) (lf 8523604059)) (node (lf 211114689265776) (lf 5903651739295679725588) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 1351813) (lf 3506491) (lf 7969822184643240591382) (lf 1351813)) (node (lf 3288670247) (lf 1116987273641312300) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 136354743648356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 124806918635576) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7969741125347505913888) (lf 7527046280383705464964)) (node (lf 1450033) (lf 16107044910) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1144050653250650190) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 720652913172807692) (lf 2023669) (lf 2023669))) (node (node (lf 819738705199775878) (lf 119855693643822) (lf 7010591501604692099110) (lf 819738705199775878)) (node (lf 65425170161703) (lf 8855401024664405458996) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 124807724097604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 8191093037137563779086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612431) (lf 16912449543) (lf 999917871512141912) (lf 6375612431)) (node (lf 1423171021246464044) (lf 8412634134196832010298) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3178765) (lf 747678908983590932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3375437) (lf 882787996511272982) (lf 335897)) (node (lf 1400875) (lf 125355869110316) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1135019264605536332) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 972881979761164350) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 3473779) (lf 7969840204539308245024) (lf 3288473613)) (node (lf 3959873587) (lf 1144030862041055278) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 882782499758440460) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 1035926879268028468) (lf 972874282710007856) (lf 10268893333)) (node (lf 135801968320663) (lf 7527109351664846848054) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1022439170599796748) (lf 14564368585) (lf 14564368585)) (node (lf 2056411) (lf 7969822180245194080270) (lf 2056411) (lf 2056411))) (node (node (lf 158331889188880) (lf 1144026464598868044) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705583) (lf 9298194943326812946490) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099008066820260036) (lf 1022418281220735008) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408159) (lf 855765299235373076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384601) (lf 3408215) (lf 7305631313796454940698) (lf 1384601)) (node (lf 33538393350181) (lf 9298122878036193493036) (lf 33538393350181) (lf 33538393350181)) (node (lf 981896882577490058) (lf 9150621000632472748108) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523751535) (lf 124809066119256) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570207763) (lf 3383707) (lf 8191246169420499304480) (lf 5570207763)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 8855473100950141190230) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549813) (lf 7010438366023221690382) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738707979) (lf 13690830853) (lf 972878680756518968) (lf 50031738707979)) (node (lf 136901614297241) (lf 138550679928886) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331868826) (lf 1022435872199081998) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523604031) (lf 8191237152325639897102) (lf 8523604031) (lf 8523604031))) (node (node (lf 88255274414894044227608580) (lf 1144030862645379156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 14227767374) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1022425978070679588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 6936669408524805292054) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p36645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15844ec842b13d224ac4fe497d8d821b243a3875f0eba01045098a33096216cc2b089d713ce27ec495c4130b36161c8d9456d8d821b243a3875f0eba15b402089c5133612c42d985611302261c4c684130b16166c8d9475192560eec4be456d8dce196c07a86c10d921d2497785bf0c821b44364921d0bf6096c04289a90eba272438986850ebe26743b0897b0ea224cc1ef82691c1e0dec4a983b905ba0e6441e883b1082235c4748849119a237448486330d7a15b43c14e0f8eba27243b0897b12660f7c1f7896904423842512d2f90da21b2432087610d82289497792e90d52177c3a485e104b603d40208085243a014c2fd89c112f626a470783bb0772246410989529c1f396c70785ed1c994ba697c864125e64ba497dc25b0d514be636486c125ef11a43a352e9a5de4ba297ac0f301094bce36086c90e914bc605c82a6a5df1b24360874702e21d22507c40909e128365078a0d0109289636086c9144a1d22976c7ef0f694ba64d084b725d14bae8f08822a5d3268c04252e38a9e1ee603287b9111d4b761658084944b4b7432092e30d511fc647287f09447288c5128084a5c726844d192e2a5bb1b4432087610d824b7435485e105260f4a973c0e901094b9625b8084a5c7096c36486c1096a12dc3a392e182e2021296fc59b193d4b7636886c90df21d2418d85e0a5b7098c1dd839ca5b30e749668576a5af134c20184468a2b0dac1b1810d02c60502286c50d0d8a145296ac40307f6142a8edc3c923b54b4e0c990eaa5a30bcc1788474a59f1d5c16f817b23ce15c4966c8411092227a965c75d0e4e1a543c752b38e3a4aca928c75f24a14b26131826d03f14b1e3ad9250a5334a643c7488191d22202962c681119318cc46484a4a587229c43752c181ea021295fc84910814af641392bb91ae22e292bc75907b6495a95cc75905be0f641cc52b7a3fa23ba433c8ff10cd497e2e0925ea56b191c36a8582a56704dc1a352b1887217c2957c41d00614ab61e587610ef14aae3348774a553096c1c752a7826e415a952c2eb07e94a8e23b84cd0b0549ce3b091c90762472c17882f324e547e63b087770ef21b1c8fc52a18f7201928e4c7610c9a09dc13c91c8a53f1f9c417c8e5105d232646488f310d14a764488833914a20ca94dc4c10a494a6636783aaa52f233431952958d261e32949c7770d8a15f2938c7610db20bc417992710b0923c63b088f10afd4a463b081890b0215fc32688f18db20eca3d5c7ab11e14a0e9418880a51f1b1c36c850ea51719e4945528d84e60f24945c0bd054d225647f8894a5131bf43bb528787961d848f4477b8ec21dea942c6930f2520c6032883106e91506086814685a7133c2688030859f0b4c03d82ce8a771504366853aa50723a448145f58b8217d2940c7290f1949fe12885e0918f17242e682328f631ec44638632a4fb18cc15b88c911e6202a93dc2530599227644e91cd24091eb63d6889ca4f3158c0425277817a0aa293ac8f3112d49ce23e927188f600c223ac47908ea00c28fdd1fb112d49be0518405022a00c2931d263120549b62e585cd006149ae47b886391ae218a934c6792445204625f85870add1ebe3d78810a4cf17cc932c80d24c723a445b526184c20b0415b4389871218ca92fc4390be9497645c88d71105496e15480ed05a9492e3c1924b056d4966319889b11ae233292bc2df0731495613482df0741494e0b2813ea4a31bf43b9524fa49e225247ec8fd249f23fc42f524d912a23fc477480f91ae203a925c80f11ae2412924c0d301a2009403c8140a48f0414098524580a208c2921c37300ca20c641887b991a61ee2920c3fb08910cc601f825103d60862193c3270d8e0cc291fc05104a608c291ec4d30afd042608581090db548ee17283aaa47304fc3988140a46f0b8c1b2523588c212e2919c15902ba3cb2918d2312186093c86752318496093486d522f807a05a404245f78b9217dc327522d83d6085a913c053244d48ae2e385cb085548a61298251054543c6878910108a643e2878c45708b643c2913c401088d4896230844ca4471d84139864ea15b42b4860823d216d42b612182492159488611f824d2181487e1a683eca43b014412a8084a437092c1b8521985320b5a90bc18f03260cba90ac19b033e0cba3f7c8ed0fdd484e128805103d608d2890c251224148460288253046d214e4758852a41f16ec0f081e3241b12bc042520b8ea620dc41f87b10f5a23bc44e85710ae61ab4310876ea4130f7406481d8a40f1d6c33786fb0ee948163aa871707ce1e0a901d2010ede23bc3d8883711b20e6431786bca403187431186bd073247fe46e88e9107547f647f8836a3f71eac48051c7a38e16128eec5bf0dde197c8ee51f98c7a0eaa8fbc2e5065d47d63ad867707a21bcc3ba51f38b8e177a3bdc3ad075e1b1c31e877aa3e31cc436d51ef83ea0afc14351ed8ebe11dc2c151eb825e069a8f4c6750ef1479e0bd83a0a3cb171c21385e6a3c724048f0c8f31071477e16e8398a3bb07dc2ed51db84e60eba8ecc17b04d215c435d83a0a3af18cc480838991e623221c3c38900fe0e1a8eac757097e16242b751d38eae05ec1ce51d191fe23f28e7c6fd0ef547363d68906a397160c36c83b0a393160c8e3c4d909b600c28e2c72b0f29470e03c807f05ad28fe1348263147d) (ReplayFast.packedGroup 6 0x17242fd45f98b9217e210ac03f0429087601f821c843300fc10c421b807e086a215c041085510a60208428885f0104217442d808210b2218c04108610eae3b083aa875b1d841d643af8ec20eba1d8c7610761178e2e385e28bcf171c2f347798eb61de23bac75b0ee91dce3ad8772a69b01349a653458ea64d1299dc75326754a8e3af92a2a0fb00fc83e53638cce177a95ac75f2569231e02888c6a457010491553618776482e0bd920b23a51e863d08012a6bf4c4c15e535d957e088462240cd819a027404f864ea6b7313c56182c114cd4d6622585cb08061b6a9abc64904f209dc36d935589aa135c01853538c924d4a726c1571c994d4e32380a524d94d462d5847ea69f101423f802509b947360d681a7012a02fa437c7550d1612a43c191cd10dd4d360749346a697100422453498d861b2c3a35347813e033a9a2c7570eb22f729a1c6f50b8e17843a4825926314d062d385a5193d4cfe37a8746a67b197c0fb8286a6771d5c3aa8d1ea673014c29d53378b9a192410c82a4a66b16fc2e08d22a6671c4c38a8d02a28f0dfc8a35133a38244cc2e991b2a66312c42d4847ea65f1c8c37b85530e954bfe13983c903220a9a3a7c6f725fd1d363a686bf0e9d4bbe2b292eea65b05940b1874aa64f1b3c36393198e8e1d240b88384a61b1bdc26686daa28f0df40425141989210e461551118e4a0df43a4507d80da008410c4fbd809e01441b54f359e52404c0e1907c9daf420c80c81c31e5d258e2e086890e3608842f9495f82aa490a41bc03d008220da4adc81906120db43a449598dce196c2df87531152206447785db061e13bc3b749558b924cb24a6c71f2615233641d871d104b04dc4748825068520e640e880791ae201a41bc5610a1908c64de87530082177c01e803f04621b0c2e486d7107220dc4d0893112f2269c46689510cb61b9c988832f065a259c1da836d07ae0b7c110871b0ede0d044fe88f4906f20e411889bd0082177c2b686eb0d961d4c4d0893112f2196c1dc88cd0ede23bc47f883723be0f541ef8ed6919b191c36a86c3007a00ec020849f0a2626042c6898c917311c48ea483980ce01d411888c70b9201c401d803f1262269c41c8951262225641e18967059a245c1108e091a9e0a046f94839846201042ef89a10b924c3479a42318082177c01e8067003200fc03a856d119a25343be8955134224c44bc89510b7e1a3413483df262208c44b383ef265a1c5c16f89a70442451c88885d30be622d445c88f311ae20e4413925706820ed41b6832692b300f401f86f923ed25364a6932f12ab00f401f89510df24c624a6c7252622258c94a931f129a1a4c3928067003601dc2fd85f92282111a4a6c01500e2019c066892d12be253400b801500ce006c03b85ab0b5a256c0c6844b12b225540bd80c908723c62466c067003201d44668231265a4c9c03982f500ea0e140338019046200f401f893112ce269c1f28221266244fc7de830522214cc63be83f4a64f15b499389c50e3e16dc94a5327919a15b4993932f938a1c7c1f6930aa3bf09a48ef53278ada271438f930b007a00ec99383a303494cb63909308a6570a3432748cd8082177c46689a0a6534c8c10f82bf056d23360388075119a0b349918f34a64f00f401d81ac9e6b245c0fb893100ea019c00c823300e2005406689a700ce006c01f8077130e11240648f34a6471a44354531f87d64c2a76bd30b138923364de865b0b7e1c943758753007601042b6931f26162714498868d264625e41dc826905ba0f7c1cc8837107a23fc46b88ef119a1dbc319846b093e260424384831dad4c9626085970ae121b646b886ca6470bac13983c907554c7e4de931f07aa196c39286eb0ea6269c4989309069a1d2437b898d261a25e41dc826905ba0e6441b88ff11de1dbc2c693218962260298fc3d5137a196c2df875300760104986897912620ee413482dd07321a2441e88d7119a18cc235849f130211b44c353118df24c4298ec75904d20f5c1cc530d807600fc986531b807a00fc98cc2e5078a0cba457c309115e235c40e5317879a0b3298ac8ad11d22012989c80f107947fe8ff86bca62300f401f82e32621499e344871b0442499c15d531186f60cb2987c1f71bf13cee11e8e1a9e6b3cd47a085ed1e7538460328e11015d4c3613983c905514c2e349878ea2834a54965852b069a1d32886c03f008244348a285d322814c2634885faa60f133428953058e4615643a345df8b8e177a45bc8b711d221aa981c2eb06c5177e37a85dea603235c45752ff8ac2144297ec3e107ce2d723dbc8e50f6e0192976c06525da07e297cc8ad11d223d2979c1630109279e4f3854ca5df159c04252e9a576226a320c16d0c81236e47988db0d7927664ec8a4d077229024ecc3bb077a2c2a3edc9d90fb54b7e07081de9c9b00e42768e4d0242497644587cf91da1f3a72dc54f111b22344728e0e9c9b11642a74e118f821ed2707c7e703bd289629084a313c1205641788149427159c97249fd91d220924fdc6ef11bb23a446e86bc8f9723ac3e549e7911a276647287e693af1c64291925d0be11f0647687c092fb0fcc1b1492b9256165c96f492b99ea1684654464181e202122b6ca2525f21d7c3ae86c90c821b0435487470e924bbc12d80f50ada25f40428a15146e008c2e784b10b66)) (q (ReplayFast.packedGroup 6 0x12f49e35403842619cc2f354018cee4ffe1e88774a7fb09cc1d553fb85ca1b6a3bdc3cb0ef54fe604e80d2a7ef09cc91d53f584ee4fce13c82d2a7e311dc2be53ef87fe10a29f6c7270d2a1e329f5c6f111b94a0e9418524a7d34c042ea45238866148a9f3c4130dda12f4278887310fa148c9efc4330bf149fe2fc85fd0c6a49fc9ef53e5899a142a9f1c18924e54f8623b81890b054f7e92281eb0bc14f7621985fea7b70fec22352af825e0b9c9578512a7b31b84260854727814f5e35c88e8a7ab05ec1cd53d3888e00bc92253d18996142a9e7c42b0a154f360b48384a797043491c53c98e8e1be41c253c78a8e148a9e2c75507c20b743c188db12014f0e3d688cea783104c98f53bf81923e0a9dec10d02c604fa9ddc27307614ee61e283b0a76f096c1c253b588e2130445a88bb24ea4b0c4428577095a070c29353b38d7e1b3428753b18982151c8ea93af8a46220444c53ada49a15ca420c3e110824da29d5c1f712b54ea604d80d2a17f42fc2f69104a74f180c958c65d2561461e39e8739230d46fe8df9180a63f161c98f8810a74b084c19453a392024e8693a8810a49b49343b7539f8cc61dba9cec4270a154e6e37c832aa733109c26585510e02142a9cbc09b019d4e562be93938c761dca9c8c71f0f194e3e2b0874ca71b1c6448188810a464e2e2a2874ca71313342be538785ba0e829c2c87b11614e0e3388701084e47ca9c0c66f258d4dfe07480d0a6e711c49b991d4a6fb21b444d51bf8e7646fa9bdc6750ee54de6260858b26ef11bc2b753758c861e329b9c89b10da12a29b8c25704394dbe3798748a6c319bc37d8772a66f12fc992c4710add4c7e278930d90ee226296dc02d027d4b66086813ea59f11bc2b952c98a7614e426b813ea58b16a4269857ca563104c2ea52998cb61dba94bc269074121ae43588810a454a4e07380d0a4ef0984456526787f6112a930c389116949563d087a6902311bc408495b8dde256a708c0331c21492e3ac92d8a49311b496252258eaa492a8ecc3dd23b1480e3a99202a433098c9b040cd809a0332900c5c7266d275e2e089d6942712d450951e787b24b3a28acfbd0a29471e3af91c68c3f187c90051df8b82499a8e5c719256123fe3af929291e71d7494c48ed80a64892475c761239523a63ac91e691cb1d7c98648e38eba4c7a470c75923bd190612d864091bf1d5499248d9806e4b2246bc75925b5234e341926091a3013c92448c58cf249da460c3d724a920463ab8810915703b490c439d8eb20e722eac5bf0ba9047e01a811e8be317042f841fd806e07f20fdc03703f507e601b81f8882f00e420b44158072105220cc039083102b601980ac815300cc05440ab806602aa057c033015d04e6023813881970114065422580920892113c049044d088e0248222824b00d409241ff806e07fa114c0490451048e01a8122824300d4090443d809610f221dc04b087511060258440887f012c21f45f38b8217ca401c8f3100521d64798874914f23cc45547eb91fe1faa0f4c8ff03d121f647f887c8027234c009484d91a621323f9c8d30fe51f1646987c490b3234c460481791a6205a42bc8d310b11e9647287a48ff723943fd47d191ca1f42424c8e510ad20ae424882a904321244104809909220223f1c8490fc52216453888490f7229c43d4865914e21923f0c8a70fc122b646b9296903723a440d487791d221da451c8e91159211e42388a290a3211c42848c3908e2312449c84711252176423885c914b22944614845914a21123fec8a50ff91fd645287f48f4723b43d148a191da2282425c8ed10951e8647587a08fef23ac3fb46bd91c61af2467c8e10d79232e46f86bc8fd7236435e463391a218ca3dec8cf0c651eee465863283d31fac0f440658f7a01923dac7bb00c91ece3da80648f4f1ecc03240138f4e004a3d4c7a900251e963d280128f471e8c009536d882619743768493014e0aa40fa85da90832104424936b92121e0a9b4c59f07c205ec1cd86bb0eaa0e7431886b30c561e0c9b3c901112f23cc44b857687331d641cc43a18eb20e821cdc75907350e7e3ac839e8edf1d4c3b747838eaa1e0a2b9c7570ae515de3ab85768adf1d5c2b745718eae15c22bac7570ae9175e2df85d68bb316fc2ec45db8b7e176a9a5c05326954d1e0269346a4a7013c929494d8eba2532985c75d26154c262e49308a51b19e4946456d8eb615b296bc05325ad476e3b091daa50b1d7494252ab8eb64aaa94ac75d25294a063ae9280a473013c91c536584a249128e7c75b239d4a263ad9288a4ff171c93f5247807a491a920c053248115060278540a3d31d6c8f4523d8ebe48f291dc761247548b6128922ca2430954890423380a208ca11ac051046908e602882388897014c225444f80a6113a224c0530891111e0298446889b014c22647918eba1e423c7c75d0f1d1e4e3ae87928f1b1d743c647958eba1e528e2c75d238908de0288236842f00fc10b45818ebe16022bfc75f0afd0ece3b083b28b0b1d7c2c2457d8ebe15f22c1c75f0b051dde3ad877683e717340f944078b96101a069c04d01a517fe2e485fe8283013c0a04143809e050a0a3c04f028d0516027814481a3013406840cf809a033a05fc03b017d04c601e8130827f013c09f45e18b8e17822f2c5c70bc917f62e485fc8bf7) (q (ReplayFast.packedGroup 6 0x56f62778b38ab7718c42ba55b99bce13b46f5522b8b8e172c216959724554806038807b01de03d490047b5914a1ed2295c5c90b9614ac22555b788ca10aaadac2c90d5156ce2e98cd6ab63381c6d583051c7d235646a85d4ab5f24048f0839aab5b05c4042825b04b20a9297bc6cb0d864bdaad5c259043156a637785d30611371e73b8e7d0a3e371aad3c253046556963618772ab47227c95f839aab43061c0c18030a8771c0ca1d47b98f72152294ec373253a152aacfc1650a5e050aacec3fb08592136426888eab37095411a524782be491aaccc1eb0429565e37e937a87570bc413b83aaab2b19c420f85e6a85f19e4154418b831650baaa2c6e12a89564e0729396ab231a9c352864eab1f11dc2c052718db249c28e3c64d04ee09e48e3558d898215da8e2c3eb2389562e209955aab13096410e558780560862ac2c669078e51eaa41c4cb2905560e3928364a8834de42c59440a8cf1bdca3351cb8b82472aac0c161028155fe36c857923920ecaabec2db0e3a1faaabdc163028955e62d5944ea4e3161423e9270aaef134c29c52738af249ca707c7b71c1d55d639294878ec2521aa77c27104ea53ba8f2c70123c955ce2d4923caae3095c166556f8b524fc2ab6c0df058a02a43e08812aad70ba4084832eaad303d4166556785d60eaaab2c6932501558e39c84f0aac316b49f6555f915a232aaaed3011135556e2ea9559891a555e43288b0aaab16ac3c655538d9a1d1aaa8c86d0949553e3ae872b2a9b0b8c36d554b84c60e62aa4c72f0db54fce36c952927e60ec2aa3c5a90a71235645388d4aa8b18242ea554385d2049c19555418ce247caa9fc2ab054e081c13a8030aa7b1334a0a553b825e143291bc72506f648daa9cc189254554de2138512a87719cca1d55358566088aa99c1432a63044408786daaa5f009ca96c0e5019d54ae0b2852f028154a617882770761549e08f952586e2543e41987d4882b114c1fc81212a1e1052a91c5ed04495486013802f085602fc38082090ce61782a8fc0dd0066011c07c888da9ea1eca031c06300be016c4468548aa3b0c84098551b8d2a1e52a8cc41510a21f229e4c469010602049e4838caa2f1be43a3549f80fe527aa8ad50f0241544e16a825b0e99544623b9388815b1f04056550f90a21f5a680c6011a01543622b87b6aa17020c16a54e185c6538224ec72b0f210da624b849d0c9d0d861b486cf06c1542627e85030db5541e0118084aa0b4aec465550382261b6aa80c0f9024107be0f782188f8f018402e806303f21fd43ea87c729ff047c00480a8a9f7018402e800b001a53eaa7ec35506961b6aa7dc0a929420482a7cc0fb024153de29a8446a9eb1f3c09054f380c2018c0fd94f102491fb611387f70fd953c63fa87d4a9df0ba401854ed8112032aa75c09301c6033aa74c6d70d960d9aa73c25704315396382812f06560cbca71c259042d53863928362a9bf4a8403287dd10ba04e4007843aa9bb27645928a67076e2eeaa6dc23f044d5366269853ca9af29941dd8bb8a9ab47fc47054d38e221c3c5cc54d185be480aa67c351069a4c22a66c169063a0e3a7dac035007200dc7da54cb847e08a2a64c169065d531e7398e170bda39faa62c4eb0241530e1a781448c331ed44528618a983045c01842b984d20ae2933c45f24cd52fe0f381f8a97b0a5410b54bb8ec20bac8f854b982c20512a5bc0e501a152d61f494b38d1a1e0aa58c1c31e4d52be31e83b0a95b1f8c43854ab85b650d2a54c2eb06c9511e3749446a94f12f4a22539f8dd24e7aa52c2eb07d65234a4754a38cba5192a50c7c50fa5527e03c82d4a93b11bc249549b8e3e52663798746a8ef1c94a3b5497821a0502a4ac2db0685524e1309428a7370dec9cd549184e60f241d5548f8e560fac3c7548d8c8a0ecaa45c26923a552261f6878ea90f0bac36d54858a8a1d1aa3bc6f928ed520e38286daa44b1a34912548183ee1bbc2eb547f85b62372359c6b30f0551f61dc88e0a7370b8c9cd547b8dfe1dd2422c8450f5151e61ee826911d151de1bd874aa8eb227c95f88e8a8e7188c3b7547185c60dec194546f81ba02baa36c17b073d51ae0fb8308a8d312fc2b854678e3e15843a354658826176aa31c213065d51861fa83c528655036097940ca8bf095c16a545d88e21a3c256545b84424aca35ec82b0d795166064846d057a515e3d78632a74b1c0c9d25455a6ae0ec2a29c70323e55146316856ea86f1bac3319436a89f1c7c3c8544d812600c2a25c685286a240c90254498d164812a23c6610edd511609b85258a8e1492a21c54709e15106330924ca87f04dca1ec4390a4d479e0af813e913b05ec8f385710c562272a1dc2130bc150e638b88990f5a2374483862524094af695e8340a86f0ef43b754358b821c6c46e543385ca0eb2a18c3d917c549de3479276a85f09e41d7542d88e211bc62d542b84c60eec95c542981921a3c15c542785be4aca94dc1372535509632682a6a847130425f8cc6a84304dc38e929aa83f11c4064868f0951507616f839aa83705940a2482190421af2a0cc255046d505e35f86c70f1e19141d554158e0a04bc28754138a1e1434a08c7010855503e265850ea81b1c14195540b82da0e32a04c51f2371107620e850a902b2054163540785ca0caa9ddc3c9277550160b0813ea78f) (ReplayFast.packedGroup 6 0x12aaaa5c2dd076e552ab3dc6ef107a20ec980881b0bae1cec1844cd38c12334aa2cc68f28b114261758508ac07054cb01529d82ba4a72aa0c6f52a8151563b094548003115400055078082541aa7ac15729e90c560b4831489fb13f4aa9552782aa549a9dac59d27694ec638793b0a88b1c74a2254398eaa50e2a25c75528954d5e3b09356a6b3014c9ac52498cae49228ecc75923b156561e695948a9711542a555fd88ba59eaaa4c2432bf9547e4639548a94f0534a8f53c18e3a529a44ec59f113921062cf8840a63f12fc98f51bf8dda4f028c3d187237d5a7e16f969ead3b1a54b4e54fb88ba53eab3cc1552cf14bd602792f4abeb0554afa55e1847a5782adac66d2b6904860a98120aa47090ca9141e98b8a07a2b43c1652d0d177623285dca8f70f3ca3d560d82be5832a5fc23d297d480631b9200aa8b194caa24e2f8c6e38baa8ec1692a395a8e1bd94e0a3971a1c8e554f788c253daa76c0d729d952f612b94bca987058ca6154498b4e5122460c759118122ae12d88aa91c71cac471559d88be5672a8dc7272a35500e3819402ad4319d48e7463988c24d2a2b6c6390ad94d960f59364a483117c920522d807e48b2b4fc26307b60e62b4ec7270bf15a6e0db81bb1ec55a661f59566acdb0ba4b3652d188ea4b440c083b0a4bb055c92e541f8b3a507ab4bc3d10ef15a5638f9294ab2b1c0c10988c52b2a09d4138803105d2049c1975693a6c61a44b1185f8ad23166c2b9568fa59a0e7ab46d1fb0f055a2e39785fea5c3096c9705689885600a405f484d84ae08522a5c15107f2147c20c884d0a955a1e2988142ad0b236c4118340a9bf0d3491f47dd88d215a2284d3bb0599140628085090db5000e01380be8003012c28f94df000600043ee8138ad07011c0a887b6a8a70854a298216ad031bd42f0567f80a200c4117813eacfb156429d5507896212dca838428a98b03ec0ab94c4acf7093cb16c15d0f6d53ee0ae962c8f8f53ec3e35679860a0492b3bc7c12c1d59d631a86450545205e40b87e8ac6b03bcb1a40cd81d20332b39c0a30142193ab1bc7012c6d59c633987010bc159be82781bf1df959b61738030acd70a043e3566981ea0b422eec4990bba10aab33c66108de162c24652f582c24bd2b32c2df068e4bac1cc53fb8ec24feab31c6310c565542b30d3bb2446597e0c2818124d9597607380ccacb711b424656598de64dea67bc5cb0b921b543658539195711842244ca1995632842ce8cf69957168c2cc8caaa38346ec39c91c0acaf19a496346af8d621abc31956558b8219f43d856538eee1bcc37f8b22aca318f43ba564f87d20324777564d81923d3ab25c20903e5591e2e585c708590766b2381d8ac93134c2d7857cac8f1f84483564581920fa47b956438d2217e2b20c6cd0d8a1d1ab1fc4390c06275aa80c14b2a0158f629a8140ac77058c1a7813eac734a842a6c88f0a9958de33385e0998b174c6625635893602faa81c1152a0558ce0449632a3cb19c48f255fd856657f2b19c0d7015558c62318084ac5f1ce42a7562d8e7e153a032c85d00c958ae39c854cabfb17b411442ab804a033a150c2a10c7a0aaa0b7c16f2bf95526015924504660bbcaa456298e421d1aafdc43d2bf61062b13c461088d279e4f381deac4b145c0a254f58a9653d4445562387f6117c2145621811602aab0fc4cd0b055876395878eac3709541c256198cce1aa2b0bd531028158560b8921cac270d5c1ae86daac23118c223560f8fca077ab06c10502810d261a883490db5582e266857eac13012ca865519802e007c0424323802a0074042431386460c4c36d54ff8f8253faa87d50f0249003e0078009091254640554325891202aa18ac131062a0c9436d54f982a653e2b03c0970132193ab02c52d2bfd580e01a81df0fca1f9c3e787b7000e0482accc2512b31580603d8083017e00a4214488d806a2232affc165292d57f601d80eb010957ee4258854abf30ffc21755f781f613bc20a449781de125c04c80beabeb03ec182811eabe701fc0418509085a00b4098525d824249742a455f18a6604440a055ef821a494aaf6c029019d57ae11e81e703f5215e12c85e08877132c2a986f70a21000e42b92a1000610ea9edc45f27b54ffe33b86c327fd57a628f8dc8abcf175c453c8a71169579604d926c9c5f1924af24df5809e0144a744d9b9b3637d471783071b2d57961548cfd054d578e6c781571bd5334e3038cd299bf181c61d4c858b92578c66f8413190a180463f55e38c12180c63e841319b92d2e2e385c9168e2d2c3038b48abb3045c9364f3babb23cec70355e1860e52faaefc15b02a63692aeec03f00760aa2682c0dd1a03022c0544cfd8b8e1734a734b578b8e17246828d0119f92d4e5ab8b52abb70c1c59c4d9babb6366c1808d90abb70c0c1828df8a9930e1ca64838cabb309241218df2a5db079c97654ff8f9e53faaebc3212b5538ae04980ce9c133824715823f1c35382612682431c1114ae231852aabab368c28f8d8aaba703ec72655d1915a20f41cf55cf9c3638acae6c2af1b11337e2e385c919ca319666b860119bd318e6338c650c06318aae5c601188d2d5e3008b56ab932c5c58e8413162556ae2e385cd2b55571e8fe8818ab8b174c6f355c382e20e3aae0c04b008e3702adfc6cb0daa17242e584490a7d)))) (q (q (ReplayFast.packedGroup 6 0x1612c00c66d054d5ffe21c93b0affb194c45657fba3fa51b2bfcc1a7035a02540c656b78b825adaa45c3dd29155fde0c493baaeb70bb4bad57f583125afabf9c7290db516be1f685aeafe319a43b957efa56e235a9bac57f0b021b349ba57ed85be4f0425e97ebaf8221fab7cd7b12df15fa68f0979f07115f963bb86c50d8e5f92b24d6490c865f0abf3c18905ca0eb2bf2c18907625f8e3268582afc300fc01e832eafbf431481781b71e9d51563969454a4fb1704344822124f95f7632e841308de4a542c9881111365f6e431848cafb3096ca0557d78b364cdabead27528a15f063ac91e12f815f4e3979308ab1f0624ac757d1a3f64c92be7c6c50a855f3629e853b09aa11222d7c7290b5e1e42a85c07d2a155f2e2c993ecaf9319d4a3d57c787aa4c2abe2c18923915f0e2d79280af835e7c46d57bf9eea415c0db90eaa5a30f3417282732cc2231410392d0af7b119421857bb82ea069abdcc17b2e0d5ede171812b06f20caabdac6950bf15ece2338430ae9f12fcba757b1808200fc2f356f9adf21782bd7c7290a7146fe25f91bead0b12fcb4244db89b647b2ba3c4bd2e8d5eb625e8524a3df47bc2f057ab80261f4abd4c73126ad5e9e1fa9490af4b058c9544c778b1a162463b572fae5e127abc2c2df0dd25e129d2c3cd27495e8eb3686daaf431ba43a984bd2e995e7e31786b907315e1625e9784a9b3156439194d8af3b165445c44178ba6105abcdc03b007a0692bccc58928d15ba62c496e8a7730b949dc57978d8a160abcac4132cb55e4e39085f8af2302f4167578f88da22b2bc6c1c31f115e2e21c8f70af131fec11357878d1e22b2bc2c71d24055e0e02880530bfd534638894d0af031624bbfc59d266d5cfe25f973eaefb11bc24848d38442234abbdc3c927c55de60f582328be719f4303870d0be55dde1e293e2aeeb19cc2f15773831255cabb8c0fb023d5dbe01a803909f15db633885e2aed705ecb8956df8e321704238859508725b7c3de574d8b825d323d4c7fd0f514e169c285daaed312fc27c54718df251c2bb3c4ed22055d9632f85d4aaaf555ca4e576389e221ec46757618b821a1c456575f89a61b6abaec5a92aed52762c3949c82e704ec2ad8172aeb70bbc01857598e5e17f2babc5750c620e72a21c4bd28855bfe32984bf0dc611bc20996ff2a8a05d4458886510f6124c27c80a7023206aabaad68f2e0d5d4e41d85752ea318b446e574fae865c1aba6c71911b95d2e45187baae7b02f48b9973cad830b9cb6057498d2a1c9c2fd57478a8e13d2ba2c10702615d0e3ac8899113e237495f862f07415d062338428ae0f161cb8356eb82f6492a9dac439276a472a8b9c3cd03c204acb8c4fcfa2e63f3cb75573f88e215d2b8fc75902f6161c237971eae7b19e4322942f2bba0834906573ba2163ccc0e8901cad8309c4b60573982f611c49255737adca0632b9ac03f00760a82b99c18d020e06b2b98c5ab2b1d14963878524ae5f12bc216572d805a0632b95d5030319518e3819462a8ff1c44a3f57298e5a4c22b42c5c12d095c9e8658f53036e40cab92c07f00f20b32b91c46d09255c8607680beae3f4964b83571d8cca22b2809c25b05993ca679481d12025438e792900f03a2438ab8dc10d2c755a6e1fe847ea2e75bac27584ef22e559be797901903a2441a86cd66f037606dc7b64fd1ad3643627e7cfcf09ce3f4286cd0d9201a0744791569bad36410c0df8efaae3302f40d64faf9f223ebc0e88eeaae2f3af474581d11d454fde1e193f6ae2b06bc81c5713897e16742388576ae231674408570f837606fc77c527180f601e41c65151a2a23d54b1d81b72069471e8e39271076134de69b8d250c0634bab86c6091a613f762778fdcae17170438d968584425a12b83c4bf2e0d5c26980886326d95c1e2378574adff161cb7f57058fd622a2b81c3fd085d5c0612d838cadff1bb43298609097e104c23785d52aba15d2b28d65107615bf60d680ed23995bee7b590e1036e4132b7cc20b00615bde1fe8428875b0fd41d656f5835e432ab79c5e10bca117c1fd867108515bc60b58130addf095411956ed8c0234d28c0c165028145e68c0903f0a4245e2b75d17f1fa613b48ba56e9897e15d2b73c5f90c86101a478c8f10c9a160268ecd1d197e165468543a58db20e942c145f58d0e10e49da85f4adcb00a426e56e385261782b70d1c724e20ecab6fc8850a4d5b7695d85f4adb7457c7e384ed22b55b661108341056e5b5e4078826adab058c0a056d3a752034c04e83b0ada347fca0e56cf83ea5b3296bd2d7244e160ab66c65b0dce175ab65d6c72b4215fc2c084db2d9311f401856c789b211ec2be56c588ee02f433c849ea4d311dc93454c9a9920ca2b61c4032d395b0610381f293e717244f9926cad7f0b949dd520d89664832a2bc47128ae50a2b5ec66d2d7709cc15156b9aa524eec10b56b784d21a24ae8c7592ba15ad6130933cad67523c3229698ad631c7c3c752bd84424af4b57c60312c55ab6139866d24514ca6994895483b31a342d380c903b21e0aab7c4d32add5aae17583b0a9cf19e4a1794e7054d4eb6237858b27595aa63bc87770c6a1afc3c748ff8ef218ec47f55e78ca61804af393dcad4f16e43a652e5896a4b92b52c71b04424af49eec60112c512ae436880f0d06032415e821f27ba) (q (ReplayFast.packedGroup 6 0x55bc371871105be1d64c5687292aca16b43c893ed07aa5a1439d98950f3a30cc622988d157d625616f8759186e2b0c624988d897e5412b42c6e30e220b7c3ac988d0f3a30cc6229685157d6236371871105be1d64c468c371586312425f9894b15b55bc37181030e2230e425f95bab15716ac9f858a98d9a629e1f68790b13f30e42c4858718ae5f245fe57b58102627abd8d3652de5148e39393ed2f6a164c291466f8cde5ec2c52c075007e00f4039838d064d628e0648f74b14318ec3ba589f80f212e2c4ec83b073d626e87481b71ee562665908a8b05822902c4bc36f151562563039504ab770f64add531d85be4c72c49cc431fc22ff2c48cc430c123142ab2c5ad2ac9623e1348398b11b345c25f95bab0bb12fcc2e588b97fe595c604588987f610aa732d1e124ea3992ab6c2832ad9621e345971ca4f31c04289850f084a49e2c42c50f0a26157c21558558cb6176abc7c6612f1d60fe2df865d268d5eee2d497aaa54705d4951567b8c86127a9a3c7590d1a09a44564a398dc20b7c1b781f72a960edc46cd855107518463ac82630cb222b2272c2631471131e30888d88207131c3cb810307b61c4416f84e49ccb15dc31888e889cb30dcb3d890123c251e456141038f2e131c1ed877d07220ccc08181e307e2139460e84cd1cca133439983330b5216d461594b9282a04dc592838706de40e2732cc0d0afa4d1cc368ac289cb1c441ed8797098e040c6069449120622042d383330efa0e441f882df0eb21b8cc1f8c2b0b5255cc8d58e65031e139446e41038e220f6c3cb84c7181a512448091e1120622044fe810305be62146158137307e0d0c60e836f164a2b0c09797bb11816216ab9817511822b0ac41c4670a254e8e9d18782afa361f42cd97d0b083102428944c78f36040c1ed92070ef21ddc37f86510cd219dc5908c3d3026298a1a0c4c71649040e1a08102b03b132c2a89414ad3f4afc484883f0f5a13042cb87830c5215dab3dcc0d30fa30da4dfc53d0e5a49021a0c7972cf60ed41a0969f098f0f3453343418f2e59ec95f89093081040e3cb967b303a0ed43888b2506de1b9460689bf13760f6c16f8103098e30da081c9bf13760f6c16f94491206240440d89fd23c25f04185830906860d04a0e9257020654040f3817504de1f34ab987a1098630aabd5c5510b75131ec3e89031202206c4fe91e12f820c2c18483430682507426484c72a02079c0bf97aab0ff181c8e55833a6c21dcc3348c3cacf71e6cc0e983307a20bd4c0e83db2cf6595c9b08a5930323052c19d833306b0f3c5905833acae0f3c58b581db03a1b8c3cb8711306a60cc61b5835b03a1b8c3cb871130694fa6465873927d160d61da83db306a2404c20d449181960d616f91e12f82507425e81752ae630aac0ec3cf303a0f44b3dc79b16420ed416f8a632d3e59ec9b08c3cb03b0f3c1e88669076a4d84371871105be6074c41969f30fe1b8c388983516366104617588394ba60d452b58818b423082c0ed36107b60b7cc0e957302ea0e6c95f89093102512452b5881a57e242416f944930ff3014b3d8b14b03b4d84371871105be61fcb4f925714b618ac25e981cb0ff4afc4849449180a2c5452b967b83ee197cb3d587d8d16166c3c153938afe16043629392b0f71a2c2d08782b0ef1a34c3b4297852e05c42dd58798c76190c35442978fba16ea145c28b052e193ac3bc68b15ad61d608396f0aa0b1704a828962aec74aec4b144438e5a1a4422185f89fc316fc209976289cb13947f0587388661292a49c2c1292561c6396853cb0df057c0a1586d8192169c7bb586b81925172a4ac36f29294e8694d8599274221fac34c2730599619e33396f98e065be2c29c26930c56126c248772914f5abc45393a6aac71b8cab1529b8e22151c2cc929aaea7007cc2955bb85be1d5c0bd982b2ea656eac32c66d0d5160e61349838b0c74adc1cc5861877650ac95bd2b70edd617e3489618b0bb60acbb5585b8b3260bac2cc6c530af18ec2c144db828e150426d585590360c22ba3c6e32e8d614e0358130b0731984c1c585187c660e62e09838b09f096c917584d808200ec24f584b850a5272c24c6c50af9611e35f930ab08b0964b3a95b4b087088441d89fd068161061ed9818b06b0f6c16f859b306960fe2d293c0afff11c4bff545191ea23bc46e889528a160f6a988146adbb5b74441583ba3c21eaca398398b0730884a2c55bbab760e82c1bc75904c65c76236971cb06b12fc345878312025f041da8778a74f1b8c9d358338b3e60bac18c2210be560be1ec82df0eb212fc0bd982b0aee60b6318862d23fe23a2c15c3d905be05ecba1582987ba2382c13d22d06cd609632982c129024c5698a933cb0470b74187582181c2383aae3c2dd04c607dc1cf95c7061d607e1f0954ab03b0f842d297c112021e0ac0dc59f274652d2bf2c3cb2fc9606632f9812b02f2374c0ac8990add4c3627a930d0add604e16e83b72a9607dcb3d55638826558c95858118cd251eac07c6690ef160361cf980ba3fa22a2c04c6ff079e1ddaba8c17b0eb251e4ba1883b2ea215dabf7c68f08da1ec29cfc3bb2fde4e7ac03d787113523ee0bd858923a620fc95f87ad11f6601abc3c4712f0d601e3b786212dd1004e00987e8b00b191415358038cce47cab64d6c72d9215f22c2c18708fa) (ReplayFast.packedGroup 6 0x2094621931f14d20f4c131916715e654846164af38e02132c2a88af30a1e2ff42c58c392ae6063cbdd531f820647bc59386e5115e315c3ce8c51104a310c33384e5183e1c04bb1969706661ccc1c3839107de2b141eb931f22c6312cb71985e904b040c8f78b270dca22bc62b865b0b7e5d8cb4b83330e660e1c2728c1f05be1d641c8871107de2b1413483d711c2209441e883b185a4c0440d947f0aa20c2c07f916b0e72497422c85d4a3df13940818c1f05be1d643888705025e53bc62b879d0dbe3144a018a690cc6098c1dd8ac507ae4c7498f883d1896201c8f78c4330861cecbb251ef8cce47bcc2f57658b7e20f441d930111ba5d9425d9840b087040c2728c1f29de315ca018a690776098cc0e8c2d0e2254861ec882585be20941cc540389ca040c60f94ef18ae1b7c09787051392271410983cd1886196c562940306da1cec193832b03ea083436c85d7282a22a42b1855f23fa021446081e302ea47aaa01c10309ca307c4e289c929de315c3ce8c51158a0f5c199821318860b7c3888733257a500c6254825904a20eaa77c3cf2511500e348812f0e0a0f34a01986524e25b44b80940b01020f3409787050ac645cc0d6850f0a1a02cca9082d2a8070c9c19593650d9e4c22109c3cd025e500c1099463084253bac1cc0f911195fae23788acaec70ee459356d185926112a32c6ed28c9105e22d8416a9b31c54c3d54a38dda528aa68c5a929b14ac637692b0a903197ca4048eb879606241d886c7314223aa957c6c7255d22be2728103115e19a49638c1e915f139408182df183e473c9449361076a0f3c6219697164e62d430488af14d1514630185f91a69084e33983cd025e500c10982a928c61084059966c915f197ca4081f7115d4e7633586a8a39f0f4433b91ce95e7132c2a8939c95af2b9c579843915ad4fa61318a3aa63f1c4498e931f107a1cecbb1531f85be610c98e52818b5647543b998490d7e190caaa51d58b5618d431d8fe1aaaa1b342be4a398b5a4a02507c595263d275e2c6978489cb0e441998a391fc213942d591d489cb28e44eb84e50eb20e4419983ed2596283c5f88ab918065b44c1c8c309fc328e44eb879d09ca1b8c38882df06662fdc4d889ad0b1a19847f08c27097a61842d596cb005604dc0a3906f0b4630227f0c759072216bc39485ad18661e34a168abf27da12fc33d82692fd6311251cc9d709ca1b8c081871105be1d645fe858d1fc230b425e8547312628e41ec94d09473040c51c4fe193ae040c2728bfd0b1a0e441998fe11872134c2d4858507e2303c1ec8ac501a6628a7f0c9d7020613945fe858d0dc61c4416f8759097e3f846218ac507ae534451cc3b907762c9ca1d8a6893af283c51c945113ae30dc2d5839127d15fb6321857c93af28e45078c3706660e44a2885af1856151c25e85ab27da313c6248c0d0c0e19f421c85a313ad51460818c571473283c414980928a24d841c88333147216acc5393958d7e1b349ca4a3987b228e2b68c3d7157128e651c8b1aad2f0dbc593545182066024593936110525b427f0c6e31fc14fa619991d587da4a127f0c5bf1fc2104c32e93e8941f139437181030e220b7c1c8833307b205ecc2d974f17fa5a145f748298cee5a5a272c4b109c9187625f858928a21dbc30e862111ba22648ea44e5941e1e7427286e30e220e44199882930ba30ca51ccc2f14722972507ca0f09ca0e4419997ed30ba30dabf6c4e507220ccc33a91e90ee60ed435f98a70b2613941c8833330ba5a14bf68c20b05f478498e57eb8b82557a507c4e507220cccb428a0f2fd66252507c4e50dc61c441c8833326f61afcc1798a6905312fc2c495ba89cb62c427245258b1230e2272c4e506de040c16f8a0f316e347c1ec87112ade343425e813719820d0c2d18829110a1492c5bc4e523d24d841e896d187b2040c6218a3914d1283e507833307220fc439984e505ea0e1c25f836f0dc61c4416f875923d20ed41ec817b1c625b42c5ac10318a162ce3508e1eb15f202c15e58ad8eda628ac54c899113e237495f862f073d62362338568a88b16aca2244e5b11a13941c8833330ba62a458d582f8b2660bac54c33307226234b4284e50dc61c44c2d8b18b11b1394c575445a52a1b349f844e5a88a1392bf6c3d90dc61c44bf6544587220ccca2285890f3a6234c2e84b118656236c589445af920e4419994452d0a62b4c2e97eb186d617623b85ab315215f2bf5c6e30e22616ab42c5ad0e52629aa22d7c90206315a507c1030dc61c44c2e8cc089cb13943ce8a0f09622c82272d685141e139425e86e30e220b7c1c88333164a47a49bd83b50d7e629c2c983d92fd65112b42d8af141f1394c4696850f3a151c25e86e30e22283c2d584b130c356ec6194a0f8f3a1b8c38882df0eb24fb42588c450b826184add88cf14c630cc43d8a0f2d895a1627296852f92145c1ec813707220ccc61b84db07da415ac46c4e5311a62c63ce810309623142c46d7c90a2e040c1c883332d0a347c26d83d9026e0fc482b5685897a1b8c38895ba89cb623458c98af2d0a47a49b083b507a21ca416f95650b5a4fb43c883d5316222d48f08399263a1392c58d8b1151660c458f58b196922a44b578b50b15f040c593588daf926234c4a58adaf926256615879d0962309ac46d7c92d0961863319860ad0b))) (q (ReplayFast.packedGroup 6 0x4a7c1b843c18df21e5c1f086ff2ffe1be467283c1098e1c2c35f8a6704c61fc442188a9256212c45fd4843a3a261dc3c147f18e16180c62486912612087c56194b5244a241415f827f26024e74a518bfa87831be437f8c6f0782131e3cd8c4e878331bc13d86f919ca1c2c3aa97ff0b7e1bfc17a83e10782210c3f884b117f61974606868b08da1e0c4829301115a528c26392b0a7bf1a449ef4ce78f36339a672c7050dfe31bc60e4c95857e4e72637c7970df1319e1f48ab498bb46ac0de8f888f6b0f741ce46f98df2630c3da8c5497831674c604add87d22b023dac7b5096233923dac6f90e0a1ed460d4aaf8b4e0e623dacadd0f6a226c47b86f931765ffc32d86dd17f216343b783b50df22b04bff8bf9082662ec2c698c30e061c143638c0b2fae30d41f485a70192536461485a92f7a468c7bf96d307e51ed656e87b493a72a8c1ed8aae8f6b274c5e093012ffe528c0fa841310c662ec32d875319ca16fc37c8c0b0d1611b43da978f0926299412f80a70cda0aa456083c3268e2ee23dac86308da1ed4c434bc18df22fe2564c3e129b1274ebff98bb0cb61d4c2df86f9318e16344ea89d318e65ddc62e8bc107c21a2c56494d9115a31bc23592c495bb5ffcc5d865b0ea633942df86f90e0a1b7436289051202218c8f087ab096263343b798c715ba16344ea89d318ba31cc345977717820f8456488ad319e0e72564c26915912b7632d85bf18ce3254667846d31962f449a38adcb19b62ec3b698cd2ffe62ec32d86f917f25e5460558d184c20e22c67c17508d6160ac66c6f90e0a306ac65c9f913ee5ddac64c2692f0d631e38286f93176162460d58c58b12162c63356b98a82530c0a2960d00fe5ae419358c38e0a1be467298bb0d7e1a4caaa92950b2630d46058c1b158203243479372b18322e42c4924cb17f104c7805743ae8615dac5ec5992842220cc58c86d283d616e38e985a8d6712fc209858709f10e663aa868b08da22b441e89050d660e62aabc4132aae528ab6ed6dd0a4d47fe3aa82df23fe495a672d8bb19ca1be4b88c7991899339637c8c0b317e1be45dc98b119ca62ecc5e97ff0cb61d4c2df86f90e0a1b144dc89b5183662ac61a978108e2226c93b971114c962fe37c870518365ffcc5d98bd04d2196c3a985bf317e601ec039780b17f3394c5886f90d8a62ac61a58bd8df22b02c5dc6f90dfe314a9dac71927695c461e198a099cb1be437f8ce515f23394c5886ff0df21c146758c8b197a3454bf68d1a9a2b5a34b884ce5b1621be43828d1518ce3394bf68cceb127542c8ecc0f50971339638286f919ca162c2378c950d022b742ce97ff0cb61d4c2df86f90e0a1b74363941f10d249d48f087ab071215cc8ec876f04be05d45e883b5076161ce2cc93789a2b624cc5886f91a2a1634bf68c729a2b62c468a98932ffe196c37c98bb194e31cc340846d0826596c430885f1146219c95886011a224fb4b4e859330e562eebf698b09a2b624cc5886f92fda3452c5cc8632ccd624ebff86f93172226c431989317f162e637c9781181562c637c8c54b127104cb335473a3c21eaca39839cafff1be43818c3f2ffe1c143818c14afff624c3cb97feb14319e4c5057ff8d7e1c0cc4998b12ffd62de2ce9781019262d644d886d28b962c63ce8c43187a1a5496593ed2aca55541ea8593157630146118c2f0d1e11c445c80c92762226c44c8433101e22042ff929b043e2ddc15e88e304d22ecabffd8930e065ffc3cb8c42b1435cf496857ffb1261c0c61d97ff0d261e7461e57ff8d7e6284617878d0b2616b460297ff1845628635f9554b12b1a4caaa57ed8d8a1afc2d597ed2aa95a369be941e9a4b1e6c69248df8b2e5a3446f58938e061bfc6204ad98d021a0c56c4cd5986a18246174cd399aa33943018cdc98cb334c632587b983230543048c1ab0c3181c3008d28b0bb158437b874ab08b4dfc78458438d265f9e38f9554af8b4744a6c57bb83ee55723dac27d0925185e3da8616aabb2044aae94a2aed3118c22552f18cda4bc2b95d6732e555d9607882d6adff5284a8056e381360632b4bc12d0a19548616d86f111b551fe12981f12489519643684aca5db08f497654558cd24c7e3798772a4c3119c020804d01ce4b82718c7250709258e07682d691d749844b1418b8316315c4128bbd0796481c62189c513920e9461c928725121de45fe8c1f0cd2161cb7f8c50874b5f14475418b904a2ef47188c3903121ccc1999461070e5a5c7188c39181e20945de8ac503120ccc06483e328ca0fd47ad8279013e062c1d283b29c63303c5798bfd08da19843a98825177a1ccc199858b263e0e1cb4b8b27158a0f8ca3283f5030a476c7188a6924ee23dca1b531f95e62ff46078825177a0ccca3f930105ca0f142c5846d0cc21b7c3a98ac52f4e29a493b85bf0b821adc6218c4b0e06515444c88770f3a3144c2f84b720264c7aa2ac9c9138a4c942ba859502ea5154616547f95e62ff42c58c0f113651fc26084bf185a607460f547f8b3a4c92a32c333158a0fd406980c907c63d6aa01c3f507652bce2588af2a63f47bc60f82e5078a0ca419581f502325194621866723e65f9c2049769187147be1e2812f0e0a501a579c79d18a122be26085952649209608184e507221c443998333183e47bc1c39697164e1b944578c572ec6) (q (ReplayFast.packedGroup 6 0x32434796af03b605d4b5f887514b9229e13386f909ca0c7c35f8bb7312a2ec243ac2612e3a50a43a0cc95114d0d163f882670b121be445a879d2ffe196c1e186dd026e166494d8ce5110621fc443887d260249d443a87ab1056239cbce97470ede04641da8741068a30223a0c36d0e765b3c19343458d7e0c7c98583d50d261be41e1870f04ce151cbff86dd068a1d0410f8603096217ec62c48b58df21fc43ce97ff0cb60c7c35f82670b7e2dec3499895252a164c45a896916de259c5ba8a9719ca4f1c5b682610cd64b4452548b5863e1afc37c87f10f3a22d45bd47f1863e1afc13383c3097a1be42a397ff0dfe30345bf87f10b461a3cb1f8c490d2a5554c5e8c36916b0fb498548a7863e4f7c6384865a45208da382c6090c0631121e1c6ff078630ac35f831f0df2099cbff83c30f3a309c94a98950b26308467284b117dd123e3828b7a87870c7c37c8267078616b49f695650f3a263c24797ff0d8a2dec4328c452d5e229c45a8bf724ea62acbc08c3287870c7c4c7848f0df25ffc37f86dd0d7e559455586090b5a1e449f6878d07aa2bcc5bf8c0d18920324af391df03ea0afc9ad83c32ce92bce18f86f904ce123c37f97ff131e559455586c50b5a4fb457984e5179a2f7cc1888a711762f0c96198ab283e2f72579c6530b7e2da45c687032c922e7a555c6ff189d263e18f86f9156e48243f84845975e13945b9470589ca2eda35ac4e51555123e4c78845063e1ad41f586f92ffe1afc57993e7091e3084c4a8704891f1be43ce831f2aca16b4bff82670d8a30cc06498ab091e2fdc2c284130b1a034c7be52ed80924bb2579caf327cf2adc904d5650f3a2afa579c65b0b7e2bccab28c6f0f3a2eda637c65b0b7e1c0a579c703175d263e4228c01063e1be4ab288658f3a3022422c31f0d6a0facbff85bf0dfe2eec6158ac3181a559462786530e065fb461b47038eb21c0a35ac6b5063e1be435f87910b5a4c2c382c79d184d1ad618f86bf0f2216b437f8c2a8bab104430785d4878305eca3686bb0ae109ae260817b0aed099e42297ff0782196c133831f0df216fc38286bf175a09ac6098ab50ea61e7460c92950b261ad2135c70507820c7c37c86bf312a09aa422c70517fd1f7e43285768e07167435ac17b08e2632441e889b077f51e435d857685c305ec23892090fbe49d48f085770d764a5a133c6b504ce0c7c38286bf312a3062133c26707821be4382826b8f3a3062133d7ff0782196c1e2831f07221be42df87030e0a0bd436e86c70d7e1a4cab2878f0f1a238c2c996b92da61d4c609898b131e2ad46088b7117fe1c3c26081370d1e11c40648efd0eda4c9444d889910da22b463788dd095a099c13583bf05c210dc4224865913e1f8c0ed46b58df21e741e0c6ff0e0a307218fc7050782307c57986b50b1a0c7c43283c1181d2bce1e086f90d6a2bcc5fe53c78ea6601a8bac3bb14d1210e064977f0b3a62d23a8c5bf310d1ad61e086ff18ad123e38187052b3a5ecc421431fa78e4f9c24783c10df25ffc38286dd063e1ad49d38c1f082612fc2c5873909e262e443c46b58c06312a18fd7ff0df2180c1e08c4b28a20c7c1e08c38863f1a4435a97e3091e4f9c9d3858d2ffe104c38187050d7e1a442fc959d2f064c241e086f90d8a1cec39c857d22ea46bc31d864d063e09540b8918d25ca57743a846b5891e4f9c9d3858d2ffe1afc1e086f90b2616a435a8c2ca8a30f043828c1ea7cf12c49e3c6f907821c0cc48527b8e1e4f1a69acbe909ca2e9a519c59d1a3d1ad62a3870f27cd129e073927a891f5ffc1e086ff0df2182469c84b1191e197466087050d7e180c69a930919de16fc362848f094e5e54430885f114621dc35a8afd04c25fba35ac6b52ac5129e10f85871a3e551c5f4875904c62bf41ee9458891f0f0437f86f92ffe182469c84b1191e3304236870519de104c32e86bf0c0634d49848691146628dc543866d0d52094c97284a7091e029c1e681e1256304ac0d644a78dfe0f0457e868f08da1afc37c97ff256210cc42f88670192129a958c6030c1234e469a869128a12196bff865d256222c44329794a74f4e9c9efc6bf0d2a5e1c9ef98bb2ac24fb42c98ba92ffe196c3a985bf02f65e6444d8beb31922ac2c5dc6ff17f555869d392cb2ac20facc5d93df0df22fbc5b68ab10a8e62f45f558bb8d7e1a54bc3d55517e14f7e3828beca74f2ff41e0c6f90f2e0f042d392698dfe3032912c59f0b4a330a637c2612f0e304a542c28901be0a1a1e0c6f90dfe31bc3cd8c4f18de0f0437f8a851775339640891bf11361ce498092b0950b1be4637870b0dfe2a1448294b515852a1663786ff158631bc37c86ff181a1a2c672870b0eaa5ffc36194b5120624044409275150a2fec9ef8a672d7e05d4b898c37244a55bc9d39268a7bf2fec38594b5120622041f4880f0eaa16fc32f82612f0e50a461b82bf244a55bc9ce93a7a78e1a448a04a85a6021be4bff85bf0dfe1b1c35f865d10224e9c61b97f710da11b40649277095a4f7c54258878cbe49dabf1c6c52a8d2aa6345868d1551551e0c497e327710f0637c8797078148965fd956f1855210e36286bf2a8d0f0637c870b0dfe210c36283c12ffe0f843c1890123c216fc561884104d230dc1ce817523da2fec32e83991819210e34687f18dfe2b0a263c15903be) (ReplayFast.packedGroup 6 0x1b5c3618a4907a6148c1968197024e06849a984a712f92d1612988c6949353a4c658df5310e0f142848a49248e4a4cbfe4a49ab622c9a284c07500e20b3213ec5c90b9a630cad398c301e2632c6fa988724021b2c31f86470c921b5c31b836304fa14241f982cd2bba5982284c0f1032614241f9427d87aa0afc32386d50c921b5c2de85c900ea0b241f98d411c0e597c1d885832772067c0ce8d612b6229245aa8b5b168a2a54331827d0d12515c59a58d7acbe0ec2c6ace291c060a046ae58cb807e37d4365863f0c8e1b5c2e386370b9a630c12b8217118e0d8cb3083f2a3bf11c48ef58c3b1964802163c24b01c20b1ac43c6cb0d86621c3a498c29c6b382c2f68e34b1a703bc042530f8c9218dc1518b27261e29a2c68c49b08554b762e385cd007e095c96e8216889717242e5852f0895631e2f686169be737cc2e98e12b187171cc6198c6b19f1414c1258c38b92630ac66c6cb0dae0b24463897cb19718fc31b86a8b10f480431f8637310e1aa2987c3bd261d621ec4385c93186621c2e398c78b925d1c69558c39896180c62a58bd99c6180c6765887a40218dc4e492f784624bdc07a9146a9d317242e695a729d15716ae28dd8b09b066c0c79352b00f192431b82a50592231ab76d6ed1a595f8e01b82471c1d3256323863719295e8e2e685cb3099569607084c6a7ff18dcad25201afc6314431b920106f651ecbd15201afc63144c0393ff2f460df44e489c5269248049775807964e56acc0385c71886621c53458bbb10e2c9ac5ccd9509da3882c5ac6370d86067c3ba588783ee381a292c57d18ae149460f57e38c6e1b0c3b997e2b09b568495a582588ce591ac03c5c70b92310c3008c4aafff2b141608a68affb065c09481a126a55f8ebc396d68527171c2e682932f63095c10b56df89825b7abd1cc550f3a315abccd89118a904860048120abcb0434af257878d961b0c3a455cdab9a386abbec303060a44a2bafc73107d64ec2b5cc5c72d715d6e1309824ae8f312c3018c42ae3b132c2a886fd0a1d52662ac9498ae2318f432286a8adaf315c628879d18a95b4e3cb971099cf339c67556cf88de11c45f556b989961c04a5d56af81e2404a973c46925cd5a7e55c82c114b908be017822f0891551e2659546ad231e644d645538aa61d1a18ec31d070947c6bad91f0ad171afc3629560aca75fc425c563f8d2a1c9cbc156318cc66342af3cbb717761e745dc559d84aa4912ab0c04f00a6150a65dccbb2ee6567265dd5612b3a32ec2d285a7193532ee65d97731a1132ee2d18cba9fd7146c7f5431186da0c42aced56117c6169c5e443c38dea0f0aab0d5611792168cb248bd2aac330242d19773184d551e37b94baa8f30f84a5a91e3252d07661f481d891cb1c94472498d931a264404251e7820a479aa36c0532c615166326863d3099514695996d705794ba697488a6a84f058ca4b462b92024784481881b120a201c980865f04c60b741db86ef03ee520492b828706122a1418785db08b609344af42bb89825d3215ac2bb0c560ad215bc689056d4fae38a969ea7cf225435b9324a7bf0f6cbc253c78b4604dc83353bf8b464efa9d8c5ad0f214e9e1ec94269ccb16acb6544ad88e222bc9be84ac8743165c260969f1cca0e84480862b0f054c4e38a85a50f05229e38c88a6a5a3099c3af864708fa5e8a94fc3b5076e594a94dc7130f0549a634a822f2d15497eaa59229a3c65362904c4bf27d5477e2ce8572a06f16fcbfe4f5984d250a498991d2992b02d424f4c718d5e61f23dac2690f6931be330858b2ef9316694f81de97bf4b2c1194bdd8cba1b9c579c58b0edd0ade1eb931d04424c4c15b48d985ba51f41dc86eb11b1033634885c90cce0332555c2f104ee0eca4c7cf6721ba06dc82348e784ce0cbc1958259281523267ac81b7206d22d62108512914f1a1c92f487588e25a423f8c09500611d063af975e8dff0f842d387828df31a1c21c85c11191148e133803f007a0cb20c5c18b17010d161a28b7887871c9c34a969d2f6217ea1a2c4e51769099e1a2852324d2148c133431f9e5a073c80b42678df2099c1e18547097a0c7cbff86ff0e82168c3f84741986e16ac9f68c48868b148c18f83450d7e099c1e184bd0df2151cbff86ff0e824a542c98ce510ea1fc425886ff274e320243ac6ff0a4630323a0cc0d0b3212f42a387f118921a543a0948f11365dac5dd47f18d0e58fa3a0c4710eae1a54a478c4f0b7e194c34088ad158609a45dd4523868a1be43ce87412ffe196c18f82670dba148c6048abf178231bc1da96b3176d148ebff86f9068a1e743a0826707861664672831f0a4612c45f545238b32339425e870f0a8e5e7423888992762220421c852309622fd23a0c7f12ffe0c7c35f8267078612f437c870f0a8e21d4c4a929517622ae4601859301921a3cb1f8c310e82220c29147418df21a3cbff82670786151c25e831f0d7e4a542c9963f04d24c2c1ea98950d261d4c2df880f2f1e1d0415c4875863e5fb461947f1863e1afc47183eb186616ac3c84345863e1afc37c87f10ea61e7445a834510ea300cc4a8c0890eb0f0c09b8267063e1be4bff86bf0b465eb444192bb114e21d46198abf2aaa5abc34a8c4490eb0c7c35f83c304ce168c37c81372f5a221c3f188832576203cbff85bf0d2662549858ab907aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1494710877f08a2058c1c997011c26012401a80d7028a157473581571a691dfe07a825b17b9149629280d501be036c71545259c2608fc0b18393009200d43bf87d90f66055c2928e6a8eff004472e83931c26012401a93590c92055c73595ef07da4ee41c3443582c60e4c70984351c420abc6bd813f004a034a21ac0111cba0e4c1fa84350d9618fc3c6401187aa00443bf83e904f91dfe365863f0f1d0046709863f07aa058c1c986cb0f1e09f43bf8e6f1ce24bdc3fc88550b9653dc73485ed2a460044b12843c886b0e4c21a4d35ab721eca21ac16304b60e3436593c901ea4d24a8c852d02850e4e70986cb0c7e10d41a78e5d1a6a0e4c0a981571bce16d47354393869e397419987f9006a171c2e694cb2b7239c497b959b2a6a079c6fe803f2b56096410b831b27ee391c1c98d7b01b6035cb304393809e17242e595e51ba20e4c5da85ed1cd214d42275535aa6a5d1e0688d7aacc3355ca5e8e20a997532cadcc2431ce1532e06a804926b31ecc3ecd2f71ce110d61998e1300921fe43ec80350d961b5c36885c90d8636fc0a580f90272145c98c8e21047e56e473795c500fa035407493590f6635ec73482af086a532aae2d5c50b6e57766bd81b71bcd57162db8de7035e4e5c6e855b98a2e17242e5851d0a4239acbb48e68a6334c640db81d11bce16dc737559b8092090c3d954c18092011c70983531b7d4c669498d7aa61f252c22b80f528da39a297dc09301aa033a97bc4511296115c2258e68a4031b5c3618293065633f26f9c18f020a37ca733c333067650146df4e2b9af638ac6ab4df9833e391a6fac73b1ce11e561ea87949be7013c9a94d7384820cec1114d359cde1e563ca877f04f934ce61781f714b934ae06c80e11ae534a601e984c941700f45054d25ada634946944ced8c0618046264cdb8d4231325c8cb91035e06c46b342358b9217341298234972336c40e18d6a95bf00f42e685cb0136041c0184a4985be098cc3145258ab2051213ec27d1ad21494bc34a239a6a33ba4baccef19d21e74676452584fa171c2e5852514462b7c5c896d7096229244ba808108552e462b0934895bf1b2c36198252c8e1d1c0408083071928de0408083070928b6bff8c5094471494915852504fa1b2c36180810106119c3a3838c93bf277c6f449758c7e18dc9a48974941f115c22a8e7e93bf376c2f68df09297116c22e8e6a8a4b277c13e852512960c760b4831c8a4b149431f863725f5282ebfe924693d717242e6959a9297149413e863f0c6e1aa412d8df528f6172413e85cd0c6e149431f86a904b608d44ef82930d964f244a585c70b961b0c4f58a0f0e8e5d1c6958d33141637cc2f68a17889239a2507c5c904fa173431b85250c7e1aa412d823513be0a4c07a86cb2792252c2e381712e0254641918a23046249b46f9946d145a17b44ffce690ba637fa4f5c6370a4a18fc35480f504b609f436593c9129627ac0b897012a320c8c118926d149227fa4f5c6cb0daa1b0c288874713d5282e2e98e0109da36424efc9df12961b2c2e385c90d861d1cba38c5493d7171c2e498bd19b5277e292827d0d9618fc32386d50b8e18dc2e685cb0d8615140b88adf0d521dd425893c9096e16cc12d97010afa54641918a23046215640188a3713fe282c4ef89eb142e1ba42098a0e95bf149413e8a4982e218fc31b856112eb5c04354494b8b9209f42e686370a4a18fc354825b046a386c36593c901ea39c436a86c3129648bc6d589750a2239fc2768b9115bd25d631b863f0d52096c0b88a48929725d45168221129537d636586c326320e1a6e6c25b2cd136beadc8d8e8a4b09f40c58c55269217246258c510b8e310c30086470daa18dc36185610b661dcc2928e829b3757146f849d993b2315a6b4c18b18a93506c5c8e2499c7192436b98d69723338c1108b9097bb058ca8c963a96b72ef41eb8b8096ab2024144497da902602caa544a78b8e1734bd8427da7fe315c253827d310e171c6218a6912fa56acc5d497d939209f44be9200894f18fc32386d70c6e27244e2966104fa48044e484a712fb0ddc1bc8a48894f2ef44e4827d310e480432486372b565d8c72c897d1bae0664253497db10e2ef4bb18e5904fa56ac4e492010c9218dc4be8df1033e129a4bed88704fa06cc0d78e67069e3722253c2a512fa129a524c9c525c9129e13e988724021b2c32486d70c6e56ac25382a5300e4aa40b183f306d5129e1e984a718ad25f631b92f6894f276472c427db196129c4be8df50dae1b0c4e2827d065a0f3409781a114d2307cbd1989f31a90aee6d78d69036e372a13ecb27138a171c62198cb04fa129c4be8df5057629241e98a692cbe07dc6ec8db3035e3732524c6d50c921b5c31b85cd0b960a940d080b30332530215dcb2718ae1d4c2e38c430dce27142e48c4b3196129c4be83b51bea192431b85cd0b96292415280bd079202cc5fe8bbd2f4600c416e8c39027a2f7461682bb11e9292659389c50b8e310cc65827d094e25f46fa83d314d2597c0fb8dd91b9a06c49bf8d6c92fb1b5c2e386c30652310c9878c56894f632c6fa86490dae171c31b86c329d2129c1948c4318ae27145938d9b020a49b44be8df903ee29a405982a892fb2c9c4e2863f0c8e1b5c31b9763077a2ef4b308a68894f129c1e49201319a129ec658df50d96) (ReplayFast.packedGroup 6 0x362c1198255029e365a5eec10d027e063c6c9835b1b3d2d5e08c8adf8b72143a522c14b307110fe21a843f1a92072c2db8d5e887f1194b2386d50d8616e40c7850e81971154b1640898b8e172c23284352c8e10ac6a584810066022406b80ab0f861efc3e580cb0fa2212426f80451be2115c50b8deb319e363ca808db1087e377c0aa824f0f6d10fe21f89eb86a627aa21fcdf108ae10cc4ef8ddb087e0acc28b94c31bc9285e22b87fb008a1b5436185452bfa143c6ef95d71bb20924b418db1020a479cb1d833306a63794aa48dda929739ec28f8dc492270eec3b74911897a13e2409c6d50b8e172c361842f0856119c28747f1825234a23f7d6d304f9004636a86cb0a7e39d40088e7a8fb35b4c49544358b8e172c23298d0858b371c162851b0a3a3702162ce730a42370a07fc161292d0036027810d001900467418dc50e72147c5ab4007800e368407f8dd10022063c6f34011802239bc16281bf1af5004607f8dd1058a35ec00885b52c0a379c0db8dbe858b01340038da115be374407fc0110b7216cc21a8de680230b146f3801101fe3742008ce6b058a379c0ad80071b4211440cb81951af6391c6ab80d900220224b3b80a8858b001c6d086490dae063c0ce83b10d9618fc16285b71cba1e341f947959a0a1f043f280dd03bd175636586d50b7b013c029853e8abb0134a264525820a49b2228c04d15bd03f62e485cb089d004613d8285050637f42538e20801b17342e5803b0fe1001e0088e3302aa046401a86d70d8603f40038dd101f6003417a832d023e48043e98e2108a235ec02280db2542070c3ec8dbe88a303a40038dd101f60044719800d05ea046436b86c3065a03f42e495270666484c70984511bce0aac7334451800e374407d80111c66003417a81190dae1b0c1968155023e1f3c3f2920125be388207fc1b126fe35ea006c0071ba203ec0088e3302aa003408f87d5106603f407f43718e760dd20fcc08b01be02a2006c0071ba2004471980fd02aa046401a85c70b9217342e58305060637f472392010432086c14f8e21010639c413d8d5701be340400687c2800f004471980071bce07e418181931c8d07e600881190c8e1b5436b86370b9a172c36181f91aae11446fe832d06e2391c717828512262444ad08e6d0a26127c5238a450b0e290a228c0071bce07e400881190c92171c31b85cd2402114410d8193054d114600886d702321b0c1958371800e252a0fcc0070322379a003c00701b24ea46bd40fd849e39c2003c0111c6605540ef80111c66055408c8d3f0b7a1f9c41780071bfa4804710824b01fa0bd407fcdf506e903f60088e3302324804710824b02aa00d42e385c90b9a172c10c8e7101060036b048a16800f1f9c41787e50fde1f3c0aa8035048e0c14b3c811f06ea0dc4003800d01fe03f438886e30f6e07e40fd87eb0cbe22a42ea43938b6615f204dc24d2c11004600887c1013638842928de701c20e4c2ae8450872703bc0748d571af60e4c3bfc089015115766f38e2127fe18fc31b855d1aae06647368e470eda39c435486a1189d157607083931025149604d8e2108a200443e080f3032606447238d570506037c05480870112033c6bd42c58d9618fc2db87951cdd026e22880110f9e171c2e6809b1aae00ec04a94bd033237f472383070322379c0a9811f01ee03e4936804f1b7d026e3bf80110f82026c6bd8089015209ec292409b8efe157422880110f9e0134162809b17ba379c0a994ff023e09ec07b850924d92f7636586d70d8605b42dc92170e8e4aa23bfc0f508a2035c3bf455d88a20bd4ad58dfd060e391c2ae80dd1297064c6f3455d81ea114400887c10aba204e05480890eff4e5c6bd455d85ea56ac6fe8e710492157401a827b03ee373434c877f029205c4735894b0e7218623bfc2f52b5637f41838e4704b609ec6e6869903ee39c412484510aba00d431b92a90e66064c6f381530c324c3c9ff823088a311443bf8de70022374407d87cf1a6a047a228c0110f8237442288d5717ba204c7104d3582ae16e47354bdd81be0e4c68048138efe379c17a816d255216e49a4477f9ba211446ab80110f82341413d83931c42149612d956888a3374429284508abb0124a6089eb1c2514962928e210aba37e407d80110f9e047c17a83072b5637f22aec16d01de00ec00887ef02ae052c7358dbf08d2487497a8e1304b237f40cf8e4704fe5782292c03b01f600443e7825b0a4a047c0ab814b1cd636fc23492f48a4b17342e394bd1bfa0c1c6fc44519bce3744a7581b11af510d60da8e6e8727171c2e6827b0502538c6fe42c5809a096c00887c10b8e173401f95ab042e52f417a827b1aae53fc680814b1ba257946df40118022024e12a88c68023024c70980111b7e052cadc803500920e4c3d980d501865d1a049c2c51aae00ec70980111b7e052cadc803500920e4c3d981190daa1b5c98c8e2101c2036c6f38d7b009a024c0c895d8872717242e584511ce2115c50b42c5802236fc16280e901e65772162ce13002236fcadc83931c42037c40995c51cde071c0dd8dd11bce064c723828305890e4e00893191b7d00461c981630a4a388407a80111aae15746bd80cf004a04fa008c0111cba10d42928e210efe384c3fc85c70b9a52f46fe81e7047a089473885ed08c239a22aec0111cba)) (q (ReplayFast.packedGroup 6 0x3646b08d4324c248041968d531a9a0c1425885610159001600380c1304a137c0028b53319e204c24087c9108e1644258800701826094365863f0b6615843c687ee800b001c5a585c9178e1ecc00292411ab100165e387b3094e02240a980070182119cc6788130902609426f804116a258cc0558087000a0024446852b03761efc027844b24da04346e947bf8b9249043df452b8182001c2e4852b24824ea46e9452b9afa14ac6c24bc7800e0304c67881316961204c1284df011235845a896331bae4ea46c447b3809602240a98035000e0304c678813169603d4240982509be119c0208457094e29143d9888d0f9e002409280ab05ea351c67e804f1a9a4b84b3c8d52894f001c0608b4b01ea119c020824f0486129c6a996151a9d129e00380c1319e204c240808928de09ec2538b451e752d4e00380c1319e204c5a58481304a137c0448da71aba3a0c065815301ba39d4025845716a602aca37800904f62d1444684a71e752d4e00380c1319e2d2c0448d5d01ba369c0a996768197032c0034b5181ba53e4a509620969710d40034adf88ae4a82505c1250f9e583a4f5c1591c1d231e2e385cd1c1252f479d488f942e27acae047d18b8e1724304860714311496027852481830224003843501821f4406e87f1a6fe350a3e8c007008210d436a86c308ca591c287812d02522b7c09f83330b9617340278031010e171c2158481011217243e8805f02b6231c6ad95d706a649040558e011c2e531c3e181e72f111f460038041086a1b5436184652c8e143c0948adf0182172c2e6804f0062021c2e3842b0902137c3e884511b1235fc6a1960d08ba02ac28b888f0a911f460038041009e10d49bf93528183001c23296470daa1b0c28781290b9617340208adf009e171c2158481282a137c21a80890b92030450593531c5e086cb0685170fa21fc49208a0e8fe31fc406c8045169658cc3e187b702b6231cb8d81bd1cc12d2e3f88d611ab635340ad8b5095bf001c23296470daa1b0c28794150b8e172c2158435008219242e68adf01822d2c10d907d2ffa539a5a5c08901b2172400384652b7e499c5078b532b82591c26f84350fe22d2c6b08d5b1a8e35646a6851f16a309243dc4b4b800e10d43f8808901b2171c2e5846508561204b1987c30fa21eda56fc5c9000e1194adf92672c8e1b54361850f025204b4a0a84df086a02242e385cd169611440cb8adf1c5e086a5a5c089000e10d4232964709be1b54361850f0b9256fc9338a0f169601042e38b5115be41f49a94b518112037401985c9000e1194adf92672b82171c2e5842b090210d402085cd009a03a40188085010e08ec5a84b4b9a86351c2288b4a96af038406e8d5096a32d4c5a84a0f941e39cc22e8e7896a7056c0a68dc296a31ecc3e080ab1a8e2d2e0d78d4895bf1fc4ae08d891afe35b46a18d671afa11740ad824901ba29ce28f87b8942f012c0248e149297252c73a48c782b6056471b47f1806e00cc6a647d18476231c79d47cb9cfe57a473c47bf9b92115c6e040ad8b922d2c3e58ced0c122d42044c089000e1b542e385cb0d861efc6b5804d08ca10d407496470856352c26f84811be21fc43e8827b142e37ac28784512bae372c6ef808b015a53ea447c7c5111d285e3e88df100821b2c31f86490c6e1b0cc6795ad1bbe1d24900873b1bba1aa466d47d19be21b2c31f85c70c6e17343618217094e09646ee86a91bbe1d2435087d08fe303a421a8dd90fe2633c495d39703491fc66f885c70b96119421584812c8e137c21a8d4b01d2013402086d50b921b0c6f5850f26921ce42288dcb0962022c9208c4d282a04b435087cb010a3774129825b13be377c69094fb03ee02b6056888a8fa31cec62647bf8b721efa3e5c5c916a62d2a3dfd349000e1b2c31f86d50b8e172c232842b245616dc25893f119ee1e3413e85c70b923494b69892b1cfa3a1439c8ced1a61022600380890f7e1f2c23296468f971b543618adf000e10d406080411be6001cc6785c924821b54365853f018216dc16289970fe11efe2e492411bd2128c6f785c70b9611942158481086a352cb1987c30fa2591c26f86d50d861efc6c7850f034a5404b028db08f7f10d42329647319e37ac6a580d70066285c6f84089800e172404487bf248237a23dfc0070b8e172c23284352c8e10ac24080cb1ab2137c06086d50d861efc6e0804f0fe22b7a3dfd6330f861f440e195011ba6063c6d1443f996229cc1dd8bc6819717249204089800e032c04441678daa1b0c28740cb8daa1b0c232964715be059cc6787bf08ca591c21a843301820104065843f031e04a4097935300da1b2c3618747071d10fe2e48e1d1c7e2d1471a812913ca34a2065d8cf141e10fc2e385cb08ca10ac24096330f821f0c06b80332c8e011402085cd0f964bd4463812f04323cec3d980cb029e370a3e5c045018201b411d87b30196053c6e181051a511efe21f85c70b96119421584812c661efc3e594ed0f861f443e080d70066591c26f8045018217242e682b1055e2d5cae6823304aa094411d8e3f1c0e032cb3c8e7f319e36aa5abc4652c8e1b543618457049a1ecc5ab8435008217242e68bdd1a0a013c9a981051b26367c1ad82389a0b1194b23843500823414c67812926a6014470b81511b692f760a48bdd031e34162e485cd1b26) (q (ReplayFast.packedGroup 6 0x26d2694d31112a201049b1876304622684335866d1302349665889169a435a4403a8019066649143b1803b007e01043cb8931136a12c49b18955046226044d089a70cda104c1108509122e444c76282812271341616d89fa99f316243748661249a2042658c4130b1a32c2656c7171959336e3358230998b1bcc1da877694930f6c1dd8a48996350dc97c91dc995b098c8ff4a45808e2912636c6670bc5318639e873b23792f7601e8041260d2f1e2cb9440974356a48ee4b57807e010438086670bcd27ee2df89fa96a719849d64b518396070c80d4b4b9e62071c77b47b38f6662925a3c03d0082099c29186d90a25286635f86cd0a2527fe83d94b1202127ae0bd8889ab4615c2429d0f52ece3eb2427c6790549211e2b086f70e8d204e2df87b110024cf23fad481076e4c523dfc2dd0de2163433087be8fe31cc413382e30e811fbe2c6939e8f93104c8ee47bf87724adc1cd466f8df619ba3d9c26705c65f822c8c5a50b4e27822aec0e9097114ae22f988889ff53c4afa44a7958a112e1f08aa6886b157c0d2979b31a5105e92384ff0a0e1b6a11ac3051fb103f638d950481975d2ca4040898cba562a02ec007000a102436a86d70b8e1734361808900ba36c40cd8191033e37146c58513022e36ec27782c51ace036c6db8dc9297a36cc90a85d32bb5030639f929c815b2c943cb8b2280bb001c044805d033602b40ca8dcb172217342e394bd000a10240cd8d9b0dae065432481a10762378c31b86c30eea17245a282c50012277c0938bb5168e0ee469140ad81120174003819b018101760448007000a102436a86c300ba06440cc8d8f1bda144c27780ad0183377406d94eb1ad502b60038de31b1e022400284090dae171c2e686c3297a3764197823480bb022400386d50dae045c16284350b721b5c044805d0196105c225819f0daa1b0c2e685c7297a485400284090a2202b473f8da51c02394473d85d3060e56f2056c5cd0112171ca5e86d5000a10243618511018203f40568da71b2257546d584e7198902b600284090b8e13b40568e791c9637fc4ff95da815b03e4056444b800e10d65c88dca882f17342e394bd0daa001420486c30a22001c36b8191033237ac6c78dd91bc60cbc2768235860e366c59c40cb8112035436a86d7058a4e5c08b405d800e01746f58d8f01f200246f480ad8a3e08d202ec0890daa1b5c0c88117058a01740658d7f0a3e02b2065c51701b6389407e851f1c4502b60568d7c80bb017406580db1ac603e411a8d7e858b00ec2e685cb0ab908d602e800509da4972065c005081238946ca8d4101f24972060c6cb0daa032a044c08901be001c00284090c8e18dc2e480c1046a16e407e85b31b6237746f48ded1bde2d14290848913be127c63642358d961b542d980090a85030636586d50182032e004853e8183022406f8007000a102436a86c301fa08d420b80c11b6216dc16280cb1b89105e00285c91bd638942db8b45058a39eca63848918d908d600284090243191c31b849e8183037c06b800700b2017400285c70b9203046ee8de9168a0fe428f89df087a31b467c8853082622242a440c1800a1024365863f0c8e1b5436185b7058a1e342be850b04fa03047408d83000a489409084ed08a2369a090c005038e48942738dd48197142c060c48909ce3182056c0fd08c256fa044cd47011203540e381d11a924e5c6a140899abe001c2db8d4a800f001c06e80d90fe1001e2e680070b92569c06c92fb011235fc0048d7d000a001c6c485cd0b8e52f46b685d30d9617243618d6f0bda02b43a38d20815b1ce46c4408981b24bec0048d7d000a001c6c485cd0b8e52f46b685d3007603542e48469015a359c0448d6f0bda286497094e91aea0cec5d040ad88d2001406c92fb001235f41fc80071b1217342e394bd1ada174c01d805d01aa1b2c2e4804f02ca4b840428d7504a635bc2f68cad0136213c20b8481097216cc94a885b1b0a09f42d0843c8137079c02e805b0ffa1fd445282272bd60dbc30a408980a208d497094e8810f1c5c16f83a0801317242e58caa800f34aca758b56800b02240048153006a001400380c1319e204c240982509be10d45ab81210196021c3f287e7015a354404d8d58810f02240038435000a2d5c04341218112001c06098cf086a00145ab800902a6204c240982509be3584b0780ad8f821f3c09080aa810f00240a981de8013001c06098250b9200242a892668013001c06098cf1b46001c06098cf1b56001c06098cf1026021c6cb84b30011021e22b8005000e0304c678d95049a10d46a280330112012c07089ea8013115c00280070182633c6ca824d086a3514044804b01c2204c24081dd008205c40048d63009a4b9c12c8d91050238440d2814d2bca362a004c0070182633c2338171008248746c985ed1a8a00146ca881309021724b1982af0f86250c3fd80852a4609640f38d90800b001c06098cf08ce010407a80051b56032c6d18009049e090c6cb96151b2500260448005000e0304c6780091b2e05645a58d4501ba00cc4098dab01ea1204b0487c32c6658846b193971b1900260448b4b000e0304c6780051a8a03740198467102636ac07a8481008249849708d63009e010c02996331b16368c3e1814d2a19001600380c1319e204c5a5982501121b5c361800501ba) (ReplayFast.packedGroup 6 0x244a4fac6430bf51bfe34586fe93df1b8ca2146b38dda1aca4e2c687276926f632e9556936b1664a104951876e254227ec4fd2bf126b61339216823f052c08f49a78e524ec24d0c67f15b1266e13397b6932b099ca03498d84ce4fea4c3c2672be5260613395428e0f099caa7432984ce0ca2197c267065d0cae133832a8d83099c38345078d821b0c36286bf0a0e0c524bcc75728ad259e1ee975091f71ba447d49618e364af24aec7532f1d255e1f4986c92a31bbcae34945879a5cf2000c151000124fe25a950692773214002493984ce55aa27ec6c509f924c632b965a823f03e408f40b7802a109c26882d308ea02dc24f49278982149ca2e886d1105247e1b5836302225b5248bc015031255fcb70462f8c6218bc3ab84bf2412605245bc6f30ee920de0d88f068f671afc362853e8d5b1c8c29f460788da031425445f1837a06e478445e586ae1b6a196c2670659154e296941a8a6f058caf894fd027e051429b95308a470b8c3989482844b01243d482248a130fe4229841889f7096419095872a3913ce38786810872181c23cc5f1116e12921ebc6f70a1d0ac6236868109490abe15882af22950f067a98f49055a3dd2168c7230dee154a143c65904c20b041434235a99a1c9418e407789f61ab42794075802a4832038c01500e101ce00a80f500e34b843a440418cce5a0201fc015009e4bca01ec6e90b124934b74403ba83e4df4b894019805211e4b9740178c6a191415440158032005c4988979002a148c16c86cf05c600fc1eb8966802b00ec4da8939002a271403a807300760e3439580170f660ed400c8979126209a441b80410dce196c01e876f11de22548fe9895252a266c2c983c0807b00544e2803d106d00fe01d80170f660ed400c8979126209a44da8015138a20dc02086e70cb6618c3ce89ad007b6254258899b0b16260201dc0410032005c00a9311046a00ec4e2893112ce1c7c16f83d7007a0db4b5289a70d2a522201ec2351262005c988896707ae0b7c1348015138a00ec41b80410dce196c0398071007a00fc03a8077064e0ed498e9863107a4aec5a393dd131a269c2c486952fce266a01dc0172622006400a89c5007626b211ac01912f1010600b8267007e01042f289a080cf0fb4965403b87da253200cc01704ce4c6a00bc509137a249c4c0803b122e24c44a883bd00760b44033807100ea005c16a82350a12006401f893b0582268448f860103ee1c7c4d391150d2a5d243c783d307d64912168c2d1126100ee0388075002e0b5401d803f127d0b460388075002e0b544938951007600fc49d898100ce26841688917127f19e4a2c82a49277005c4d64939935a14243ce89bc925b1bac1dc9852924f01c403b8017090212e2146c2c12d6908d600a89c4846306f40e7900a802f254400a80171389006e2608574802f01d40398231071e20dc4da893b1342196c146801712f2006cbe3866d3026245a00bc93b13420a343498073002e006403a8235134e4c242fc924507d64714175963d06c908d6498801900ea17a4119893904690a36498801900ea1c9c3958233134e08d64b3836f1259006e49886930eba006c393872b134e259c1eb823480371a4c3ae801b00ee5f1c11a89a7124e17e211ac93128fa09a449d89a1007a00fc34486032b6225f448b865b0b7e1d4c41e9301115a5b3423582350c9e0a34b88493b807e010463649398e560fac98148378a1226f2118c509137a20dc0209363134224e428482310cda01cc038807500ee34944c649398a12336c4c0492d84424432493d565088d247e49889a112a2245c4da89ad0c120b42487c269056d204e377946a846b08d48b483071fa90b46038803f00ea09ec16081f705a2446a284c50928aa01dc28480710cdf596425c4509926219bc4d0980912a220a4284801500e601c403a8077138a245c94081f71336243cbf8965709621afc4c688131301243e4da803f135a0b04304911a9027161cbee474f8cbe204a00ac015137a1d3c4d693210cde1d3c4d08829122e197c49882610b7e26b4334875500e601c403a80772cae26344c384132fde22a48ee947b12a11d3e4988015137a243cc04874e921f1a64038807505a91d3e3cd874f122e0f44b9a474f858219bc0398071007e010403a8077134226d44a888372cb207dc4c689810826445a319c6f30eed10ee13391f6846b0c0411a40158f320052033c03f00825db200acd21002a27d441b96d2802b3484039807100ea01dc4c68d3500ce34ac00a8041007a10ec133874f17ba1b64bf089a1133626541da86e7178d019e3cb8d351a4200f4020893f0c662d5c48f8067125a243c4a283bd0dee10ec5ee893a923f1d8c33682311a55019e3cb8067106e2582033c79700ce20dc49340678d1a1e5c3aa807300e200f4020807500ee09841de8067143a1bdc21d8bdd14022f1c5064067877a19842df80668c671e5c69a86611a421d8c3aa80411272255c4fb868d26c608c44f7866d0b7e247c13083bd00cf07dc4ae91dd0c6650dc47b880700ce22b2319c48309122d54319495d877a198445488b311461ec440488f50512121ca1b4067890a0a2200ac067002e005400d9866927f1b9c375895c927724ec5e3893e9a7f1a44bc94d35a6425a424aec95716ae2572694c6e90b366302690d6911a42259c6948d2b8f2e)))) (q (q (ReplayFast.packedGroup 6 0x9c4b254e13ac3e160c08581309c23096c12c82a09bd3126c21443d18b8210e492440cb9bd24a0455c85cf1c222ac430486530eae2acc23886812f922a2c8f485bf250e0f445538a3b04c6032a708cabb0c12194c3ab85bf08de38442c3858b156a2b0ca7791cf25120f2c5458a3b154e520413188a90f621a045594e119c221e745614e119576384c55a86090ca61b849638677147638442c985b30dfa11bcaad84090a1612ec2b7889b260253bca408a8a9c232aec7098ab508de38442a88ab70f362b149f68ab3157a16542794e119c262ad4708898b1bd1384e23786090ca61b84ac54e11a51216ec0ce93b29bd31e6c56246258c521894c0b4de784c6184441e839c9bbb2fdc1608ab09bb3167c2b84dcd8b8e1bd436d4dbfa90a46fa4dec6732d0126ee17183288f4f00d40a980e10f4d26ce1ef94b29357095c19449a5aa4224024cfc6f326465e0c3a3807388d201ca1cdc6bb07352666342929a93271624238803d2e7e188cb47498ba58e261631a878c92ef5f2c2ce8c0692cb0944bbc494f85821fd2497d607017d245e11697d2922b158442389138d9a50521d2c7572fd50c4601980391dbe3b3c39f8edc861b0e944d98311061a262c3748de910f221cc98088951226267c43089932f3a2612430c7230927156499f430d8dee158418689a505a2264c48a86eb0dee15843a985c10e321304249899f122622a43f582db12ca1c943a34493a70625fa186c753134a00e4002858b08de3744249898b10c2217c2b08895122e24bc4a786eb077225dc18689652a8e61cc4c9430d903600dc01a82db286a0c34260836d265e264a497c035282a607409784bb132614347f7856f24ce3faa48bc49310c623dc6e8898b0dee15842c586610ede1bac48ac94f2aa65052249c6610925244e01b80390cb63732488c6f70ac2243638f874a904303bc25c481f88ca12e2188c9b306221bdc2b089a513324f9492085611bde13341eb812d2c1a54f401b8985132610e4423874d0e4a0e144b28259026e4082404c259070913de23e961e862326cc1d289a509ee24344c589990dd220844a7881f12ee5dcc6b68993130a0ed425e8809062225fa40fc6e9007200d41dc8de7103e206c43d88f500ee244469585451326267c391933e904324346c889771042264c39184d30b524b14b638dbe90431ba43a985c1006e00e401a8719097a244443c887310ee4c043f588f505b20b7c4898965122a0dec9d29855133d13de4d285c10eda262c4cc86e90b1a25fcab789930e3212f41888977104213dc4a748218ea6379c16e882089ef2694ab789930dd212f4188897709ee20ec4598965263a24ba459c2670e4a0dec3a444f7897a1ba43a98039006a21dc40d974d09ee379c16f8545129e51dc4b24311aade264c38c890d006e00d40c48d9127c22614b98894f122e1a1c21c85a313860f543c1890310360c449c648098cc237642ecd26b0edd0f1e21c93be874b26944dd89b3074a47d448a43a5806600dca2a83a51356262c32c928926c20ed44cf85d9116620241448263079625da1d2d4552cb21bcc0198037121a26ac4bf8659078e26649b08777133e0ed4a5188b310120e94144826312ed0f1e32c8033006e00e43ab8587137a11bca4e899f10c2217c90388772caa377413186f112ee0f1c4a745d98ca617626f5c5a5026e4a0c6f54e078b565f9c700c643271137fe21c93c69bfb0424b784df98872168c7c14df586da1d32453c3e5114d37ce48286fe9bdf1c8cbae4deb8b4a4812249c033007211bc2c584929bd316246ee4de7806e00d41dc98228bb300dc01c86010bb1379601b80390dde176a6eec4bf2edd376e26087152fa120e618788390511376601980392e45374e0c4961e9ba31ba42c484bf2ede21e4431803300721984a4e4dcd8dce176a435cba907722c4a11bc2370472020c01784488a4b1c6421c86870b2a11c4260886b0949005600a85249b9700549734dc7802a597a671c01519c5370e00a97a29b8300547324dbf802a4b426dbc01528d936ce00a91f09b630054c5043a5802a0e92109c0150425368e00a92789b4300548e34d9f802a5b226cbc0152f51364e00a977a9b230054bbb4d8f802a5bf26c6c0152d9527ce00a89f29b0b00549724d7f802a4bd26bec0152b2935ee00a967e9aeb0054b364d6f802a4b826b6c01527c535ae00a957e9acf0054a9f4d63802a4fd26afc01527e5357600a92729ab700549aa4d59802a4aba6abc01526ad354e00a91cc9aa300549374d4f802a451a6a6c01525dd190600a8640942700545094d4b802a472223ac01508e90b4e00a82d29a93005490e4d47802a483a018c0150061021600a808494e705445394d458d1a237a453c221114d09fe141827f1d19350e34983f493a7274c1f283df16cd3506051847e9a6b1b54c2080049a571b9c94c4d258eba5fca453c8a724c65362690c6d50d9a1b4c362983c99cf1a541194cdb802a11a496044318106126cb00820f086118763a9861c990b1a1cb6f4c6d8eae48225eec3e328b50dc612783709493198c524492d85ba24b25e0d6d319cd12b62ca84ac96af1d4cb1843a18e2a0e825aac3dd1eb10b861ee82e0968f00dc9764ad98cba5e5250ec15903bd28363748bc091bf1c5446f4a018eae63224fbc6e93181112e1f4844a8feb098c3fa49138cc6) (q (ReplayFast.packedGroup 6 0x436c07084df025e3f540a982f51415088e263814f0496088c1e683cf001604bc17a84df1a023ec4a8087d510661f32680c2f5098e053c1258223079a0f3c96f87e7105e1f361ba86990f99131e005824b05ea137c2638155222a049419987cf0fca4b7c80e8981b03a2602263d81d049604bc17a8f9d1f620384263833313033484a0d94148447002c09782f509be088c86d8fd5105b03841aec1531415088e005812f05ea137c111835d029e092c41691152a020cec3e790c10fca4b7a416c24b1f7e3ec419d95a486bb002c1ae91ea8f9b1e749ad435d85ea002c1ae815509be04943e787e5281a0b8c36c94152bde4b7c80e412380a6048a1aed40d05c626040978f9d303a051a091c12f035a048c0d341f98f322eea091c6d9025e099c04a851307f635d2005c12f05ea137c005805103f23f54111819f03263b44849918501be03ec04581230fa61f146808325050245dc89080f308ca07840424223825e5034171835c83f304bc17a84df0f9a07e419982e3281a064c12591151f46071c2db8ff683f30bd43e684df025e47bc0058d73079e067c0c983ed0d32088ca8087d510661f4c3e2814f0496445419b8edb03f20a04897882d242535ce720800a905b44541ba92cb1ae505be09782671c4205ba111c2231fc51f36125800b05ea137c3e68333222a20b20fccedb03f24282416c267025e34d46d68f9d0a460d7c7fd47cd8496002c10f91ef0f9a39041e783b509be099c097882d02aa0bd409287d510660f5434c911506ea1ccc38895e70f3a599413183409c8304bc1ae416f82de5052416cdab1b5a3e740b0911a8f9b092c00587cd09be055417a81250faa20cc8f7812f0d3244541ba882d079e35cc9659213065a0b9c11c4d738e662094af3482d825e0c9c90992cb22591f36097913d1f390d769b2832680170d746b9835d0f9a451426f812f1faa0afc11f800b22e247bc1f6400b801645a40e2819321251f3626f835d0f9a54043ea883301f2053c15f823f05ea549c1ba833b0e7a16e48a647cd9c8204bc7df835d057e08fc17a87cd105a3f8a720c35d1ae704cc17183670d9a16e4a0a482d867647bc1f794ef16fe1e744888b7c8f9b20b47ec8193044707147d1400baa021f343fb833d055a088c0e2800b21260644768828301be02a2416c14f0676486c41687f7055a35cc00581c51f460644ab68ea086bb04bc7208f9d227a04bc7208f9d1b5a36ac171835d06c616e49d94e41a22e47bc89b91451c820ab41ec8aa6a27b0584c0e8144a2734bf45625137a22e0ccc15f823f05ea137c0aa81250faa20cc1ba913722721cf42dc906ca27347bc0b09685028944de199912d8f36062a88bc2bf047e47bc17a84df222e4454720c2671c7e39048b8904502c20d7488dc3f1028a04fc394953086bb099c291835d1ff5445e15f823f05ea137c1ea9115228a0ab488b8a970e560b8c1b151178d32445c88d873329de1e6cb6b511b87aa0f8462a96a31701445e1ea91ef177a1e6c5ae94e1177144560aa95250249444e7d88a452039443633985de8bcb105c13385e48633099c18c86daa0f30a54b90423fa0f24434126823f2289443683c91370486454a83cc241049e092c89e436986d202fa807c1592fc5365e1758d969bd71c546f5472d8e5a14fa7a6c46f2dd53c9679290790386403a79bd00120f606dc78a4f0987c62a9a5a8cb51039206cc0e28ef696a327fc0d881af1dfd179629485e496970a145a881af036a3c22142c28516a22d2a142cf0d1ff20744842427f84fe3d3474782851e6d02a6b7f80a8911b05544464fe18b6a1e3210ac2210b4610e410a4dcb826e40a24cfc4c1275e22ba30dc721133d021e0bd80868ae313042cc85708927167c2c487970dd233e46e58fe10f5a23e4483876f1a56186c3c193130e121e6488696d3184e124c61e510d89622fe45f7886117e53f862cf8dcb0f3212fc2c487970dd24cdc2b786310c4218a43b788f711de203c8e889992d9e30246058c070cd64ca45594dcb8f320fa455f859f19f20fa42588ab0904f193432285ab1fc10856064868f25665144413863128c907f60268dca80b7047c3e987c50fe607fc0fe805b001602a20f6c1ed0429408636386d90a15144622393db099e14427fdd5312b013fbe28f80f929e93fae37b955307ad3d66a8884b896a306c45a84f1f901e524a76fcf0f20ea06dc7fd4edda25a45b41828fde9d9f12f438e943e9d8b598c37c4e9185ba1fac9d54e7d82663b5c0d781b71e392c2616e82df16112c36928863b2c3d2c0658082df161939ce8e8878295a31a0c340867d15a139c626084bf14ed39be37686f1169d39b6064886e91630edc4584c59849e056462c837497430a142e98a5e84ff09fc79c82811d2112b621c84ac91630b744be954b107a20ec3a6930110360db45d0487ba01206dc78f4077882622c443d80769cd7174c22d861896232dac16d8b109cd306246a583b29ccf11ec23e80309ccb05d43df48e984421a241f1826905be4d7c4744e6181a60344013807b248939761f5849c9c97092c7074e4784d20f7c1ce4e378db6142c20480049c6b0fac4a64e33aaa2226a717c7770ef21b1ca574e2b8e3e1d22712c24d029e1cec9214a29af0628a24fdc2dd13f5388e2198d3e9c43620c2874e1d9c2e304c2c58bec9c2f16242c68bf09c2b) (ReplayFast.packedGroup 6 0xd760db81bb1ea90ade77c81bf2069038e09780e3035a0f3c0d280af001660742b181fd056d0c6e34c82ce856f158c2b082671a6a0bd426f86990b6659a4091836d071a1444383849d09a257fc6ac8d7484473e9477681bf1f91048e0918223219e48c4861873b0635088e0a981250faa1f3caff88330fca3f4450e837101b23d5a091cfcb1d3e3e947e080dd0e763162071c69912c602bc133812f1a6a15842af856301c6088c1c682e329de0d740cc85110eba048c2d9800b056d0d7605782230ac2158c1c682e30abe28fc0778084844702bc11181990ac6157c09782670fe603bc21a8513064602fc01086d92706085c19640e3809a038c04242b796963b7a111c12f034e02540978267064e503436c82e70a26085c9c184210a46354a057c12f04ce4ecc3a380ae81ab3b441118ee6815f04bca0a86d901aa08f408f83c5079e08ec03f807b0106132c26886d30a1a54f41338d350016137c34c85bb1d5e06949d494970a224f6c25c818d09320adcb39878b1d7e34047ab8f511d1e02bc77c423d84ae096c196411f825e047ca0640d5847a505426584d1025e1434a9e800b05ea137c34c8adf0fe611941e281a52cd2525cb7193db031a0c8c06a82b706ba3afe864900b219e431c22e87391fdd0ade7c98fa5036e3bb211ec699025e3afc0d691c3078a0ed40d2814900f20204a7794150996134436c86d327661434a9e82671a6a002c17a84df0b765b8c28893db09720634b4e93830932009cb39821719ce1e2c196851502c60adc11e81250fae224c72091572062073c7a84e4188ba58ba11ecfbb1f663f1474f8f931f4a3f0c720823d006e03745394ebf80f204bc2868eaf8d323a8e24d881e9d433f2477684a31f851fce23287f29aeb3c8480581d121993566b8791509a0308c40db902e968f037406c8e8e947f04bc010806929ca4e0c6a94a0b93821e644e4498183c2078c042491fb14e144215bc82d056e1e746158c0d1892271461b42b796fa2ee451f82b7188d144634c8510905b2ae455b8abd138a2aca3f9c0ef1a011f1e53282c11581148e0348d748a235b5cb69879b18a5117e49982c112310dd60a98eee86370554a87837485d33ba47cf81b71f1d0b0e17486d9016a3562140d7c9239e481c05f8027042d0916029845f010907fe07f810d0a4604fa091d81d04ce2604a61835306aa247ca7e411f84b20cba057c45d294d016e0288f948017016c2dc812300b65054265812f27661434079800b02da11946a493db09a23f640c9819f06360f141e683cf05ea16dc28886a108ca352426884cb1fb20bd426f8699023e1f4c3f980af01be0b0c76194bf1d8d02be26f82f509a211942658fd904ce1d1c6a493db099e02bc026808506ee629c7ea40af823e1f4c3f980af09021f1c21582450b9e07fcaf582811d8d047e092811f02ae41b2057c7d30f8a1f1c05782451d5d02be14080ae8f8f3d0481281c3210d14463508f9d1fe23a847dc8fbf1fda054406f828108aa2d1a201c0db01be3a2a09cc0f90271016e005812306360f34097826705ea137c34c981d0a223b8402d84690b66100c25c80d501de3a8c41686a1216e407475f824505021f1c522405b9dc21444c0e800b02460c6c09782f509be1a64a0a850d099e11949ed881f0856035407785cf20e620b477781250fa6282c85b901d1d7e0a0402d4a0b9dde00d41268a0b21f63e6c80a4ee18a2260740058123079a0f3c34c8ee108d215842d984b924e20d541a78fe29dc3058ca0a8eb789a20502288d81d0016048c18d83cd079e04bc13382f509be12cc2578fa3034a3fa428881710ac216cc6a484031d4620b475b82c314ce1e745324eb78d4242b488990b71d7e43040f3966a88074f6c22384030a253a8e3508f9d1d423fb47dc8ff70a420a0452d45118016607425984af025e3e8c0d28fe904ce048c18d83cd05ea137c28890731dc2038406f82c31d723a8c75b851f14b53b86350882d216e40748809105048a424a757cee51dc23abc849c455148941ce350907294e7011c53950739f623e747f88ea11fda3ee40708edb008e00cc22a851f048a1ee27f4c1631ae53e8e25784b3303a002c091812f04ce066405a849b0a1a144c0b885b309a23f647d180cf05ea137c41682849fc71e447eaca2d2da64d6a7d1cfd50d423e8c0d78f9c9fb300fc1bb81429fab1a847d84f9b88ba29127cbc1bf036e41ca7cacd75006207ac1974f59837e06dc7cd4ead836e3ab2777c1570296405a76dc14d02b63e5a768c1b7037a3e52720c45d08ae3fa2710d6c101660b4a2eecf3301b6444a091c12f0d32002c0918dad035653bc079816d057e099c2dc953d2766505428687470db2133c2688465065e09642ee838d06460634b5992ff26b61e645164dad81e605b42dc812f282a143436c84cf08ca126c197842b04b250ec680c3232c69048e0058adf02e204bc0d680ef08d260742d98d010d4204bc0d38d7329de0bd426f882d2212442c80e90e50eda270461580850a4209648808123065d340609781ad01de2b7c234981d0d3216cc7ac94ef0d4234026b9c03f06ee1f32680cff51fee3f643b68c37185616546064adf825e06b40d38095282a143436c84cf08ca126cb1a94630855282e0258ade8f9b04340a144c7af92473c903968880171a84005422383723bba005c00b0446))) (q (ReplayFast.packedGroup 6 0x7fc3c842a78e560fb20ffc7930d9e52320f7c5b30eba1c7c9c886450c7e15840f7826708064e6cc53898d05ca0ec4a8181ff1d6e0ffc46a41ff8e3e07bc13385b3272218fc3ae8403273607fcc53864505ca0ec4a81843b131a0e0431a856106260a9ca29802f11ab062426e42a78b664e4431a84030c8a1a64c4982a68627119c9f797b306265a02418c3ed289d1a8e25f88888bbb1d740b29616880707bc2d983c5289e07fc1bd83ec83ff07bc1338e2a83df100c34c81ef0b720b3cb8c81ef0ac21a642d993911d6e100cb2c82cf057e10242dc93ed15a21c7c2a283b5079203d40d28eb502ea1b7437a97ed03fd149665b84711a2507fe29287d30da607fc46a86a283ff07fc30082dd182e301c61889931891100e20185b90359100e2d993910ac207bc2dc86430c8a18d4a2783d50e3e4c7c2b381a507460f4c15281f516a25cbc37a820f0e9201d41b6897b12a624cc46c89c086bb100c1ae4525976a2eac5d78525176107be0f7869931250ade15b8d7483df16cc9c88635263e16e42d9944f1dca57fc2b093910c8a18d49f684630e3e1a640d683a307a60a942b284b900f603a441883ed16a25d042ef81ef04320d9c015836d0bba35643508ce68bbb43c46ba92210d42177487c910909de3ec2772c5b903493ad62b28eb49dc341c40db8f8a9dbf114c8074ed7983a1e7460d4ed18d32316245ad671041222d2763cec717513b362bc97369d935b0c26e421587c60852763cbf117ea2ac4b6796b69d871414c464b91ac1a000a30ec6e90c390aee5c882ba880703842014ebf834e069405e83d29d6f18d4b3d4295852a5dd275ac07100da0b52757c78b0c9d3a8626089669d3f03b40384e9d96262fcc5d4897d14a938a671486a11d053a3e70e8c1d17f6161c61b42c39e6a0b0c0d881af1e0139f689d93652231390676f8cdf99be06c40d78ef899bf3c840e1900a93d7039c0384837a0665bd484543c1898227aa159ccdf1cfa20dc76b42af855e0f0415991589c4342a40d7906e9bcf40640e78f2e9b5b2c2c58b8aff09ca2c8a673cf9719ce3c2a6b9c095017d10d60239064848f10d412342b3856644ea1a2c345182d34d6082986e9a03119cb7b4ce783763e3203ec07d00f215a266fce7d200d3166a85949f0ad12d46b63838c8f9b05943e6483183d6339a14dc29b26550e2e0b8838a855f0abc1e0429d82b220c2147c28f053a193a5a3c63b28492b7e31a9804916b0b4c45a446388c611322fbc75d2e925a7491385f69577098cae84a4581962aea51fc4cd27e25b1cc4248b58e0222d401849ffaa320c8c0c64963877a295248fc3d91e1120ce1f594a88fe705ec6f347d5877a292a3e9c6550ca631023e2cab30582295a369cc3b184630142928c2e8a271bf428945e1a2823032291c1a50532069a263d8612e1a348a193c027064d0ba61748cdf187d10d67cb8f8d038206ec82d4423806a00dc0198e9c871b00a4b9643719bba2952123cf33203a073c877419f833e091c1279134867b1b0c69a4245866e0cf48a1400380060912193c02b03190ba630495ca85873c5c0db9002850306fc77a424593fe2d4478681cf1ff1088e0d781b90376427a0ffcb1d0c022c7a0cfd11f04924612010c047004105be02882530109049682281b71ec9048e7ad81b91df5038e0228f06815f1304add400b80160ba2010c0451ded002e00581b1035e3b9a005cf9103863baa001cb511e6e06f40dc8ef48003000c1e68267025e34d434c802101e6002c07181ab1c2205b42dc94150a1a1b4c23281ff010a013416a80008043000ca1d83cd025e1a640d680bd0172008423484b8804302cc05e83cd025e505428684cf09a2016c215806f1c41002e0cf8122800702bca5b8003015e04bc34c80212eca00046bf846508d21432000c0f3001604bc13382f509be16e4a0a850d27661b64232816f03c216dc4c082450e8e0144111940b066604947e28f931f963bb47e18fbb1d42035c1218000824b04943e987d70f8a224c34c84b9090258cc7a88f5702ae3902111d4ef23de088a0b7c00b025e0bd426f8e9f1d9a3b2409281570fae224c7204125aa0204940ab9030804302bc0b78021023d05be0578267025e34d41e783c5303a16e42db8feb282a4ecc36986d91ff605bc196825104470d9c48f416f86ee247a091cdad01c75034010c5b90db25052001c0af01d6067c09780e300065f2414080bf065e007436c816e8007038c05780eb033e04bc0f08021282a143436c8002804302bc0f080eb033e16d42af808500421b3c17282e3314e282a001c021084a108c00194e4804302141918021017e4e0ca7240e3815e03ac0cf812f04ce020c036811f0d9e1b6416194150a265a2426382110bc20c9c31a83811fc21442057c12f01c601ec1b881a5272e04bc1b881a501c601fc03d8083015e002c17a84df044658141c6981d1ae6048a1c6c10d00fe04bc11e82e30719088e0978371034a038c11d80af00160bd426f831b06ba60742d9812304aa096411182b7219e402c85c90af148a079c30594f286bb2d1c79080d71d690ade1ae82b686e3038c03f812f04ce1a641b8981d086a3adc289437181c60dc41e283cf015e04bc13386990ac216cc28884350a261b6436698a706ee0d9c128832c886b01ec751438db03a050a1b8c07b00da04bc08f82c31aa5) (q (ReplayFast.packedGroup 6 0x3f8e3ac98a89beb37d4b854fe18e721cec8b54e378d9638da679c71d05be2372470c3df19e62382723ce4729b13f7621395409c8f478c7234cad8b7e1bb4656427784ee0bc40f94fd9805e58427ebc6cf0e913e7e36286cd0e913e4e7c98f9f21d93f567d2907b03a63fe27e5cc5906ea3eaa7e4c29b05993f161338f5730793f0e096812f070935ae6b585829d9b435c7d6830521651c1608a8ecc85d30ba461e870518990d8612c83609c6f1b0c36b86d51c6d3e8e6158baf07722c62785cf0b18393dde2538f769e5b3e8c7914ebd9d7a3cb48744fc188ca4fba7dfc4652ded3cb675e908103923cb27ddc04f02c6353c0a24fb98d4e1a94b2e4fb7837a07248414f939f3e3e4a7bbcf77213e070c82c4fb38a1a1194a094993a15241bc0e289929f631c947ab4f0585c60caa685cd0b234d0c7e782831e9f3f3e7c1119009038240027d2c1c7039a40427d1d0770392434a7cfc1b3035e416278dc1b1035e3bf275ecebd213606c47b94ebd836606f478d4ead9eb23bca74ccebd1d5a3a626f3cf7720b206dc876423f847e379cbdf41ef8ce607ba7cecfdd233d3dee82e81b71ef53e6e22e8457236d3e5e0a8815d20193e560ac814d207d3e4e84281c520353e3e79f9023036e42d27c6c16f06c13da606e80d91d2d3d96366850a96b72d6ca188b7a96b70f9c5bd408f955a2d6a046c08f011a22b27abc2672a993c160dc81bd1e09342e7c281bd22052e6e5cd84e51a1535ce0778d729eab053c80b4f518dd21b9c3758b389e8306dc7b04ee19dc2442279bc1950a193cd610183289e67440c69dd069036e3e12511ca231a753cae2df875905ba5c148ee4f1994be104c52a4f17a03243f428f910293f71d644fd437b85c60deca388725304d3c360988d529e1729641dd8bac9e131bdc9f24d75870635d2781c3810e993bbe82581b71ed139ae1248e6a9ddb09c40184eeb89ce56ca20ec6f708393ba6077892e9dcb11c49b3987c9db72c6c1de8a5c9da31c9499f4ecb9e62073c80d448f891e3132763cc4d16f60dbc59041039ad22ec45ba81031869123e2478c189d7f41bcbc690a886d303bc1b44eb588ae116c8d64e9b9ffa3c440db9076847f08fc0dc81b71ee908fe82b81bd1e0d037e11f90cb01be3aea11fc0e101ba3b2a0cfc19f2b3208fa733c00508b6114c73c4e2b96de0dbc58a4e21983230f42098bf69bdf12fc9864de99f1206c48544db185920b2c04248fb87aa23ea6c3c3e1177535d61c080849ab330241f08ce6955b2ab41ef8abe9a3b196c4fb48e9819223a2496c3dd125933ce8f189b2955b0fa45564ce78d161994131954b07324afc358936a996f4c048ee4b5b97c60f7457b49eb809a27aa4c3d66f130e41bc0db8f889623037406c8e9290f74bf45ad913887f30fe4229843c8d470a147959015038641fa142c2851e3206dc8024285836206bc781428196220a1443d81bb050102d60bd86a2803302d400c4c9d879a36c2642d0d921c52d2e3ab8c848d3f506434f425384a60b52588c1751695021e1ed808696132c245884c5d8b3a61aa30dc6690c3517d638c85f485c316741704139829604e2419c72b106531660a98eda95a311946f44a3f8ab237ba50cc723293100469a48010937b4decb2949798d1e25e223cc68708f1264e82b909d038e46aa4c5c1bf03823dd2118d7df04623be40dc8f20930f06ec0df8f06930b3174883495f836a06fc78e44a7894e112c1ee8bbc886b012c21a43378d7e5f3a19ac337066a40aa46cc0db1e5d23567b083051e7922d606c80e11ea520b638095368f8f34743e3859b0b2e32723e3cca70b4233ca3c8d6ab07e91a7e9b2823905ce0ca2180cfd71fa60c047db45e79cce587a2eec20f1379100e01a895e867b194c32c8a5e846708cc71081b50376401a119d0832032071c883407d880601f4768833c80fb01f434c85b308060cf4b0685b904664e0c94993ed0d3d15763bb87790d7e2612233c4690ab9100e2d9869900fa583419e8403032a119a201c6990b6601f419e93910e3e624c75b84b305aa3ad437a8986867b16e42d9807d2c1a4dfc243407d8806059403e85b30bce1f1c2dc849b0fba286419e95970bba57fc13387908f8f179c20181650b661d7438f9391028257fc31a863f2a624c7c13385b90f23506c72e8ebe8bcf01f434c84691041100e34c840300fa5e442f344038bce1a6420144678ace03b416782d50532096c23345e78b6601f42dc94eb090d16162c4903288cf1c7c9c885651d6a19140b786c706ce0ec4c5341ef8412179a03ec5b30eba07bc03e858502ca506c8c0872b021e1e343c8856908ce3ada3c8c63f2a123ada2c2c5850d3207bc62c8585252601f40f785b327da4e0c2dc869f85d2091a2c2c07d0b7216cc25981a5272e121e15b86a1048f339cb9d407d80fa07bc34c824718b1100e23491d8848f01f434c82338abe476203ec5b900fa57fc0d240e987460fb203ec69903de11a42dc85b3097201ec034807d01d200040d681a52b86091c11984cd2fda060c51f81890b0a22d41e94247a6c21bf44c583cb0d9a2d44c424233a7da2b440d28175035a0ed434c8403064e08cc15b824707da1cac1b382d90d3e1a84763882d2bce09a4b9d8f971f16361c74d84872ba1091e15b86a1048d100e1e483a3056e3f44123873b0f8d0c4e3ce89b883ff) (ReplayFast.packedGroup 6 0x333a50fc6d11c6e001473d8e831b4e13b41624a1b812617242e386d11c6e00144f68a0709ce192473f4a0781262f024f6c0930b92171c3248e82911f0fcc11f406389da018c447493b809e014c04985d5139a1f2c2e389eb0fa224ec50f49eb8baa024c029804f0b8e17245038a1b144e33b43e548b7804a5c82455c0f508d235ba0b3c16719920b146f8488f800a13b422c80072c051f1e04985c70b9219246f846d78e721f1a324d6d3098d0c8eb698c86858b024c2e385c918ca024c2e385c919a5024e9a485b901250a6659d8b2d08262d320fec4e714e5045e6708004814b029412782431c15029671f82411c35024e36586c30e924d2404995d70d861b2c08b8073014a18dc3ba8005081218fc32386d50b8e15642b085b30afa4e4413e8991134627044ce90b90b1244ca049c0a5022e1b5c2e385cd01260cbca5e81ac8127029431b86c326921dd408b825b02e233f407a8db7111e399c2348093007e3cec6918d8b00ba001401c8e0e822f5e1c08b800508120484077934908d218fc2e386370b9205c404986a905320e046ba89b1134626a40fe86012b9e24ca14cd349022e00142048093053204843248637014a56ac1518c95002a36d402e86d7032a0ec470488b7007217242e585592ed2399c6918e0f29ba05346dd4299ab564d240498e09014a18dc45b863f0c8e1b542e485cb0ab216ccbb4857d2722223c7338d2304fa2d1416241178d8618dc9a480a50eea191c36a85610b6615f431b863f0d5200142e38e211d1e38a2052c00508120c8c6ca83232692065c36586c3022e15944f586490532191c052801505750c8e08b800508121b2c361832302421d2425888aa86474d2408b86cb0c8e1b5436185670aca0a640d2874901ea16cc12d89ed064654642be818c9b17054c0a68d8a8533159436586c305323a7c00e97209b2b06840904117a69216cc31b931f0ac2045c0cb92b5000a10243238d950342127c7474d959bda3a040da8dd4822f4d242b085cb0ab2191c2e386370b66366c259972f0332045a5a2c00500722d12162c6370c7e1aa46ca8dab1b521a8486041178d961b0c3a493490aca3eec36a86d7022e0b141404d9b8b92172c9a485592ed2399c36586c30e92223c0498e091b3618dc2d986470daa15f498f85611d1d366e00280391bda369c5a2c00702a6383a50bcb45142d338627384ef1b49280e29a814493db33846cd49cd800a171c4e689ed0826280a6e3c3f527f936be4bd8953077227026cdc3c51b8e01b4035838499c31b2c36b8dc707463ef2668d5df2bc5332600284091b5d325e6688c9719c227146644d23800a10242e385c91bda378c4ef8d9b0eda348a890c493180536d602480471b69446e4d189b90c0626a287dc5ed140941de60584e5175519ae333866b2b6d07c631e81f121e10a16161845908a60a1487d4ffd85a6143a7fbc35107e13abe3b083a91d5d06e67fb81c5037241da7fbd00d03663ff274dce9b1fee3c8c0e1900c9fef06c40d78efa86cb3fdc1b250dbb08e5fc2092c12521b5445e868873d22d1434639d873922c9232646490d09f2b565c7ca4fffaf2e1dca789cfff036e3c4a86ac7390e7a45c27cbc6bf0d9a615c3b94f958dfa4d849e74f559f2e3e547aa90d4a22b1cc41b351138e463fd4aa9853ca21b5ca42dc97cca2171e6c591454b89da152a882d66901064762877d0ef1ad144068748b128937126cb1150fd98a62c941b78b7e8a235b5cb698510a1f31e743cd8a22a1e34c8c11c43358a7e14ac2854245848a0cd482050ef8e161c5c5be4c59899614fa1bacc5906e93fd635f86c50a793f2e7fa91bd09da46d27c8ca97312e2b0246cc8b511b10dd61ba8fcb02a23e42188c31106193e5e0ad8f9696bb2ee41b78b5ca1db012c0228f5ca1d32fe41b78b6c9c5738ac60550e5899a143a871d1970a3e413a86cd0a11131427e0fb865f0511186e348861a88c7118c84f50cfad3e30ca825c51b0a42412a212c4252219433638e8d05302943263cd8bf8a18f130425f8c10a1872c5c60d836f16e10f961f28ab085830b0455a50c1a182166c2cb8c9aa18332942d08cf0a17342dc2cd8597180142dec408c02a16b21dc35943e597fa0f945b650b38f2e2992857c5c10d120e92856cb1b16ea0dbc61a4b978e2a2e5a850c71d1a09427e96a844ea13730cc3ce8c34a1274e0c2634c87990e1e6c6454ec588723b12843cac307ca2dfa842c66324ed2e5e38b8b969a6f19fc69b484598222114614508196ea304c2728c34a0ff291455f507b85822ada522ca45158141ce3cd8c1aa0db56bca6c50658e2a238269bc7150b2e4e8a196c2e30659131e2638d36a0bb2bf457a879b15f1416e5f684e516d941660b19532868f0b7ca0e92eb068d2e5e3858b96a09335343a350458f32309a81ac797186940c63ac82dd0de25352817d7c511dd40ae3cb8bb8a04b1e5c5fc4e4787be391a811cc0f203b1e5c605501b958a405e3cb8ac0a02b464c8c8851d209114462888c4ea01f1e64619500b99721e6c65e40b78cf202da804c4011a81401628e851b20c90e6e1cd9756933f1304387859508724c944cf889b25761ce48e544c38b86130c46e4fe39fc615da801c47124b222ba7fdc6eb16a53fe648189012faa31b27fbd6ef06d53fb6304948088f310e423c43a185ba0e827f4c2dd0dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23aa669caa7152e13945604aed876e339a496cab9125a2c6a35aca9f0d6a2bb2668c8952f022faa667d85b16dd1f1e5f78beb15621f1c5fa4ccda592118465592db2f991af616d86bc999722649bb4cc985b637d2661c711292918c60bd86e905ba0ee43b7803d11de18c4bfd4cb59a2a303a323cc8f0c8e322264ac6f1190d1af638e86bc813f027c3274c919752416c5fc4c8785b650e263fc68d296a09848eb4c658e1652d2631d073183131765c58cb504422b525eed0152096438a5a2c4cb2f5d23f609b8b7e90b3512447e8ad88893134c25a87312aee14f4224813b10b129ce1f48e6c945361a44a54815849620541b94a278b4a169c6004a25985a168c60748eb8b8209a44754a21a14e1cf48484005800a3aba50fc00520b1286e0028fc8942f0014b094a0f800a3ee218cc0050631281e0028fb093f300147e2428f800a0a3a4f9c0051dd127c60028f5686d300141b449ed800a585a14dc0050535179600285e4925f001449749eb800a37f229bc0050a6d0a2e002828a93bf00146924417800a105a3f8c0050fe1239600288e493ab00146d94741800a1d024e6c0052e5526f600296728a030014280498d800a26321a4c00506910c56002831492970014ac8493b800a54c249cc005290d249e00289388e0f001438348f1800a55d2463c0052a1122de00294ba821300140844885800a488a327c0050c9d1b6e00286da90b3245c6c247dd87c62e023ecc269270d1af62e086bd17b91f4683b8b6e8f9710e462e47c78872210a3bac717289252d456a46d796e251245ff46d59ff24812368c47109e5153642c854c8d9734642cc8d088d8704349e59577028119263cc8c388c8f1e74646463f8d76003a31bc2df0429189e0de90388c4b3a2474381af1d15180e7ad8f4706763bfa2eac88524f517366298b7f104a2eea2e5d0d51fc246a22e4d0d1222e46622e3cd2b17e5002e00584ed058512ae13484aa898f2c141108b42890730b461c987317f9016e02d96c088a73ab47d74451826e3a9a20ec64308fa35ec2fd4223a0f6296a0b3cf9302ce3f541119000882b07047ea42c5983a0aee3cc8c18853b2fec3cc8bf6852748fc878427d9ad623c20fec6ef1e5507c6a3f81f082cf06d47d24121899e107208bc4951f7d024e0238e2480c700dc735405d8c4e189200ac595124d003e38c96dc801b11a44de40098b463b3a003c4551fdd001600385b90012001c2dc800d002a370c00386d10c6e1b0c71b8005001e045c0ce87751d1d003e00a86c300ba0b12002c6d11c6e00340028e7f09ce003c6b08489002a2fb2007c6d11c6e001cc5a800e80bb5fc4747400f802a00346e18e8e801b003c6e1800701261b2c31f8e7b1d0616dc740878d0019005600386cb0c7e18dc36185b90b6e1dcc258878d143609f2007c5b9000d003667b86d6800f001c00480930b6600342e385c922350036029804d0daa1b2cab0804f1b92362473c8a251d090026029804f000a1b442e386c30baa38dc0078009096200344e687cb002a163420997f11441005600f801d0126171c4f989f90c0627c2004c00f0da238dc049805300a2013c00284090d9618fc00489eb0242231c00a82c50fa2139ca638a28802b399c02e8005007239fc6e481fd1cf1003e2ea805300a2013c2e48e831c3239d44a590fa801b014c02780930da238dc2ea89cd0f9601442e489d513a2003c2a394c680131b4471b893a800f4ffc04986cb0c7e191c36a86370b92173400685b30afa1e3413e8063000e37c43e384b10d52002445595a713be377c39d8d3118fe162c688400780c618fc00686cb0b661e3413e86470daa15f42348637002a1aa400488ab142e059c2a8856325ba42e40034167801a018c00a84b102cd00562e485cb19560a4c31f86cb0b661e3413e80930b9200542a8829d2da6424a14ec63f0d961e3413e86470daa15f404987d91d09005631f86cb0f1a09f4049800508121b5450384ef053a05ac3ee8543192a005214ec0930b8e17243248daa852718fc36585b30f1a09f423480050526122441080930b8e17243248d608527024c19141678b66059a003c007000a39dc7028edf1c79059e32386d5014b15f474740638c7e003436585b30f1a09f400280390c6e17242e68ded13da001c34c80091cea012c2298e830d5222acad38e3b1c3202940ac873b318d00460d28523116d003e04985c70b92318a006c6d11c6e16ec6e1800f096200442d6800d2c1a3a3c6f68dc5035e06dc6ea84511b0500366e1800f096200243688e371d1e370c50780051cf6369c276806319c6069c0d697f9001a03dc4a5925c80c739ec0028e75009637b40038cd10d3200e431f86370d523a0c14987391cd6380a008cdc3001e12c42dd80090da238dc36586d5002216c429f815f23ce491c6c282f504760ddc7478a0f000a00e46f68e751cf638ec003804b0e7a0a72008cdc3001e12c42dd85b10a2e00443688e371d1d00460028ded1cf6018c6d3400f8b7600242c986d11c6e024c00285c70b92286c13e85ad001e583400881670576139c7288e7f0eda131a15dc5c9058a289c64b41678b5a58340cb937f0575003e2e48a0f0da238dc0028cd102ce001c50f8117058a325c73c8dab09061054afb800f1bae35840cc8a278eda3962241c093000a1724241858b1922330c6658ccd09e6) (ReplayFast.packedGroup 6 0xf0e007846f097e162437484df0ea6110c25883c3076a33dc1de8c2d090629a444d88990cda09cc98088632e9a4db46258c430e425a4a1e1c44303e3348c67c40b5888612c41dc82dd016a32846b540b58b121c7c985969507aa164c05a400f896230e40078e1717e22ec4330892c801f38d426f84430962003c4aa83c303e233b433684b50bed003e61096950b261ba43a984bd001e2dd461886bd1571003e54784c716622d0c582868f087204dc007444399ce36a42e385a90b26110c2ac8723260a1b142de874d06da099c36e82d110c212c425a84b71a9e194442c858b08de280c5ff86d7162e2dc448189010e2e0f9c16d89fd24ea21bc1a181c323bd280e25f88111136218cb3384132b92321c5bb48599a9e300c70e8c13185e21645ba46519b5216a450c8c370ab21d3439193050d8a16f425a84b71a9e36a42e3859304ce0b4450c84b1183a32545bf45c7896a12dc2d485930886156439193050d8a16f43a682670d8e0b4450c88612aca353c2e38d1f19de34b466085870ca1171e60f8c3919c633e41da8dc719ed110eab284b117fa156439193050d8a16f413386dd0d8e1d341688a1910c255942588ce7088661e4b8884b5096e353c2dd92c50b8e0fd40688e8f047d171e0b18a03277a590ca0185c68887156439193050d8a16f43a6825b0886058c6c24443a60a1b142ac87230a7e534467385bd0e9a12c42b68c6912aa110c2228bc3243e12dc5078d4f28fe252c804800297874c1436287230ab214fca6886c70e9a12c42b6825b096e2f0cc34900908fe0ecc01394de98d34c1436285590e4614fca68874d04b6099c36e82d114322184258856d0b8e18e45e1c4b71451171e2e3933518ea3204634859f165a2f0c25f87130d0a4f122e3c86b17da2fc42c48cd10b8d339e2ac874d02da12d425b85b71a92232c4aa8d4f19cd36ae3308f510edd36a62ac85ba9b4f16346094da584c22d2a6cac4eb0a9135662d685ba9a2316b4bd540af8e3a02ba656c5991d41321649d9252912f05ec260942908e2225c40543bf82f6167423883be95b304dc06480149593261c3b68c84936f42ec7a281b7204d26be2ac807c92ff4cb44f648d38ea64212465c04f2671231e49d8146911b0f8c6e54813a7764a948ed46d58422010202ec05d0da9194699b8411a49e2b62049cbef111a12f43288333079e1c543aa8bf912fe1b8c2d2879b17ee603c9b0980910520ed41e58bf3162629545d485bf0cbe07dc13182dd03fa27ec46d88cb0fd61044402887f2602206499e8a852f5a52040498812911b2fb4b2b8bf7079e4322328c3cf17f219443cd8bf68ca30f3c5fc8b6d0efa20943288ba8879f2fbc1e78b6d111a2fb4463936117e5231ea2a8bf700022c4c8e78a550c66032c1e58ba907b622c2446cb6d0de612f4319936128020ed41e58bf314aa32b45d443cf97de1e4439286f3079e2fb40658746879f2ea439287150eaa12f4379863326c250041da83cf17e6295458985bf0dda3a423c8c3cb0c650ebe3c883ae8ca30f2cc07462b8e4a4d8c6e6933f07fe231cba045f3828e043c688409fa7f2027c0694513a91662c441e4423844217cc93288d281971bf4a0096570ac215449c0959729de1ddc3b983cb0c76032c26693892c3e4a042c98199032e144cc428409005e086c21183b50c5660d45fb8bb714c63564628462b8ca226bc4468c5514ca2c8c61489b7187e302c3158ac8911b2234207c7590b7e1e6caa28bfd14d2303c454826308da1a043d840cb8dfa1ddc1e595972802595c2b0855109be103c03e80cb135f2ee43cd8bbc8197154426f85612cae1bf4a0095970eee0f2c207807d0ee61944a7793810eb2032c62a8a6516462fe46148c35187e19fc13182dd08de1c5426085bf1b29032e2a884df0ac2595c37e94012b2e1ddc1e5840f00fa53bc065879b164d032e2a884df0ac2595c37e94012b2e1ddc1e5840f00fa4e04065888d8f36310a065c55109be1584b2b86fd2802565c3bb83cb081e01f4065879b14d1032e26f85510ac2595c37e94012b2e1ddc1e5840f0c120ed4bad80ca881f1dcc3288777076a3134c1a8bf7176e60cc5318c33184e26bc16e86e50eb216fc13181f709821c3c0fe89fb0fd6103c402883b10324cf4542839f06120c3c125817d1119366e1a483869b2b1bbcaaf4cd395862b143cc8abe95ef2bdc82e4afb82f64faa57bd6d315ee1e7457d449999a62ad213ac2751dd9125624c84950c9d147628f851d22f5362e5d883bb14b936266bd8d83a2ea2ef26bdc79720560eec5324be399d22f8c3188b588d9743043654d09a08a3422513c72504ce27b41bd44158e4a099c4f6923682cf3e4c20a8166944b289c5124ca1994242dc691c59f19412efe67c8d230c46196c9058bbe9ad730e467c8bfc9ac30ee458d4d2b8d0e557a692c26729910d161a28c469a471ba467c876f19a333444774d11a3ce55ec1954bcf8cda22123a8c75114812d4ea208b5302f62f3a61dc3b50faa19b4139936d16ed002644084bf18762c6458f8009162930ee3a994ab184a428461d4c95897e2fec5928c95102133f63cb8c1a99ef5d8c5de4751962a2a2c3a88b1c99db2fc452e8b1b196230ba673c7232f9a33340b1874c94d7198c3308a6a99c733e433088111136218c5348c430826612caae4ce1a1022ec2475d27d0d42)) (q (ReplayFast.packedGroup 6 0x1a3c0648d6520051d4648e8751124a09844a1491d926e098448e47518b160b5c1308921133e24a216bc58b127a267c4a34285942a284449189e3139e29ac4b789410ea60984c28400b8ea201a403784b92cb201b40359809071e1d440348051009e01bc25c959726f64a1c35f86c706ce010c00585b7314d010e035806f0b662d3a005d63f10521d4403780690972565c036806b301226449b08023085a41f400f81311f6a4a1c16b928100da01ac037806913fe0e3c0298051008601340278fcf0d46002c720828513520ba485f4751a5021d74034801d004601b425886930cd2603c23f864f0ea25c42337c06900de51543374ce78b6216ea671c06900de12e24b9c02300de59047ca496b97de04dc4b5494992e62522668cf1f120932564148f0c92e728ac1108972990b014c0268df89903014c02785ad2cf931a609b905296831cac1f58b40987710e40648f7097872e442218996977f162c4cf4b9193921e5c4dc4b4fad1615a25a1c0c912652d061758fbc8c0703241f186029197154446546a380a6013402786a296630624b054539a766503c28685390e0214aa2fbc5bb031e17da595c1a930ea06b2583d02517f92a3667e8c1e9467169cb69900a94373ca40df81bb1e01280e2d38a3293fb03bc05f44f396322dcc1b78c2881ff16ac138875f2d8e4fb4b24844f137e303461585e101fe01f46279843312a4a1435f86cd0e56366c87e84f281ff03fc2dd49bf8b564dd207fc0ff03262f72279c5a322f509c65469649019a09c45fd89bf189e36bc5468dc10b565b1c7d1807d181a168c27989fd18a513ce23684f31892546cb138a1a937f26fc5464271819a36bca6e83b5096209c45014b058d1a4c4a546c0cd14070fcc58240cd951a33dc06683b9140626fc5db4a03819a0ee45468cf70d32280caf34271960e09c46e04b298d0211b42544b07817a12cc945945f285d2a3606683b9151a1e645db4a8d97561df46d78aa707e62a345834b05819a2eec1da8a8f05ba27045618c0d0b4e2c1c2d48fa30e2a51e40ba8b2929d62c12594c9c115862c1c2d485b714312c1e6c68027144d2a361da8a8d29d64ea4582d4b703512a3625380cd151a2a3e67b8c56951b12c42d48593151e3e8c38a8a8c951f0ee4c568aa6951b2fec561846d1cd9289e069895694332e440d340cd9432222458d80cd164e26fe2d5989510d70a9c94240cd962a28644448b1b164a1d4c58583e1096221ac33080cd120a53644df80ac819b1d7c545846d16160f843be8269019260fc9a383f32ec22c746bc80cd163d286650c8b2086930d243a54a1ba4d20fb250cc88916362c943ce879916462c9c501c9af13fb1c7cbf6874691132c2c5928b1502f61db444491de937f110c58c492da3ce06aa444c89b31622a2a057c17b09820b7c1ec80af0ece22223bdce270749103e2b1969687ff43dc7bf81b720c10d5e29d8ff5099626fc9e842e982b20384725410b84ce4ee46cb96bf078a266c3b08a27078a4e6c3b08a0702164ee431e82792df20ffc2ef408fa702023c06586fd07961decb5096510d9e0d5a047c6fd26f60b44207892d0dfa1dcc31a80cb27a24e0429582d12fe231342d684cb282a20945bd87310bf2023c174492d8dfa5fc45db440f8dfa032c9e884092e3a04642d68b0d099624b43cd8bbd17fa473c32b840f2702310a496cc55177230d4065817b239e5054885938114ca254461f42e98ee619dc9b0983316422edc53182e912f90d5ea07833506ae479a462d0c51e9e06c4844433589960cd202ec6f1097e1c5c16d805c910b3214298941a8c5b18b4ac648598e0200c421098028ca30434a024143820a050cb4386508f8f1afc7b247518d4a286a2f2c16b2bde57fc9e583570bc91b5e0b5960d23ce041492392390a5227c235ec3170db5194629483148bef132c7d94507a3ce0414b0683550696141c29486da8b8f24bc33396888a3b04ec39885550a79131e28e917889073d0482041f1879202d494681f109065c6409884b1293d120e25881e3079209cc462945f251907c61e48273118a4a3412b81f103c201d20f8c3c904e6231494682572e3204b403a40b585e606049dd400f8b1a511a004c4df088612c40078589016a002439281f109062cbc5a08b4f08de1664c398ce319f2226c33683b519ee09ccb84448389be1c940f884bf0b1212c4985969511c60f542c98bbf10d64ddc44d88632b92599a004c0b5001e110c2588b270e3e4c2cb4a82fb0b26002467c8b291a3a2caa004c58907da00245948a8d1086388c3e34009897e1624b4a859326ee226c23786930ea61d441da866d110a00240178d412a51002625f858926ee226c44c846f076a1ba4336827305265c244aa8009160d07c633393630dea12c499f93432e8244440118a12816b003c22180b503e21c7c98596950b260bec2418cf90b7a131c5d945bd9022226443b955d060e1aca263d6950b26204444c89fd1136218c9808cf908de0f542c486e91c6a30ec16d80091a7e2554219821f25662adc4218c00890712c4b4a82fb0e3e4c2c2c48443096a12dc2db85b3090621ac1de8a550f8e19b413985f689075a542c983d50b122efc9bf83c31f761d321e1c2b307465bea17dd6950e3e16cc99f41f189622ff40078443078607c416d82d9088612c42b682fb19422e04aae862b1885) (q (ReplayFast.packedGroup 6 0x117422d86050c1632344b58c831912162430d8c8e93630edc04584730ae926a660f889308de1974209858714d255643e449a397fa307c04488930b9e29a46588c5707961e44c079798933b1624318426b8b3209aa4cbc3c92d79022660f8bfd1126161c377846f0111224e2e78b2f167a11bc2c38e6f01122cbc59a8b3d133a226cb8388790d66173c73789972ee21f5c4498413097e161c278845d115e58aa4cecb3d0cba161c209846f2fb5265e25f858708261acc0ab84f08aeb12fc13182dd12a20e7c41e883f26021eb48ee84ef0ae9264611581f29313303c9408c02918f25ec4634983826e40b24c0d0c917f925eea0d91e7276525ce4b983cb301e30624b9c829127324e49b08c149273304cc0486530b9e16fc34c875714b22ad434182610f2261ec58b89732eb622a41da87b123d224e2160c2c114b125ce52c9481162d01762cf805c89fb143c27e850c92e36024591496fac1a506c0a381451a42143c286802d010250424b6c3e11771023e04785b092d71bb49c284f092d30d344dd4573a8d215cc49cc46f17d90d86b9981a885fb0bf463642d384a20d820f5c2eb12720d9c0f582d292a70b8c133960d13da0d54195494986ee08344dd49478e6227c24a2cb71175a209460d494382f60b741dc95a32b19164625b859130c925061089680923324640f8493f82ca2482085c9bf2fda16ec0c790e48017002c0854859801621620f8c00b03e109d600582748893002c22448ab801622aa49ec00b1ff924de005904884fb002c13e49358016613a499c00b1ae924a60058db08bcf002c2f3492580162602491c00b1cd102de00580b69243002c66d4071801601c2039c00b00e524760058dc09237002c4ea491980163272109c00b0425238e0058da29197002c6d0488f8016367a435c00b1b2d1ece0058d928ea3002c6c84075801601d2351c00b128919be0058d8c8c83002c6c245a1801635f22c8c00b1add11fe0058d6c88eb002c6b3445f8016358a1c9c00b1abd0c760058d5c862f002c6ad42d78016355a169c00b1aa10a160058d4e8387002c6a6408580161902036c00b142501ae0058d4a80d3002c23a405380160b4a028c00b245d013e0058d468063002c018404d80160212021cf7b21e5008e0dd8f26803f1a4c327401d9f3e0e4a006c587130d002e006800b0efa265c00e801f1786270200ec01d0cd201a200ec02300a6013c3b9931f00861eca006c00d00161df40288517131201342db86a30b6210e44d4806b1f2e007433a89f51ffd01ae3be8053003e34fc142404d801a01340278281001626242d085b900460034035804d009e01b475f82d71322007c49f831709ce41ac7c381c3214d0c5e026804f21463dfc0e1906085af008c4c8806b301201b4337838f001a16e400589890b4226e4026804f0a8e288483581c31f0d007e4e0879913610076011800d00d6007c00e9809105204c4037c9fd0349008e16b800b0efa01ac0368023050a158422f4023862e12c416b800b0efa04bc011806f050a15849d9850d267e10aa18bc31d05af595c16b800b13721e6c4d842d7819625ca16ac19721c9003616a800b0efa00344e082d7133a162c18b42d780160b5c23f89911196265c38a8189271225ec23589890b220f845a1886e88ff00344e082d500161df42c68317930612c450589b085af00344e082d50b660c5c16b847f063b0c744d8447f80d601b425889830b1a264422fc8471c621d3216bc5b3001a270416a845f136212c44c1858b05ad117e006831d80161df45054317801a002c3be828485af16344ce953d1321003616a8175001600342db980910524d8416b89531232268c4bd83b704c616fc32f895113120b74345839f157620f4236930113064774a4084b12cb2565c277987a80d301a4037867509710036006806900de16ec0c9980f23d212e2189d0fd2186162485642d780d601a400f83cb301220a494392891e190b5616a85b700161df416b8189009a013c44742d785aa01ac034801f009a013c036806f13fe08fc1d182d723d24a24c048c9485af002c3be8a0b050a26c422185b085ab013402789870016014c02785b90a76265c029804f0b4a41bc8dc851f23750a165c889c0801b01a433780cb0086003205fc1953001002e4e480bf001601a403682d5168258fc028804d135226c44b489330442338c946898908be03247a1400b801602fcb1f89c1135226c44bd893313120a142e0865501921c0c640899d132e16ac642428593820c4c4d840bf817e0a142d59895031221aa142c0bf2aca1a4c258800b003e0074011847f031a2f3c47182850d262f3c258875d00d2007c38f894d2d2a0e8c2db85b31aa6211c3a69641062902feab286930962002c034801d004601b416b88e3137e11fc5e780bf050a5a542db81a9034a0f14ba9831d12210b5e16b886b25290b5eab286930962002c3ae801d004616dc2d5935105ae0c5c1e9866d05361aa218bc75d00d2007c00e8023009a013c13383cd017e0694097831709ba1b6c3c4800285af12c400e81a913fa0a3cc324285ac7e0a1416b8a2b13d228244a485f485af58fc16b89d117de246c4e5896b126a198c6d242d78cc2162c3a8891d05ae24dc4f090af113661ca16bc5c10b1619843ab868720060b5cc28896c923b1d5c026804f13ca28144b88943026e) (ReplayFast.packedGroup 6 0xdc6fb409b84b60522032c46500ca366428b808b029601546ca8e528117040444840658a2e03d402a815f126a01340b78e2d1cae08ec12b8e0d1bee00dc727873f08ba1534075406189fe041201bc0370b8216fc03080650136216a02cd1e71b31015e0458e0d00b2015a0a4c46501ea00fa02bc0571c9e05240a5c45d1cad052619985c50b82022c70682270b7e1ffc46180571c9e395c39c86148287116402f41058b8a16fc18281fa8203229472b80eb8b8216fc39f824f08ba1852045c3531c5a015c727833300aa17042df8e570e7e093c22e8615118620d41b9405f8b8616fc276841880af015c0458e0d06a6017a045c05900af022c2dc80572bfe069a045c5b9066617142e0808b1c1a089c3ff885d00ae170c28b852d0a5e39547248441094635dca7593a90345022e04585b91bc101962978e4900960154030845700c9022e0b2835b1c86022c0d994971b9d022e29681c11ca901862e185c10a2e14bc7248457087901661218e5680af016402b805f9c5a093c72b4059820a0ccc69e85c50b8216fc02c924709be1414722805f1c1a089c3fc884b0a1254ac724405f86b20d7c20b40599a7a04bc36b40579a7a141a02acd3d0b8a170402f80551bc2054c0ad8159029a36647278e2d1b72015c199834b06a60d5420b8e0d0fda040202bc0551bc205346dc81531b3204140ac8e2d02b6393c03081491a7a170c2e085bf1a6a050cacf851709be141472495fb1c89015602c80550ca236e40a5818f1b31015602c80551c5a05540a78d9923ce36e202ac3391b32052c6dc81571c9e016469e805504ce221202acdcf067236640a58db902ae393c07d805700aa017c2e285c30116355407581c5117a1fdc3d080911aee0be41848e0c838b016472b806100be17042df81c4811701646e783391b32055c7278e5701f6015c02a806100be17142e185c10b7e022c3d188bf038b18543098733038a0e2a19cc05923ce36e40a883258b72393a0e2c25b316504062e285bf0649016602c805f0b8a170419981011c9e055c0a8815d1b3236e4716818f020a0d2c1a983551b9e383411387f90f820712192c2f506420cfa0e2cd3d0336394c6aa808b01560c942408e450a023f0418a41018666015c02a805f0b8a170c2e083391b72052c6cc81c51c1a089c3fc818f0201071619c8db9029e38b40a58d99069a390c0c781c51b9d04066e781010f46022c0cd8d54867f07ec6fb43398666015c02a805f0b8a170c2e0833f1aee0ce407b810d020a373c6cc809102aa1e8c71687f906a6089c70643398666018402f81491a7a17142e185c12b0254ac91c85170a5239244f8843d10b61ff41138338867f018402f81491a7a170c2e080e505565604a9592390a2e14a472489f1087a216c3fe8309067338341a983591c5a105c0aa8d98861317142e082270666033c012925285f30d4ca97959c858f462c82381d11ecd035606a8fa6855b0ab40e581c71dfd0ab678a81d12001099679681b3037a3c42114c2c7102e4b7a10ec1750bcd085610a81370b4610e431f41e98b0e1044beb41e58c0211e20cfc3e115d905fe1ee84710b3a05ec38186b70d561ac435c974282fb16a4ab996c70bed047604484b10237046c08e808903e22ef208dc08902fa59645938a69183e12fc3ab82cf145a046c2c48c56823759640fb85cf1cde4464198821b2b12087489d802f005607940cf914f010601fc8b0842d0262456cb6d8fc7007210342ac811b06060be40bf8d392dda1c84b0885fc82ff07dc2df943712b223dc3f588070bd64cf413082650449006600c836082fb144408e80890cea4ab45de411d964e314416e817d01120474b2c8a6918aa0edc1318fed2ff622a208ec0890ca60e442e78c1f1cde276408e899d150d047616e848104c65fec13181f70ca60b744548801103225646f29481150a0c3c51a860b0c1a04740bf417d90520e4460f817d183e34e432d858917c505f641485bf0ca605f457e8703198105f632985bf0b1218c454a87031669022660f817d112612fc5fe846f0b0e20a40f4827307920224bbf8413113608a44319709126219b469c408991261bbc5fe8587097e104c04482ad09e21ce40be8829198232fc0be81e917fa224c25f858704525c1c0ba93bb0d9e1b1c3778413055a521427842ad8b0e104c32e846f2fb621e20f4c1e9177908a620986ef0b9e226c44c87ad260221dc47c94a309f20c1c6d541e982fa022444986ef0ad608a42e881e911de0ab46358829191e31dc1dc876e855b07a442f80890452174c2e8846f183e161c246422983d205f444988a90452528c60f422998d608a44148c8e84530b741dc895883d3224c0be81e9112a5ee460f41e98ad631ac4148c8f0cb631dc318417d8112224c37785bf0eae268c60f84bf135227744ed8a6f178a197c0fb82dd076e098c3028309267a2a14144824d02fe26c4055811d0f860c3c4a887fb103a20640be930123fa1fac2ed954b081a1e940f4833f055a08a2184c3b705ba07dc32f84bf0dde201440388a3103627ec47b85db061e0c2438484ef06da1cdca1b8c8d26de323a0bfc263076e0b740fb865f097e1bbc3db87c302fe183c14488051002206c4fd91fd0612552c39b8339080508a62f582288c1f26c4055417f84c60edc16e81f70cbe1bbc4a8883902fe02aa302c4bf0c1e)))) (q (q (ReplayFast.packedGroup 6 0x1f1c25a80a52bda10aa028c06d003a158437b94550962110c2dd84b7096a24cc14280a509fa01443a394672c821f1c082c42b005234d4c3c80cf020a065c2c185b0820b5b44b1a81a9020a06242d84105a9ba21ec1f7898e814b1bdc333933f10ae01449d9406da71e007603684b108862fb40c189551a7e068c2c58c13308606d43a6801d2c22100408280a4844f34fc4aa856d088612dc25a8285088e51fc200894a836b060c4aa82551a7e110c23084b7050a4f4a0c1c183034701b4a2a8c1c830701b42588bed0b16304c0c198430886307c5ff8c1116e2305c4538ab4820b3e7c3a681050b06159c0c4949707e6560a0c1c06d09622fb42c58c13096a12dc142856d096222cc3a6801d0ace16e40da86a70d4a24a44f98b2a81ab16fc2e08c78814b484491f8fd91a7d01b605285b9014a06d4036401db0f20072036c0a50aca110c0d183250cda4c8c226806d0962137cbd994551d1e03540d48b2b168e060c113847483470c9403684b109be0294bd9856728aa110c747984308fe03541f984a70352068c59593a906f608c419d898f1e321db41418b7f08a230aa19cc5650ada12c425b833f1aa50356a75806d0962137c05297b30886610c23f83f3094e2864aff819501aa0cea192c325014a12c426f945508863a3cc21929308fe129c1f98a25067257fc2dc85b31bcd0ce694984430b722862192c1b501490a66001833b032e035627780d4814b02943a6837d06fe1902145c2850e9907b60b489352e8a0c92052c4b5096e1d3449980a50b76164c03684b109be5ef4221957b26fe0a2c2d883f503da0f9419d84e706a907b6a2a858d07ea137c00181ed067261dc19d84e709c60a642098e5f17460d663aa8717134a481219dd0511ede06dc8734339974e34346608d2d15fa04dc06498be8517137ca2a84b10b563a3a052c74d0b6e12d4b2084df28aa12c40429879014901b625b84df06721d3408b84b126c612d42148029019e110c32196411da201b417d85b11a86160c19d81ed831221ea08bc04104b24d8c2b6961901ea12d408b894b12660a2c0f6433b8dea15b403683390e9a14dc020936309be12c4214802d2a3a0cec0b680d509d60d56c4d9054867701043a68259096e013219cc5b300db12c426f93630082091420d83390b7201b436a8431036a2caa19cc5bb0e9a0964492424588ca10a20dac5650ace15842588443096e19042d996950672091465081b4848b159cb8898790aca15f436c8f9f04b235240f9866e836b110c2d985b9036a57fc9d4898709621584a2a8e8e836b110c2b285b3096e16e419d81a529d606d47dd8280836b16cc22184b10ac216e408294550a8a15b4a7582812836460412281b5004a3a3c36997b313fa0a7c899433f8e8624cc3a289ea867715b42b086d70b6616e49bf8280867316e4a2a856d125222ac35386a5141e27cc0828f9f06720cec0d286d705010ceeaff8e8f130d0ce62bf8197047a06241e94325b0f2160a184c92930c90be64a985f281572a14055828885d31cf44da42c5871e4aa412c82a285231c7c99f41a3ac1a525c0d142539d5606dc0d78e9727523ac2125cb75026e3082122c91700d9089e26c840680ef01dca5141fb8eb233ca0e2c223184d03fe94080fe836b12c431541618266131a0abc3331d8d05561628c1e82a740d461b40578c7a015a066c7630199053e265851c82970bbc015810d06c9052639990f8828712fc7fc413f8eae400a087c26907be0e62003d1a5234e415c7ef91a109da001a082c6c71fad022e122808a82033b6474981d11d4d03ee5e0897481ef074c0ea8efc81e704fc0a284d7021e277a077c55106ad026e4a58252812305ac761408ba296091482b833b22d9019669a9477248d0186b0691e7128e491a02fc4652b6e58dc214404b8096115417440598d32207a02bc645052224ba02ac4cb0a7100de01b8db900ae37842db8e5503a2071c02a4057806e36e40d781b700ab373c9d48d76806f015c02c805700be19446e780fb006e391402a85c12972145c030885507f239242978e4f09da54540a1406180be00dc722884b02860c9202fcde100ae017c72795ef0aa6373c0da8e5480bf015c8f38d99006e391402a845909da017c425885111161f5c2a494f90a2e022a01bc0571a7a00dc72780611bc21944929888523ce00b42818ad10355018601b8e4f00ae34f40ee95ef24a622148f3802d0a062b440d1403788ca00dc70f805700aa01946f080e100c202448f38d990136058c716824b01de03cc724849b09be052cb0140f381c2012c22a8e4a81df019402b80eba3ce06b204dc05723ce013496c80ef0345024601a80331b3235540af80ef0099018611d807f00f601946f08465006e387c02b85c50b864b6409f91e71b9e009407b8d9900c200d47168d491cae383422e8049019e1e9c6bb80910f41019623280371c3e015c02a85c50b8605846bf865101e608ec6e7940523ce009407b8d99006a01847168d491cae383422e8049019e35dc06d809124a9018672b8d991b9e03ac45f87cf298a394a01bc09b1c5a015c01b8d351b320194727893f0f9a08ec12b8dcf00c237da045c5411b9d019604d8e2d00ae00dc69a8d991ca613ac02a873d27b6392422a808b0a9d00de04d8e2d08ca00dc0328e4e806f03d40b2893f02de08ec12b8e571c1a) (q (ReplayFast.packedGroup 6 0x5ae1738f34823f3d8c77983051e7d045603e85ba80e304540b580710ec216ec0f082f902d6001403881150b7611fc650958505ca12d4258892505ae047c1d88e8f27f23afa08ac00502d61d442d840bf91fa30aa002c0bf000a01c42dd8789022a48ea05fc0050e5602fc17288e7031e0ec408ac1eb2e2100163b0826705ca1b6c00284cf00e212c408a839308be350400f866b2a7500163b0826705ca1b6c0028115863a4a52002c76104ce0b9436d816b017e001431e866d0cce0ec4b4c811509ba00bc101821684a7094c75d4217842e3492101c16b0be612c417293a904ce4aac05f807105ae3a3c0ba8ee11e661ce460d8c0b158200ec61a400582d6099c258876105ca1b6c349929526164d3c2db8005003e2f3c13c832482d7559419182e504aa0ec40b58761128e0cac3208203062d0cae3b0894705ca0ec491d896903e60c5e0c28316864709541fa923a84ab099c43583f502d61904a1982e504aa0b5e0c782d713590956a19816b04ce21ac96c807104a90b5e12c832a84ab4fe4172826705ae1934ac284b1258a08fc4898e8e83d70b9407a832330d105ae0f5827300f205ac809971083d701e404082e504ce1d8491d83b1067209541fa82ad0e6225a44ca81eb12ca06544a5980130be48b212ac33904aa48ea19cc2e5076248ecb8d815f1329095603c808105ca09541fa40bf817e0cbe1c1816b8256265205fc0711e061902038c2e500e20cac197817104b21902038c16b0c820b940b580bf2e2205ac0388469067e559419c433f85ca0ec43b0923b0bca094403d816b00e211a41fa833904ab0ab488a425184aa09441944339825e15a205fc323124101c605f87250e3e0fd403840bf84ce01cc1728339277609cc05f4339825e099c038833f2772063c19c8748867f09e41d485b909620c964fe81a880e311a4172826727ee48ec19284b700e25c42192c74306520c84b88432384b626aa190c0f52ae10ab61bb837900990aa639c9184849b132ca0788b723cd09262a885a92d8e03bc02a844923cd089e0c4806a83db346408e8d26836b032456041a38306032456287971585060e6078797181905b657e80c9198105a6607901d1819054e2ce859f181d054656e8c54822f054c61c4105855a074c0ea81cd1de903e60ea81d31e0d03ae78e81d1200d036e06d8c0881cb46ac0e88f7481c75df488f830722cd0386715859d21590226044919a81b730343cc8c0e81af30dc3248c32819f16342c58c12814b143426795b681133fcc181918280cb1944075406386424f32023cfaf1eb23b9c0dd8452803f1d7400f40418646191a01fcb0717f500b64148bf728aa603cbf8965730224d841da83cb0d7e00e42d6802c8073022463d402d97de2fb425f856b0b624c2c1ea802d14da293c521870f02f63fa2016cb13113e4afcaa58ba880431d34003c02d0042001c2db9694805b00b47f540218042001c0b6803906fa190201cc00702da590401680510962110c3998a37276e586c40494b930f2255402085b7089a5ef42be8ca1236646e48378ff3237644cc2a54021800e05b41c08640800f12dc25a8285126600b4b2083d70042096c11393b70d4a00fc08b80392c820f5c25886a52f7a110c25a844d00a21cccb92804707da5ac443d8006808f05d4b2083d7264e12c42dd859328aa12dc028856d03125e9c1e48a290efa06b423580a7008e2fb460985731136218c2488c6f0cba3362023d45500a2110c0048c0d186e17844218ac2807300b401086a50d4e15b4258852313e60692010c4b7096a0a14016844300424ea4abd80512c820f5c01c84b10e660dd403280472206432c8849019049a03e472690f500c653ac06f404780a2011c83481af2149011e02884b10e66029480390ab2116011c22e824d30410296ae980a5035e41c2052c837049a038403181af20bd01967d68f99035e3e82010c02d096e12d4142964107ae00e40328020807301442588733006a00e41868fe52c4634fa032c4b7096a0a14221957a804359041eb80511dc20144010824d0492090c73e402180a202941ba84b108861ccc34c8021116a018c03288ed0bd2185c22e845b235d029602380e280cb22d41ba8733086a3ad495087e91a764b8c96f96da80c71a64b1197bd086a173c7cd861880430dd4881802121963cbc22e80db2c724b8c78b962310a500b6028844302d200b425b84b512660a1469a806302625d1401280cf0565018e258802d096e12d414281690c82096402084430b76515449a964112661bdca3381050a1500b6052818f0962066c221806502d201442b687330d3251540ce964101ca1d1c99f83152a2e1b1c27d802d004a10bc06780d702a25374031904c82a35b4432040d7876209ccb57971080c7011c894919d232a3b4c8c68f6b02a2035c03140cf896e033a072c4b72c820674a2a80a50d9e063c38f8725075a05a40288443096a16dc320893303da3284b6880e4814b014422196570dee029448a819d0336063c3a394672c8261e4b8886cf0b6e160cc0083b119420396a6e919a814b1bdc12d80a50e8d01b633682a880a30144036801d0ac212dc25a89351fd502963928fc280a302940368051003a1584221884728ce5904c3c97110d9e1c949d985b71a6a15f40c7819d076232847fb8f76814b01b4028801d0ac21bdc25880e50e8e) (ReplayFast.packedGroup 6 0x240463843e5920249d4bb543a187c205ec1d043d787d2334458243bf84c61be21c5c2db0dca1d5c38881370982330c41192750c5a236a1c1c2630fe61adc92542d78e1e045215ac145028e01fc01592450bf508de1ee8c3a822b1b9416e8cac808301042d5811484031b34c55411ba0c61cf481e411388c6414a033c0670226046c1008237056a20a494082d726c20f2c944855d1272164c5228d1519ca301216bc11b00ce044c1008237056a11bc414865726c2291419e82d711520e0c1c58a4d1fda2eca1c5c17f07ba295cc0c8c0487072c2c0bf8b1485af1a0c3ab87b10d560b5a19ec26104d2293216bc6830eae59543d889770b7e1adc35886b912ce2eca15ac8292502195c34c8a5d16361b949b08d3319aa30bc2eb88a910fa0ad45d8894f20fd0ad694083cb25121574b598c130b2616b45ba93c1184108de089879b00ce08dc4148a68846f0804089879b164e046c033869926c2310cc488fed1152219c11b8c392fca2ef416b9819039a07245948c0e846f16fc59386570eae11bc08e928907962ef413187f50d3a1ec2100d80900cd046e033980900ce20a4089879b0d324d841008981164e29a4621937b2b2e4a1c08d86c5177a30e48f6817505ad0806414869904020f2c943855d2d6638bc52a85ad070e44045b68ddd059e15044c18bee840320a49b0833d056a18241008237076a47a4b5483d51d3908069408b151636080458542b5a50230146178201176508de9b0869920fe1824940882926c20cf4bad8a5714ba05fc526420182fe2912089c067022620a4532411380ce25c40338113186a302c238820117f2167411b8bb90796481c9448c3f2f76306a11bc067022630d4605847104022fe43ab868102f6098c1db82dd01fe5d5461f9381183508069bd9597250e5f248f486fb18362ee459183b5187e05ec2ba411398161a0403397e5177260249b0875904c64a7c5918c3f05ba03fc235846d17f219d48f48fff02ea06641cf849f107a102465b40ff8b7e19643a787bb0d42228ca4040fd8db20bb4089888e817f47ec9894067817e1e7460580bf0f3a03fc5be86990a220e0c51c85ad00821a545608201188e03242ce822100ce12fc60d8d1107ca2d14a5b82371e95019e05f879d0d3214441c18ac101fe2df451c8695188e088403380410402167423880c9134e0f5432285ad0ea60e2c9dc8b2305b61baca5580fd101a1a8415a438b8ea605d49d483a30aee3d2c7b6869f11321d9ca558b22870702fc3ce8c290d32144403e80ff16fa04dc2d18383213616ac2dd8ac129720324c224383817e1e7461485a301fe2df409b871d0d3214441c18c4715820324206438388e2130432a875308723b14441852681ff019c05f879d0d321444baf872b1cba0faca5282eb181630a42d592cb0a2a0804623821f0be9019e05f86550f3a1a6428880670e562b0460583d7019216acaaa93ed0c86311c4df92c527522d44614844f1bf1019e05f879d17721a6428880ff1852019c56040af8b321c743a980af0eca0f62033cc0b0706019c623438396fa18dc5dc40ff817e1e745be86550ea61a642888a39134e010433d869518160f545608201188e11c413488ea817f1a6428880bf01fe080434c8511017e314c6068ac314721a5462485ad0216579c72e8b7f306222ec961941e821762c441e889b077d02fe34c8c2b0a22042c9f685ab0402303423880bf2bce09ac44d98b1158502fe34c851127da16ac10092cb07d602fa085c6990a22042c2d5838282171a64615851100fa314c1c18c0d1892178408585a330fe3b5c2ea88ba87070e0c62440bf981a314c56186991856534c05f856b0a2203241c5840d802a0a8e219969c81ff03bc3f8975f01fd005ea2f801684031a6484d8c3680cb0194496418780a6238c0948701006210848f9414990a6139c2778faa82033f2c08091b109de3fc2080c4eb082d03ee8738f6f037e468a077c0410b5255bc3af9773258a19bc2d795732d8e18ec3268643269a101ca6880ef083209142ab855b0b72101c1f88987091e190443d833b01f604042448c9081f727cc0cc892904020a8a020c5a9081a03bc96286432ae6061cbb9817529a21a64ab797c30832119c2dc841b008203ec0a489870b1a288c5d28be514661c5c16f947915ed106e9b0912d07e235a46058a27148910662d496c709a661c4655853a882f139c7f344118fa22ffa206c6992ade55ccbda92d8880f1944af785ba88071cc43a04401817a213a1f2c55100f90f6616f83d9098260b413584c130550f7e5dc854717590f5e61a8bb902fe302a1c9cad315e20e3e23884390b2a38ccac6438398a630341c18c36871730ac5618c0d2282005461b438398561654368435f878a063c1af42659e5a099484681b11eb505860b091792086146c81e41b983724234b8a90d286f306f40d98f0e8247048c0db8626838f071c0e58f0686bf0b94473433f9ec2460c0e8904086730e1c4c38fd1215a43f42c5910080ab479c02a896e865758340d24325a6ba2dea191c529128d0c7613386bc862f0fa43ee4315a6e21aa2083c10706290b9e0648bc885af0b747f68263076e603212ac807260216fc13183b723ba520499e909f0d36121430842178b7e104c237865d04c612fc3ac87c903ee07f4454955d0f021ec2101ccd712fa29e20f5c17b2ea9))) (q (ReplayFast.packedGroup 6 0x23e16e93d51ce220ec41f89fb0f5a1c3c53b976b14e100b6039882914c600e4940882930124d840398043189a00b431a92ad18661de41da92c70d2a10d4047809331320294587409384c21d5c61e8bb718323024622865f05ba12fc23880ca805b01cc01c9281186600e4021928101260f2c9448a3926c201cc943855d0b2638bc0ba8973291e2dec626877d285a508c2bb802d2742339467d4093807228e40398043189a6024940808f01262eda052cb551665024e5908c3305ae309a047c04326c241fa039c067008700e438f8043263e18d42d9878c8087526c01cc0433012023c37e803926c201ca01cc0430ad6023c37e80a512e600e49b083cb250e603c2cf8092814b20a404786fd3012010c9b08073011e1bf40219361014a03ec5d68bb3176e12c45d481e9175503ee01c8066814b00e403380fb014a60240219361311630242588c0517d6085c58a40fb94ae029604786fd0072010c9b080a514ca297c52c879b03d2298c2588a54814b023c37e80393012010c9b080a516461c2c07d8b3907ca1bfa07dc03930120294591870b04c61a2c02184710eae16fc32f88ad1be50296021803926c20f841db868b0b36552c05292bf0cbe24243c1870b187d032e2e0870d1a550296345840c811f023cbf88039014a318c60f40a5a6c2602401c808f0ee619dc3bb97f126f6010c2b584bf00ce07b4626870b0796388461e8bb7164207f4531409380ce31345fb8ce51879023e9bd93610196023c052850e811f1ddc0ce8197019616ec021856b011d00e69b086f32cb200e406592892cae13f4049884700f608d2049c03901961d3201cd3612cb2010cc04809300722c4c5f988290f220f3c52a8ba90ab20f844584093b012010c3ab856b26c211bc039809312e62c5c60a8bad198a20a4a2a8a591832098c33f80fe81274d84021980901262c7441486330f22297c1da8bb304c60b740f5409380864d84c0480730f22010c37998090dda16fc25f87570b3e20446df955d11321eb438487210e4a21dc48388cf25fa1acc4cc82ff163d01ce08e8c42808f05ec2cf9369259a15ca021c043008e30d40398c390f3630cc33492ad07e501ce03980471052010c9b08c39186a2ec41f0980914ba30bcc0c8b1a80e70f2c8fc404780864d843c89455301259644148c39185e2c6c5d88a5d18662fc4c0f82551079010e9b09809080620a422380730cd2595ca2a97f1301e010c9c996c73092065c3218315275203ec2dd80832bfe0a5c0238fd1060a28947c7408388fa193436380ef0ab6190448b8639066e04f44c88030808701ccc078669080620a40218199092e3ffa021c5b70b664d8422096572f7a16a404997e528aa111c414980901060424021896d07e64dfc0cf814902c60caa0a4d5890676080c14c81b70912139c0a48eb28533122427381491d19080e24484e71d4a05265e88eeb0405010e2db85b30b26595c34c8149033e4dfca61804309123ae474a81b71d51067e9bf8ebd284e0c7c1aa4109810616dc2d984412cae16a404997e50b26515434c8447105204240a49103033e4dfc685419fa6fe530c69d4109afca164c2188108829304241ef854707c2622c92f8a58810716cc22085a90126603cbf28593076a5154223882907e6112c2e58109158241945dc4073880601cc07d85a9010503ee9c9819311fd020e22080932fca20a422380fb032618cc47f8593010503ee22080932fca20a422393930b2616d407d87730c76160cb208082821330045d7819f14b503ee379808380ce03ea039c40300e604240d294eb087a4e4c7cb957305aa4d8422088292f7a125c4fe85b32f6a3ffc01281410ee21d1c22440738806042416a97e526c21104414844700e6164c2d4809301065ef42d98149175a2ffc0cf8a5881074d8420184411052111cbf282d5021201cc2d4857908a25ed4a4b87630eb65ef49d48d730b6606b41ba910506ba019c37981df0fca228414c8083047d0a661a483f08107163c1f9844b053101ee041807b09711146049859301f7298c5db819f181101ce16a97e526c21104b6382450b7601cc2b3806707e6112c9d480fa80e701cc9d484412d8e0b5412297e526c20fcc22580fb9c4203ea039c5bb272a1d6c03386f30ab201cc4f693a9090d042616a9809248e4d84220875b2f6a5d140988f971c260424b8186f3269a11260338e210585111e414844130124d845898a41163a19942df97e516160f8413184471642603c1da8aaf1629111ec0497e51616098c2df86650f362c8c94f931f0c764b1458c85a507322c52220c4b12fca20a48f4956f2cb211040338a63176e30246138aad24bd11060339834880760249b088292fca0b5460f8403164e2ef45348c4313121f243ac82630cbe16fc45497ef158910f63bb98590ef1100e9b08c4330120b5460f8403165e5964258806716b10b5606592890dfa0b545864403afca20a45fe8bbd14d2596433a956f08ee0b7413183b718aa30b47ff84bd0e1e05d44fd989c81fb55cc2d480fd080510d637086e5169110c65328bb912da497c605432ba92e0caa217c471162905260a4885321e613ac7d4442d82f651e2215ca8d183910a65018ca90b3e33020fcc1f91779106e25a844c86931c941a4441991824b34ac64113982625ec08944178de24f12206c26308e21d54aa597e9257e) (q (ReplayFast.packedGroup 6 0x163e55e8ab3157215f6343838e82371ca4393872b013e1c7c033855d083605242a086cf093e1e142d9939d0af204dc2b98abd15822acc21c811a8af3131c5bc8b6f16fa2dd45df8b6c8ae70f8c09b90551dfe40e4064873d181515765bd8abf188a08546044553a052154cabd91490e7a44fa211c2150921027e211872b0e4e1c7c394875d0aba1e1c3c48a5b03a219b45e7809f0ae62adc5b98c25180208840648f4b0b3a3084bfa838709e63d122bacc9904422e1a2b9d21130f11576211872914b61b3ca48454d956e0f8c5b9449fa7f24ea41d944238e561c9c38f872916e630946148ab704c20f8c2118c270d26127c290c3c500e1127e6148b7309e62c6416d854d12c20afcb0c8c2286af151c6b487991d8d01a6034849e842b0884344821480ab01541ab40fd81fa03ba28ec44319cd13862709069200a41ba270c4e1237614848db44e1a00a5022214c4c70faa2bfa1acc47f04e107460338c268047074401141eb822e10a42ce9022814b0bd42d5859301de137c1ac887b0a3a2c2405284e103d62dac9e08137110e20ac66141eb89be07aa270c4df0a3a07b45f343598b560fdc07783590b561e5c293435990f6164c1ac855d0a4d0d665cb87550b262a9c5b38bd5155252d416d8137097a240c6f583591cc636f48f384e08abb2e5c1dc88e103da2b922a7d8c51b4e31ca222c4450e590ffe50d83fe89d30f1446544e189d613a42708d9d11b91536344871b2db1035e8ca91af1dc646f45d09130805b00b406b4117805a045a0fcc02d03f10ce60168338885300b42144169805a05a20c1c02d0305036e01680da807f00b401f4313805a0c4a0b6c02d02d9152e0168a8e84e300b41384549805a22222a3c02d21f914ee01690868a7300b46694537805a4d02297c02d1b0d055601681548a4f00b42e64525805a325a14ec02d053914760168a228a3700b4a6e4511805a1492284c02d1d1d141e01687d2815b00b4056443f805a10fa282c02d0a21140e0168ad689ff00b4c3b4341805a0d0227ec02d26b513e6016933289e300b49a244ef805a4cea276c02d1881139e0168a3489c700b451844d9805a299a26bc02d17f5131e0168b7e897300b45b444a3805a2e7a24dc02d1731125e0168aee892300b4561448f805a2a4a246c02d15cd121e0168bcc890b00b464f4481805a322a23ec02d197911e60168bd688eb00b468d4473805a33d2235c02d1a25119e0168c4888c300b4552445f805a2e3222dc02d1a61115e0168ba488a700b457c4451805a2eea225c02d181911260168afc888f00b46814441805a343221ec02d185510d60168be8886300b4683442f805a32e2215c02d15e910360168c56880700b466043e5805a323a1efc02d189d0f4e0168be0879f00b468f43cb805a345a1e1c02d1a5d0ede01683d286ef00b45924375805a317a1aec02d15950d560168c74869300b45c2433b805a2cb219bc02d14fd0cd60168b4c863f00b46754301805a2e3a17fc02d18390bce0168b3a85af00b436042d585aa0b5c8d084eb1fb50b5e27684e71fbd0b567ce91a685a701ac555827d076611ec23e829985e600c214bd4eb25262b7a12ac02d03f22eda126c02d186d08d60168c52840716b411a82030b720fb4889834f0e9908d62dc85ad27da1ca472e81e11999080e51c86432aca077496280670405085e2ac806684072edc6198c0905c22afa00ec02d02aa007421541fd91a24ea40b341ed8dd207b40168b7d30b6045a0f6cb7d05be00b40338c4d0a2e129c1f88b7d026e07b425881fd007e09c44eb41ed96fa129c101876d03da35a2101cd892f0907f601684b1079a00fc2f9858d20ad07b64e987150dd212f4be0890129b22e2c2d2877483d71e5c6b484e500ce2dec0fe85ab097a1c3c0f58dad27da13940f683b507761a7c52596c1123907f638786e9097a42042cc8967093107ae3cb8d6903d60ee438784bd0dd2019c840848f0b12187434992030b260f543c941eb89ca1c3c25e806703d60ee45bd81ed8b564fb43749895288a4a1436683d52406187c2c689bf0afa2a645c1817508d65ada0f5c7971ad1038e0718300836b24842dd416b8fe20ddc78289bb2c1a0b4c0b5891d034711fc1f94107835206b43828106833f0f0c11f417d88e250dc47b88ef27ce234a0b1c02d034606d20a4c189137d048e0168f0a823b00b46c18c56821300b421540fb8aa205f2065c185277502ae49d9180814b2e6c5ec40938d220c22047c7250ebe099c3f8897f246d01ce12683348087170434283a48073048c8068f23039e434a016c039250220a4c049361008600b4b2b980f2aca436c1da83d500e6304c047809314be29ec5408a470b7e12f438790311479024e0478073007200b486d83d500864d84c049281163630d4c0c8c2e811f00e4940802d00e619a49568bb080e701cc01680392fe21afc94a85930cd24ab4ab2965700864d845dc8bad17662ebc9ec84b1175101ce047802d00725fc435f92950b26436c1ea980f076a5594b2b807326c260243be87630126098c8e9883d100e05ec3cf90c712163d3492587c10c4211c423980ab03ee3012049c17b04c6024c217924a812712fc2608b36811f60244148a4100724d84414802d2fe21afc86d83d5301e0ed402196570cd24ab4532956514be4a542c9808f14a629449ec84b1149d) (ReplayFast.packedGroup 6 0x4a4c0d08017000503d63b6823e802f018c080819116f612742d5838d064e1cac965814b006202540d0836505c60b644d3844f02ea164cb0e82cf0432088c1da80f5002d088e94982bf047e088c5538ad315d62b8c2158a9108e2250a111c223176a0b9c5e4978b17a5088e134839d107a203ca148cb31936329421787190eca32b210ccabf07ba2eda0d0c9a70342527ca4b41a1934e583429182ce8323018c96589a7066604fa080c0052616046a031c6990076019ca2785b70d32019c4d3807d00c6027e07a951280c71a6403389a700fa088c0c895790e3e4dfc04f80630e8e099c37b86f509f6086401583272ff20a7c0d240638d32019ca2789a700fa5ac432286350b2655e438f92cb2cea0a9420083b5033202e475181a10e8e1b7428680630d4204045f68c1316a61492111c19100ce5ac432295790d32096412d807b0802027a0c8c067134e085a0b0c2670d8e542ca89816f25520d8a04fc9a700fa4b2c033944f0b264dfc04f41578e3232b204fc09f02ae112c0b0849082fb1304b9c416181923d3c1ee845082af19540ab8ab7184230040bf8bae82af019c0ab8bab1566295c60183dd015e0eec8aa8b6f28ee0eda0abc4f102ae2ec455c83dd2c99055e32a847102ae2a9c51d83bf1579055e2388655067a05fc37c8bb4813f1a840e2969f0f8a27145da810b1579018e462837920ea23141bc81c91e4100ee0a4809f0236055c03e803b07d60bacb5994a5093a524424f83b503260b3c2c9806702c220cc0cf823106fe0df43b28223219e01d4a2083708077046c033811b02ae01f401d957b0e9900ee002811b02ae01f40318149013e05f4a33937f0b76164c32a875d0076433c3e28681058216245069373047e0acc064878b0752061451d83690506094a01dc11b02ae018c0028149013e05f49bf82cf19be00eca3381908077092c6108ab700763002125c29704962a5c13c8ab8852f2dbc6018279826e1612125c0c90076092c77c419198262ffc6088279156905f6167807d29720784a5b806728ce05f40c88b7117fe304455a80c9026e3be20c8c6e90ea61d343a38267146e586cba4844d032215346108b73156e2c6461290c7199106460c8858916ea300c6188215157106468ae90330a3e457a0bec6550ea6088c86787c505821664340978108e2226c4368ec5283e12941518abc80c7046c03383c9123202d408d815700fa0014c49817d00f65ed4031882127921d32031c1ad0542018c488874b04ce04c20bec0050236055c03e817d1232624c1e481e103220a8410b95171011085e03e874c82fb0ce49dd4157823603ce4d3821701e5046e04f814902365d7c51c89a70b5a03cc34a83d50ab22afc604909b019219ec322863508e2167462283250b8205f453183c910ca0a5c7a5411b800a052408d815707d60baca528515043e309c6048c330bea31120bec26116ae62ba0abc11b027f1574613411b813e00140a4869527da523c5bd811b02ae04fc2ff843302fa2afc60498b7186505f66638c1319262b6c38e8ad8827f2dec2c98e6102fa24646138abf181230cc5908c1917ee387438e868f01920b6c31786611b0204fa0bec59318322afc6048c331642298c2c4817c82af046c34a948f16f600149f682b525960c4c1d197491cc2106c488815707610c4e08d8695291e2dec9f6859325960f5404f814906be106c18985b50a1a4f6cb4e4313834e05d4189441ba8ce0e1a189c911062631321afd749025a046c34a948f16f600149f6859325960f5415a809f02923984b0d891102ae0d7c1d8c5b71d350d7e62681750627426c0e8838b1641046e34a948f000a05243ae83c5131a17ec9b28927087604bc764409f813e0c4c08d83378ab203ca08dc43d023605d40a4844b0922093413cc5a3098211c4b46857682370c4c1ea8279000a05241af93bb059e13f49bf811b07623004239848d066e032432c82611ae225e21d8c2cf09fa4dfc211869527da0ad42db8e4082372dec21784310856046c09b80c90d2a0ad477c435f813e001419c89af07bd0c4e13c809f000a4b2c3c789a70236191403e831306720eca189c9a7000a09e4965811b00fa4dfc04f854106260ce4a4882cf09fa08c219cc6c70e8d0c4e0028193282e1d1a13cc09f000a0fac17596b3294a5d7c9659491093e052c0c982cf09fa08c48c08161a84e1d3208dc45b086103ce1018d58813f019c1ef40058e3e1c9c395809f01e60524037872b0e521e2400285bb28361c7c29084b126fe0ce2002c313029211f4037872b0e5252e43c4809f0e4e1c7c36686cf0d7e12d42dc844d09c2046c0ce800517ba0e1c3b6854702c1046ea5c85b9096a113427084b12776046c1d881ab04f227f208dc3c502350c4e037847d0e561ca4a5c8789013e1c9c38f86cd0d7e05241af818f023616e40ffc41b09c1046e1c394b90b72143c18984b5089a0582037c11b03fe16dc03740f380ce1572037c47d0e56046c36783b304e609e4322849f0d7e000c8f380f32e4a4e74037447d8e3e019c04f872b0e4e157222dcb7b085610bc10a83c28847119c26384230895046e08d871f00ce027c3958727070e0f14038855c88af115c22d8453042a11f208dc1490e521cac2a086cf093e05d438f8067013e1c9c2ae92850af2046c90885950b1d15e625885788b2b22343018221180d))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2459f85ef077240c43df84bb31562fba00cc337184e00ec1ef85890ad600541ea84df0b320cf40bd8339243215c444d889f257e2afc6048b2114c64a5c13482e10d1e0f3435c895d03ba00645fb428384ce1d7c1f98282867305ec4ce83b905ba188c310839f259a5ba219bc33907be314419b8b2106be30ccbb9956f2ae62edc5568e6517ed0d7e19b8b21067231441ef84930b3e0ee41de8797176e298c62681f117ee16f44308c3c866f0ce4628833706720f7c5bd80ef186631442c484bf07ce1c5cbe880da8673022c626833916f6139419ec03b176d0ce651c864307be08f45db8abf18124b1461985130ed605fa19bc3df0f2e31342ac947684fb062413e432d8dea5a04b7986352f250c96b6983de816f479410480b710590c8e2b08267025e0f14a3083f50756061449e431387aa00520fed4b703f90b3e3858715185106d60b2960503690aa62e4876d18c20aa48bf42cb9ae62caa160ceef21bd0afe8588f39036e407a15ac4eb1cb50a8ea6b8234853f05fc248429784ce0a0a08ac21f02290a0e392923728ee0c8c4bf42798b461102135c5370805096e228902b1779061e708851a81731cbc2fc40b3817202cc0c34249aade0922100c2012aa9094e0c482d28237098c08d424b8caa1764498423d87d6005211cd2411a021b0a11bc02b005e1072117c6430e62150c29e8557269608bc2fd423194c22c7c1de846684473c9478d8f1281cb039482b4203802a16b42a882030b75088671a803a84330624a3041e594ea2a0c1e38a7c839b0fb400a41cb85e25e9a0e3c2cb25e1016e09781e10ac606b4a0a80b300b500662d08679017a00620d0c6910e42008425a85910e91016e09784cf09a2016c0294191880a14fa0c6c549163505f60be8f1d039a3dd20bec1d503964272075cebf038e03aa0b0c15721063cbc0e5910682af257c6f4414b87d2124209fc4bd0e2a169420b411b87b648a492b4113a6d20f8457d410182fe1dac0be40f18e320792045c337002901fe390874880df09cc33985dd24b65aea031d0dd1ece263c0d892d92129005e21985ed2c86111a00ad2cb134e018c037872b093a4c2c2d58017085e10c421583c3079611c40648719087217d43e58015043e21a4099836b24ea0bac13583d2802f01bc24e85ab0e564c2c03192cb134e4dfc080807f071a005c22780f080ff01bc395930b00c6046a00bc06f0e564b2c080814b261612742d5961d00c6269c3ae8327031a025400b87650ed219ec0ba813f022616240458eb702fe01fc64982d905ba14542808b3312ca5bbc196413f976a2f241c78bd280ff05fc65981571935005e080806f093a16ac39592cb0296063404a89a7064e05d49bf930b2c3a19ec00b80630b6e044c1578bdf00fe0cac11f411387262b8a080d37f00de1cac985849d0b56587433d80632596269ca5285b70202044c5ed8aeb194a0f74c514113822605ec84e8fb71e39045697488ae82272a9c5da82e7179212b45e941018b261d943b6876911da03c40808aa7176a0b9c5e48bd3000610e438c813300290406001817b026604045788ad315c610e4238871909822d2c84c83971fc504060bf8c0881e32f6c6788aeb194a08dc687408b8b162b1c5d4817f18b502160bd95d080df269c9658063027e4dfc00b930b00de1b3435f92850b561a4c9ce894d134e1d740428145028e25ec03f951f0a120abc24c4085810a022c4d392cb129a4a142d5930b00de000c0ba83270472044c2c785950af1022e4d3894d250a16ac9858693010a1b3400b939d070e55ec9bf85b3047e505428440858b6e4a1200bc0632596269c00b8101010a03c44a69285261616ac38497d90b6a52e4908929309e2044c2118579011615cc3b28aa707b22ae2089cab716e6180c60040f1934e005c04292cb00c604fa042c0f1134e1d74395849d261616d4a4f950b02c227b40428f8c802f018c96589a70202005c4a68693250a4c2cb0e85ab04461c242c98115123e06445538113091e114c24b848d02f60e2a089c113159a02bc5674113956e068448f86bf015e04dc21c86b50225068657080af15d1064648f921125260afc0c881a1044209a41184115a422164c94982bf047a06440d0821916062e1c5c58115171108f65538a9d15362a8454f846115122a8c4cf84c108e205ecac6876d1fd1088e00b930b0e124a142d586932c3a253403181012596269c111823d153a2a6c5508a9f08c22a8c4cf858b09622a6211ec9a72596018c0808017129a1a4c942961d0b564c2c38482232526247c11e85f3131e000c11f876d071a1234281844f18d108f60318101134e4b2c00b894d0d264a14b0e85ab26161c2411186cf252608f400181750b1e2ada11ed60d028a08f403c9316844748442c99293057e06440d0826907ba088c1108231819250a47ba880b0eda60ba110c3dd044232642ba890f0eda452a110c3dd015e04dc6538ca30442154a111c2bf043215e45c3421987ba09a406494291eea3c9c406880b0eda22048f08b550f6a623c5c98b9d035e1aeca1e41a1976a06845b18b6516c22d9c4cf858b09622d7a0d0c3e3044242f47a381b70192154c5e5419183222ed425c8487042a11e20c8c59304d20f740c8849b08be225c2514191832211cc22388e9090906461ee859308ae04dc2a982210a2211ac0bd8418802f) (ReplayFast.packedGroup 6 0x8b634c869683fb12c400c41d9896e0062054c2c90031029625a8018811b38ac7c880ef09e6151c3a9822d1ad20fd418b8b9703fa091c0528357011a034c9d484f6811b09c40648f67076e09ec258808c814b430c0528dac811b03247ba80ef09be25bc77f808d0b6e000a046c0c91ece35e40f789050d1e05d40cb81991c8e0764b278e9317522c44245808d0151091e11683f504a508b600a814907d907f60fe895684530ed41ac41d18dbe074210fc4f30452087c441886d1f22507c715422980ce006427985990a8e1baca2084b121d103862a3876d09e613042cc80e1043e21fc93a93251c5503862cc85470ece0514260822503e24404c3980e11ad21e5c6438b7c844b151c1de8a6506de10a2070c5470ad6073401d95651c5603847c884f32d1a4de210fcb2305d22bfa0e8c6eb164505162a3854907722d72080cc291ad21e5c21e40db845a5d6203cc2f10531013e0a2814700f20aaa00cc0db0032519c00c820303a20cf4027859907be006400a83d5157e30241348100843b166c77242158b4e29ca04dc24f01350636138818c83a716e43a3402383a6008a02dc3cd00b5082e2bd8d40840f13542224201831213a20f9c3c5065d015e325805683df0fa458241e58e4a0a141b14105820a3dda0e2cd6b081903360ac8228818316644a1409b88ba030200ccc5107be5b4c04d80190efa0554055c725108d026e04d83df01560b44b6940ab96f60f9c027877d07be02ac4b78c2717ee04dc2c583f520ad02ae5bd80ab009e2edc0438c268157309c9c183df2da630f42df891914c61bdc5bd804f0b3e1d4c26080ab0dd60b6ca258c4503ee0ef4390957d12b502ae1ef96d30efa0c8c590404f81560f7c027909a8157013c28280db019a02ac19981e50b565fb4393897b08c6309c6048dff1889036e00c8c18809f013c00c81ef01560334663801902aa0064bf38c93038a2b6a027c04f03de02ac1998e0701b60fd416940db83de0624027c04f015607bc38f80cd0032080406d81f31c0e07ba100c04f03de1c7c00c81e515b507ce64997e7038b08540e240db80320794663404f81560ccc5ad81ef0ebe033400c83df07e2055412a86f70ac23c2446380db27b6342416f83df0ea61c7409b905520a6415c6de84370a3210e43b6876511ba236c41d890310464ae4a0e931d0dfe4e9c1a1826d04de05dc517804e83df00b400c94671825033606680ab066603ba055c0ab03de006460c956f01f507be05580cd8032304c101802c815730cc05580cd172a0f7c0f78d08819b02ac5bd81ef07be314460480cd05d62394b6940cd899a1d7c1ef8bb7155a5b4c4728a0705b20bbc17680cd043a41b20f7c72b03cb16ac70095548157026c05541c58d2a3372055c01919d2331c2d593ed19262b6c66e85a3019210e44df96c72752113c7c1409b80320aec1ef404f8482089200cc3df00323144027809b097a1c540558b7b07ce403c2c497d1181102ae027801918a20f7c807801907be02ac628809b0e2a124c59083bd0742298c5db81f1157e606c14e40ab8136006419b804f0d9631441ef80ab201e1c5425e86e90b12124c1da94772736151408c960d1bde13d491b862910e60f5473940ab80320c94628404f957e006406d80ab00323144027809b07be0fa4582890123c251f4482880f120612f4134868d066e1ba406482bd043e0e441ef83f3164207145bd84db026e36f40fd41c5ad465b4a055c01918a2013c1c8809b07be0fa4582890504d21a341f98c09053a1634731895c813700646288337208a0f7a027c01918a20cdc1ef90450032013c0c48254809f006462883e9160a24043d58905101e1a343af833707be013c14e91ed0d8a1b64366809b0f660b4c1fa8a6304c23024b6980c912fe0af410f836706fe0df403a409b80320952027c3df001e0ed423f8bb680330cdc00c803b038a013c5ed8cbb123a26fc2d5802f27da113c5da8bc908724ea455382e71f05013e0e280190eba0cdc1ef804f15d624744df85ab2fda00bc01393ed089e034c5788ad30872168c8dc8f830b1a1db456391933156064c36685bb21fe02ac0db9066809f013c0ba89bf003230ca027c0191866071400a83d5066e137c1ef891d0b565fb4017802727da113c069804f048a026c3df87ef03ca07bc0f980c916665b041e6820712d21a7a0f9c3df0b1a3df47c484130b4632ba04dcc5b078e31f2027c91d004e034c2d593ed066e00bc227882723aa5fb4134801507aa1d7426f83df08ee62ac10086d90d9a19ec04d81e50cc60eec46b883d100e203c15c821f03e607d414480a72e5e082c10284af0966013c49289370156570c62682470e763f4215cc26907aa0af40648c08813711dc01780bd09665cbc1048e15013610020e2c03b003200541ea833709be0f7c6788bd3123a26fc2d5802f02ea4fb48ea8ae319fe326c344826901920b842c68bef08ee62ac10086d906be20f440782bd0572087c0e280bd1c2a5cba1afc3df11ae1f6453e86a3167d0b8619b8015003233c42d5803b17a62b8c64d80c927da33fc2e082690d12247401380d3005e113c4df817507aa0f7c37487531f023e2425082e1043e0af440594730ed60e22170c33700762f4c1ef801507aa006467889bf02ea4e7c53e85ab15c6326c06493ed123a00bc227802701a63e0467f85c12d82)) (q (ReplayFast.packedGroup 6 0x3bfc0df9010805f062428440178242379a006c00d0792019c038400d80ce005c0068813014a0902006c7b3002e07c4006802f00da204c0c297a70b621b1c36786d900e601e2036c00d005e164c3d9801700ce094c0f883c904e60bacab38117007e032c9dd83d508de05d403681ad01460ba40b485b102c61544b5c80811e6e0cc4162969b222a0e74099867b03b652b425440a385d6032c3d9824880db0bac9dd80cb0f6607c41e48273032a09241b7402f80ce09cc1e481c701a200343d9801703e21d84017833305d6559c08b803f0212032c9dd83d508de161c25f820700da049492385b101460b9a092c1ad20f2049409cc16302d104967b58ef11e7a0c1c593406d82ea045c2c9836f032a05a42d881630a2e3cbc77887df1ea6053409c87db25bd00be03382730792071c068800d0b261ecc00b81f1003f045c01f810900ba0e1c2c3881122ce38e47b090d7113206dc8208d6921de479c05682fd1fa5003613983c900ce071c3b080d1001a4eec14086c705d622142dd400d80ce09cc1e481c701a207c400b803f0f66045c2dd801f073e02a40368109036a003200fc0b50ec2007c8c084070a6214a42a882eb005e1b6c10782d6803f0f2403380170f6609cc0e380d1003e045c13d8fd1005e02a415b816902c6054c0668f30805f0f240338273038e0344017406d8abe158c1b2402f802e1ecc1e48067022e09cc0e381f108d205a40b18153009a3e242b18508803f0964ae1401780ce001415c827307925a641c3805d038e034405a8323028e0ec413983c92d3202d40338323028e001415c838700ba094c0e380d1003e1ecc13788f303e21d840c283a720123504b4d90ed005e1014b7382930db616dc46489b70b6601b40a28f55024a0d6412190790622005c06280c9156e09d4806903b207e11647074275836e04dc86b876d08c1005e7b08f5d1df63d7c3b6851f002d051613983c92d32019c129801f0f6607c40c2969b000a40246a084052dce01741c3802f0526071c06880b50646051c15c85b7136e31742d982a9089501b603381f1079209cc1cf806d04920a5416b40818e62132c0408555025a04ec28681452825092605282730ec20b9c1b2969b081d090612992ff01522492103c2eb277605d42cf8dd923f6019c10382cf296a405c248420783e2081a112c54f08ea12042c3831e840f087c175949107aa2664bfb93bb0f2e311c04982550ab604ec1ce82071a81087e2488c65046904a668284ec824317c47654003a9d6065400140b7816e211c03340b780ce1c8438f86c90ac24ecc09087c7025209d4116849480d302f433c80b723ca109c094820900d1073e22a845d22f903e6002803b0571024e052809281cb039407c8f89039e41ba07bc2c701ee413c0e78f6c83ef0cbc1b48d72838330fc0fb8a648323008c0e081d51ded01866d4806680674ea40cb81951d8200cc0c790b101ba37ec79c82bf008a06f40df960d23ce448c89585170a6614d41a7835b0bca0184892911d221e449c26f845502b209043dc40a381461cc40fe85b3201206441694217976216245d641ed8ce2250403a41d18312204a0a2c3fb18b101ce2a880730842142a070c51b025e048a004c05d011601741b68217001102365ff8c11175a11c4060400980ba1c7c1b689110efa014419282fb011a0384004875717fe30448638b1716e2305486c88ae81c302343ab805d0e3e0ae42c982fb00a207f41b6891101c20514b6790c709da433421e41458b260c0422f8b7706925dfcaae8899060a42d2070c33506760bcc9c591be811b017438f832506da24443be8c130012093202ec08d0a8e051402e8d6921de1e5c0568b7d07ce03843b682251c5661f4480927510ea05d440940e180ba35a42a3879716fa0f9c877806703a238acc3e89010f5603840fe803e81c31984579405d81c2080c02e414581c2017410181451ad243bc12d88410d1638aa02ec06700ba0c8c0f680e1215907b602e81ed00ce001419241ed843e430c2a383911b5a0ce4046405da186151c6b4879700ba092412d81ed215a03bc279405d8a8e35a4861805d0926023202ec5471ad21e5c5be80ad21860ed43b6805d08fe42b210fcb5d1b590386070821e8493430c2a38dad06722d72046c08d215900ee34c803a813f1a6404f4019849200621e3c51d003101be34c806e802f005c00c41c7838e00620d0c1a1003107fe0ff80188787148400c40938126006203dc69900f500b634c802c862b0c5400c408381060062028c0510031007e00f8018800f001c00c407180e20062010c021003101b6036801886130c2400c405f80be00621dfc6d500310e7e4cb8018873b2f3c00c43978b8e00621c9c443003100260048018871f216400c437f8d3214e20aac69902a90de6335801886e3443400c4293852600621b7d80100310a7634c829c86d7590c00c4369b0ca00621b2c92900310d7e48b801886b361e400c4357afa600621a1d71100310cf6c018018866f1a6491a432fa73a006217dc2fb00310c96c4a80188647559400c4317ada20062178d85f00310bbeb56801885db190400c42e9ad7a0062173c94b00310b86ada801885b3533c00c42d3a6620062164c94d00310aee2b6801885734a5400c42998d4e0062144c6a5003109be349801884ab1a4400c42538cda0062123c6670031) (q (ReplayFast.packedGroup 6 0x112413483dd0cae100c092816d08da2ca4434838926fe35e206ac099007d015e04c800b0cae00fe228844b053e0932005c00b007e0f9404c800706aa00ec5d480fd06b901062b0802080271c7416e941d068e20ec41f881b098607ec3f0830b061e13140eb81db143a079c0638012807f002c5fe803f175201040df8b1305ba035407c8bf1040600545f783d50b32015c1e040f9801602645fe40d59626002c5fe803f17522fb419c8bf1013316ac00240418132019c04c800100822db40058bfd135e51da020cbed0132002c5fe803f0666324406a8bf1002e010206acb6d0dd2002c5fe803f1752616c0458bee8133002c0038bfc807f002c04c8bfc801703e43be8ab1007e03ec52a829d01aa135c3be839300a22fbc0f789010f5650dc589800b28c103e63be803f01aa061406981050efa035414e811500a20e4c0c480fb078603e41e395ff2df50456028839303120ed40c9819f2bfe0f1a082c29d010503ee14e80d509ae1df41e4800d04e607440e383930032034440983c72bfe16c456440d581aa2ea426b877d07e62ac43cc80fb007e0e4c15d8bef052e1c540df88e1162503ee26b87990b2600143be803f17e20e4c07d40d5820a135c3cc839317de014406a81bb17522db45f583db29b224040df8b130dd660ea06acb6d0efa035448a803e81ab0a745d483db05be1c5c13384d70eaa2fb43748c91072601445f78a49097a29540d0943b01aa2fd446d868512021e0c2c98597000a2fc2082c77d007d03f6085837481f7165c5f740f7859616ea077c51b031203bc07c8117021205a468a80608123146c0c08185031205d41da80f701de045c01f80fb2e42363c048859300c205a4a0f886910da49d448292cf0eda087c20640fb9ae60ed4077803f0a36060407b81ad0122164c07d4091825a5eac2dd81410122261c0c3848907fd03ee1da80ef035a04b401f851b0312045c033817501ee018407d83d507ea0bb40b4835f283e08c4434886d24ea241496789990eda103207dc189022e00fc2378067030206141d5838f043616cc09c816904fe29a453282150e6a591207ccb1312c6135a07bd3a90a3603bc9fc83ae813b564ca96809d075d03be28d80998076001a030ca8b09220ef451d405996460ef411a404f84a60b9c15240278b52001200cc0830019005e2db80058ebe001433781e12d8e009c02c80f701f6013c07784d30e62006448d92c5247a005c16b863b046e08e403085e2809f03ec07c804f00b2001433780272a5a00acb6395810132091407e83f3094e04140c782d5021103f62dc800481330014337802b2b0216e404c40fb81ee07f204cc0f9009e001433780272a5a54f4b0582710326026207cc0f7009e001433796c703c21ecc948818904022cc4ac7857f0b021b14321863b048a0bb48f983f5062a08ac13b40f780b2019a027c04f00b3001402c814910621cacbf681d280b30014337802b03c60164ac0956f07260cdc51f4059800a0164041c5b900410166041847f000a03dc138800104ce078c2dc81d328ee1b341f884a727e215fc02c818f05aa055207bc08308fe001433780272a5a02661f980f6810700140c9857f0d8a1b340e94017a58a19bc269822f01dd001600280fd2d8e4b14337956f0b7603ec2ac855b05ae005c0418061840a0bb200bc061000b0264337802701a60a0400b818901f200141f940f98b7619bc01380d301320a040c4801700fa0fca076c0752e810266337802b230216ea027c067000d00ce2d183d0804705ec1c140099ad22df43cb84c6800f0c8c019823d01f202641e180090046014402785b3000d008e019823d01320f0c0048323001a0e1c02780a10046479c2a0814703fa069401289fc80470f0c11e801501f2164c1ea8323000a008c0ba83a303e21db4263843d046a0ddc1c5824c81430764068404fa1ae02847b093a9009e423c0d79040814306c40db908f0a82410204cc0330b6e03e202bc58b2d9e2ea40608b12806700cc2db81208067048401980a1034a53ac0d380150f120c8c002826f0eba07f408a80ed028a015c04c82e6822b07f41b485b303b202944fe83b7072e00a4012850d09ba27e428482b2814300cc00a81210f120c8c002826f0eba0284a75929303520da41db831d01a604bc09396e4814309bc0fe83232c1a00cc00282b301420294284812d025e0d9428d83b7044502861b481150446028428d4115876e02860978508806704840028327036a06540c8875d03fa0e341058015032e0d8405082e704de26f41bc824706de4ea419196272c1a5a7401080a503b21e241ea81150436146c01982c12df6146c0e08739231e3b542448e9c8383070459141f180120e1c46441158eba04bc0958705020e0134383831904ba1424208884519c204541a241b5824200141c68323032207f410580150f1209bc3ae81f104ce27341bc850d036907c60b181f706d20edc0d641bf877206320ddcba905ba2c020dac7050e0e0fb20c8c5b3024304840e64187ae2e3a640dd81bf1d0d008e1c3805d1d35005e0118016800b0c9400a8005054d058e0b183b71b1d058e14d828f035905361db8d52828b06942919720826701344998186824b09ac29b827882431cac15c40a38d8e0bac4424079894e0fcc1db851b02723d9a039d01b092101b67b1916f03924242011c1910046) (ReplayFast.packedGroup 6 0x54c607847113ee1d3c60f9399188500f601d856b003600bc32a8753134232840198c0f08e224645348053164e0ef44fb8c1f158a5ffc130874f0079014e00d803b0066246460784710ad632840178001183e162445c87ad00ad008e0118053005e01bc58a8339007e2ffa037c02300de014c1c8868108e201d413d83b7006e00541ea87f280eb01d4238802f0caa05fc011807b00a600bc00a820307aa030455b407b803602dc520407580de00bc32a817f141a2ad2011c06f00a600bc32a800100ea01ec0118a0d14b1008e017805300de000403a807b08e21a042ce8313004501ee52b8bff04c623ec00a407580a6018c00d406f80a60e4400d802f037e018c029802f072206fc00080670ece0eec52c808b135e296ca3b985b1495018e1c8801500ea0fb2029c02f0f3200bc1c88c0f00c6152c0008c1f00a6226cbc040538036014c1c880630a96168462185bf005e303c32a8a011589018e0178655181e28340aa801b016e014e4d0802f072219540198a69023a303c2388053141a307a029c263003600bc3a98001164e03fc01ed3831885006e01e801b007f519c033403d803600ec029807d002a0f5401f802f00de019c01e8c131822023458b9477015e2dc201ec01b005e00fc029807d00de019c38f850900161ba401e8c03052230bc209824b2a2e358201ec02f0dd2006c01f803b00a601f403780670e3e018c00a83d50a121d74005865508de05ec01e81bf04ce51dc3a598a700f6333c600407b8b265ee444f92bf0fc6226c43688630caa11bc0bd803d076a4e7c6e886811262181c9b982b101f631bc2058045018e1dfc13680a70f86041c42487a503ba0fe409a81d680df006c01d803f00162a9c5d68bb11a2a2eaa031c053007e002c0318c211802304468a8ab680c7019c33e85c10036014c03e801507aa002c01786550e3201bc0bd80630afa2ffa037c01b007e002c601846d0b4603c4034c291185d018e374846f02f65c7c01e83952e9d014e079801b805e1e64005803f1872018c60f801b005e162c5348001164e50dc47b802f0b1629a432a8ac506365ffc34182610ef5006e031803f001600bc32a801b006630e460f8bbd0b1600040df8b270dd61dbc477889523fa2ef40bd84a70735006e031802f003600043cc8c1e803700340318033183e02ac0198b81001600bc01f8c390b16006c6218b2700c6307c00687532f4e1b642b09021251e14ac0298c2d1a6a130427090a10b26332a029c56123ce1ab200dc02f0f32003437a83c900c600fc0058c39183e006c17588f1019601bc1048052803700bc59386eb08de162c3a98b8105b601a400686cf0e121c8439193bb189630b40ba85c109824f0c00d40698792072c00684250bba19cc059892530ba3f0c0d64057805e1e6402b837e80c700fc016802f00160dfc3cc8cb480af1a0c01786550ea60c6c53497ff04c2389c3de403f805e002c02b8799000a164c04c8027005e30b460f858d007e0ed4114847f00ce0a0c5c084a707e217cc953403f805e303c00788f710da00fa02bc0670ac21bdc872812d0002019c423938f0e4a01ec1c2403f9652032456240338f3200be01f806700d200bc2df85c109da119c7ee86f50ce2177c390841f27b6015c93f80db0ace03b2017c069005e0934031822906ee112c019840d007e10f433f80870f66035426c408788a214bc16e813f20da4a8c17f4069889600cc206803f087a1c540344063805e09342258033081a00fc21e871500ce0bd408284d90682018c034c00b08da03e2031c40d0ea214bc13380052d8a02f48b981a300ea12cc9bf84650b6e018c211813300fd00be019840d007e10f407e87150cfe019c05f800105fe00bc034876103e6021c00593a307aa105429d4087878a0b9421e84c1081a1c54085853b075a05d4043410b83e60f143b082f903da0dea043c21d089500be05f800105fe00fc21e8033081a19fc01784510a5e021c69b800b098e01d61e6899b129201d2017d6bf27ee24640ba802f07aa237a05fc03f087a1304019840d01fa1c5433f875500ce0ddc1d0845102162464005846f017e1b6417584c70a7637ac9028d370a8a240c17f81290dea177428793cd0e9902fe9dd949102ea0f5405f958c82171364082c033081a00fc21e844b01ab0f5c248403f8066103401f8027010b167c126403f804e0934042803f09b21964019840d0cfe112c23880d5101e1ebc48284910f06098435740d5a9261242042c0330296103201fc03f004e093201fc03f123201a622584510216124201fc03f0016112c68a8490807f019c16882fe806700ec01984d90cb20352019c06906ee02643be803b00661684283803e80d300ec22882dd00d20bfc04c824d002a035422583d50c4651d4bb540698efa00ec019808500d2141c06a408580761144000837705ba026412684d9076e146c32c8263006e112c3408471010903f62c98597000a093207cc2150921015e37a96288067015c0198683089100ce02b8033004e0f3c21a800b0892195c0bf84028067015c0058033086a0fdc07c403380ae049422084350eb2138c273800b0cae0ccc07e83d5089209a4019840302da11b4594886910e247841c487af0b86171435c9429057a4a5ca6d817902ee1ea2019c2690eb200cc20140fd80ae10d407c800a81f74f5c1d240f98eb2)))) (q (q (ReplayFast.packedGroup 6 0x6c17a8165005604f42a88131005e039ca75892a805f004c016802b0a5a05942ab836505ea006c09e85510262009c0088007064203b407c811e805700b48c08111004a00ac0b294972c1a001c17a85230656051442680bb23da3b34155807302ad0046009839303fa00842b3960d292e00448c0400780260bd4bd2839300420104003402d802600b400d82f526fe07f40ec80a5050a00bc2db823f056601ec006819f012203ba017c013005a029400d81d9050a4dfc002898701ca16e41a6835105b20dc404c81ff238230a2016c013014200e417a823f00ba00fc01683b70a365bea016c013056605d411f83d5130e164c17a819f031200b402c8393005d016617a806105ee0164034821f046a1c2c6a28c61028610f42a880d280b30ef48598062807f006403d40398026078402c85b705da00fc07582570071016602c85b700b25a9c002803f01d6063c032c0ed011101664c3972711b216cc02e8f55002600846308013047e006c19982f5102a0164093405d8906435a01dcc6106e5007e0e7917e8037004c00f8393004200ec019801a8077004c00f803b00aa0e4c0108561000e159c00a805105ea0edc13d836500fa02ac8ac90eb019a45b202ac013010500ee009801f072600842b080072d4e004c00f8021072600ec2b0805105ea2cac03e941b29d608fa01ecf61039206f4847819321ad00e60c780e2803f004c0fe800b05ea01741c3806d0072007c6b98199003201f4055916d22c608a407d4039802607f400585b70b72564c3288005067e00240768103230e410c02a803c803f004c0ec806d010e4e5c2d981fd019600242c9817500160bd402e8387003e479c2a080650a2e009c1da80e901aa3fec034853b0d161c5c9d1821d22e245ac7e684c908ba497200fc05d070e00e4074807d08fe23240068091003d021e009806d03b20bd402e8387272e101c7e8406d810e0bd402e8387025216dca5b800501da01b2094c2f500ba0e1c09491e7034a53ac132412985ea01741c381b8824f067c03d4125898215ba090c8e10921047604c9440822f162c06e411586063f7a085c2710499042600983c280331ecc00c410785ca5fdc00c410580360082080c01306be55a41784001802600040fe800a8003040400081038026014406a858700390406080801300a1040602d80ff0016009c00e80cb0b1a11b421e8069046a1244387821481ff004c0fe405b806654f2000c05b079a000405282ed06ca0834b3a82e081f702cc2c580b6806716cc00240238066008a04ec033013900260198008803f00cc00f40f9806604e203cc03300f103de019810081e700cc10c40f18066096a076c03303d503760198c3881b700cc08e401d8066007206ac033022d034e0198108819700cc0b440c98066060a063c03302a103060198944817f00cc0e240bd8066289205bc0330a4d02d601990ee816700cc08140ab806621ea053c033094d028e0198d68813f00cc412409980663282046c03309dd022e0198b80810f00cc1fa407d80660fc203dc03307e501d60198c5480e700cc2d8406f80662ef2035c033185901a6019840c80cf00cc5934063806629a202bc0331885014e0198c1e809f00cc039403f930e064c075403d826e30a2003c01302e216e4455846906860d642b487430e8a0aec17681d90b6607f4003837d070209640028a1f13d6006c0a68317009e0fbc0cc8166807711fc00d40338026001a017c01b0026001c1e3402d9db6093200dc5610026006c1648ca10b621d8402891ab0046028caff83b321524fe40e48f88804732842d880e52752264a00dc019002607f400385b10036008c1d185b9078603da011c01300a216e4119401b802601448c095ff004a034c2dc81608033004c006801b000e0e4c028801904e6004c1e481c7016a051c06883f5047d006e009800d044200641e3800d04e60f240e38015050a0e4c1758725016a070c8c082ef06cd00562b280208027008c009803b003600b4017953908fe0ed423b827d07aa1e64593801514d206240358761158a019c60794931016200c143828d03ea310c1968671045a193a016c013007600f2011c0130076008c3a8802c802b004c48c801a802700bc3cc80670026006c01f80050b6612bc259828a802700fc0028593002a303c0138c2d138e270c00d8033005e1d4c2538b810316136c1f8813720ae36f43b68765208e014c53496c5017a0f342d985b727b63a9c59390552022414c0ad80dd0f2a115415a801280a700fc00a84a707e2006c01384db185a2e0409b802f20ae1db482387651b7a1c7401982df0ea609eca1583b71076000446e84bd183d00fe00a803d804600b200ac0330046006c017809900ce00541ea89af0116308401e8a5d00c606fc58d803f30522ae201fc0230036019c017801507aa26bc0458c2128ce304c01e8a5d00c62c6c16e8c030b461c7c41e883b2f4230c434a84ab157100f601e8b1b04ce51dc4868b7506da0b7c466942a807b22c4034403380462ec404c81f88047008c01e8033177a00fc011803d003600cc5de8bab08e21a042b5802f0caa1d4c5d6821700ce26bc0458baf115e283444d83b505222ecc81b825f039a51dc04f928b0a3500f6017879900ce014c01e82672609014e01d8b270076006c48c8a69158a098434197ff005e0ef401e86550ea6) (q (ReplayFast.packedGroup 6 0x5ee4029401f8f2e003a00ec2630085006e007879700d5006600680110212006400d8b73175e027c614401b8022003400381090166028c007879716fa02bc5dc40198022001c00681090166028c007981d09260302007c00d001e607417f800700d2004411a870b049a002cc0d8490801f10f403480fd0016001c126846f002208d4385800d011a044c0788107078a136401b866518fe1242003c0070022002c0068751004e03c4065800f00d210f4297868b29b2241448091e12f3e60dc26c8341000200c2007c00b0022032c006875101e2009c00c82cf0dfe24043d5800f003500660058011001a009c03a80190037016c0694019802601ac00682670b1a003c25e88f711ea4c0443b956313de015c204833c8023002c0068915003201a4029800f11de47f400d875100de0044031942b1166022a00dc013001a245400c80530726026405f40198036004c006800b0032042448a805108a2011c126401b801600640068915003644845ff401b8026006400d800d122a01441c9801d1826376c608401d8926003c8178c208037004c15d800d122a0f5463383e7052e124c5ba40198026003448a83930ea200645d78bad08a22eac00788ef23a2029ca6c4019802600340088393017a0f84009800d0ea201441c9807b011e398c00c84c7087a112c08d84d88033004c006891500a20e4c330801916de2ffc9ef8c008033043c9f483988023004c3a88051079a00c2006c01303fa004c003800d00ce0ddc00580110726010458c8b17001e1eac48081ef1515004600380ad00cd0036003801300ce08a40c680ad07260412003c011000e1db4009801105ea08a4003805100d2003411a824d00c21c2c2cf94b5120a21b4a0f844a801b004c00c800700a2003200cc01300220ee403482dd0722001c02882f5021608d4385804f0896166c216401181fe007400280070016004408b80688023004c005801d000a001c02880110b160352008c01d000a02140098011003a001400380510036006400f822504aa024c05c814f0059003600680f0803b004c00880ff000e014400e8075002601a40ec800700a20034005858b01ba029c03d80d101f200cc7b987391ef100762c980ff003a004c0088593000e014400d801f04aa024c05c8029044a0204016d3db081d00a6009801b0b2600440038051003e095405c80a5001a009c07880a718524b5c06582dd02ea41b200fc013000e0144008800d01e22b04009800700a223843898c46803b1e5c00cc0130022001c028800d01e21c2c09040118026001c02882f500224dfc03c40118ec20064008822703120074009800700a207f407c800b25260014013972506420b9c2db847b0656017c16184890c490076009805c8033004c003835903fa029400580190206004c005801b05d6001c0288027000a248c0c48593019603e400e83d50b064b5c236858d0d9a01a41b584f910dd006600983591ba6004600981fd0016001c0098051019603e406a80ed08da162c03484ff095221b4482821e800f004c00d802d00220d3c003835326fe0abc1a580a503b207940274011802200642db818f0079006601680112c1a0bd492385510b76004c01680112c1a14d40af82ed04760bd4923855109be145c00380290032037ca7588b4803300648c2917f003e1ce40ad89e6803305640ef87e7105e0062014c01b0666435c884809b2205006600d8333007500460148019014e01ec00880308033004c0ec81fd003211fc6a996a70b6e0192014c01326fe07f4003802d05ea00bc1e48039074600f42db85b3034a00844fe80f900523bc47a98f611e5e3e14a7b803500963e0201ed37f007a01140b0403d8b2600140b096a701d900e600d82f5000e00bc17583c926fe248c01c803d00aa01244c5817d03aa064c797405580264dfc2db85b31a16008439e80c680934dfc4c280459f125a9c07c403980360bd476e959906c61cc40398099235500be009937f076e029c03d827b22b245b406692d321d605f42db91aa802304548b64007802600b40088007005e078c01c82cd04ae011423f809d01c658341c980f901da16dc7c440458022067402a802d000e00bc0f182cd04ae034407c88d51de100e6008802f05ea0edc28d8031814e01ec8c4402f8026078c0f08019007e0d94053801501a200ae07c8f748023004c015802d0022001c00d82f5252616ec01780310ec20034b9295f10092435c884910321063cbc127815d0e7e072402290eb06b6285c1ab830d007203140618ad48093004c01585bb005a004417a9293005e00c4006801b2e4a57c43b0800700b23d847c58f1d1f0a48cc127873f03663dd41ad8a1706ae3d24186804900723da402ec1fd05320a244f940398026117401c4059802600b400d8045037a06c406c908f21564274852824f02ba1cfc22e835b142e0d5c18680398c324b8c2e784df05ad00c6018803f014e427487581b11ee900c61db851b1ed6425c0d890e0805f00ac2dd9293005a00bc009801105ea02941448031061201e2018c013051207f4003801b05ea057c0b980730ebe15ec0b1402f802606140c4801b05d600b4008800d0ec20434015800706660bd403985170e6204ec0fe81d9014a0a6414482ed1ae605bc12b836304ee0e8c1d480311b1e193c1fe97450bc6137c04880d722ce026c8ce402b805a) (ReplayFast.packedGroup 4 0x2940ec8003001e005c0d68d7b025602dc0b5804c801f004c00383b5001a01c415180db001e1e5c05b400f802603fc0058007076a0034038800908de036c05281d905c6266c00782ad009a046409780e10652084428486e303ea00442a28def00ee166c21f401181fe002c00383b5055203240f484ec8013001c6c5824c8007004c00383b5001a00244cd800312920bb2001c013001a004404b8095277202c40128007076a00244cd82e300f60294176800f055a09440cd800324720d8a008c0ff13f90026009800d00120e4c00880f30209004600980090726001c1da800d00fa17cc0098051072653ac11f80170045002600680a3021202dc815800d0212004405980a3016a02dc07f800b01f6006407b981d018212fc44e8008803303fc005846f0f2e165c0928bb90f5a241c4d98ac08023003408480b7000e0ed4013801729d601f42f980f4800f004c0fe8006801f0ab47824007802600341e180070022035400780190dbe006c28b800b000e047200cc01b0032002c0078661001a001c0088075186a2ee42cb8bc719f24de43738c3f01a6226c109810114ca0074623401b8016003c33080070022003400d8075185230d4c0e8c1b1a52302a00dc01101e2001c008801b01aa003c36f800b0cc2001c006981d019e1dbc4778895003e))) (q (ReplayFast.packedGroup 2 0x24150820d05da249495840098026001600383b5001a01c400180ff0016036c0078393122a048c00280092172204444c88770022020c0d640118026029400681d912660e4c07f800b04ce046409586b3009a01fc1df80210a8a1b4a002c013014a076449980050b661d32007c013000e0ed4006807101b6) (q (ReplayFast.packedGroup 1 0x4c004800d0152000409582ec8003004c00480a9000e0ed4001800d0002041c0d581ad2b26249401f80a7002a00aa004c0130006001c1da800d014a) (ReplayFast.packedGroup 0 0x13000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36645 : (runProg 6 (evenMask 217) (s36645,get4 s36645 0) p36645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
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
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h87 h96 h103 h104 h110 h112 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36645 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,Z7179,(R u1 Z5 1)⟩,⟨Z891,Z4598,Z891,Z891⟩,⟨(R u65 Z1698 65),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6382,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z172 68),Z3719,Z7302,(R u68 Z172 68)⟩,⟨Z1088,Z5169,Z1088,Z1088⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R Z6690 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R Z7472 u116 116),(R u1 Z398 1)⟩,⟨Z1299,Z5315,Z1299,Z1299⟩,⟨Z2171,Z5808,Z2171,Z2171⟩,⟨(R u121 Z2980 121),Z6909,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4422 u32 32) u96 96),Z7724,(R u78 Z631 78)⟩,⟨Z1435,(R (R Z5442 u32 32) u96 96),Z1435,Z1435⟩,⟨(R Z2345 u110 110),(R Z6085 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3228,(R Z7018 u110 110),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3570,Z7208,(R u65 Z26 65)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨Z1746,(R (R Z5617 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u53 Z2724 53),Z6462,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3743,(R Z7368 u116 116),(R u65 Z218 65)⟩,⟨Z1123,(R Z5217 u87 87),Z1123,Z1123⟩,⟨Z1988,(R Z5724 u103 103),Z1988,Z1988⟩,⟨(R u64 Z2877 64),(R Z6746 u116 116),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4156,(R Z7520 u116 116),(R Z462 u14 14)⟩,⟨Z1328,(R (R Z5348 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨(R u121 Z3027 121),Z6934,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4446 u32 32) u96 96),(R Z7772 u110 110),(R u78 Z695 78)⟩,⟨Z1473,Z5494,Z1473,Z1473⟩,⟨Z2418,Z6138,Z2418,Z2418⟩,⟨Z3317,(R Z7064 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R Z7244 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5075 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1791,(R (R Z5641 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u117 Z2743 117),(R Z6528 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3797,(R Z7421 u116 116),Z281⟩,⟨Z1186,(R (R (R Z5244 u32 32) u87 87) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2095 57),(R Z5752 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z6796,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4224 u87 87),Z7580,(R Z541 u79 79)⟩,⟨Z1363,Z5389,Z1363,Z1363⟩,⟨Z2240,(R Z5947 u116 116),Z2240,Z2240⟩,⟨Z3076,(R Z6957 u116 116),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4464 u32 32) u96 96),(R (R Z7849 u110 110) u116 116),(R u15 Z715 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5529,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3373,Z7107,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3674,Z7269,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R (R Z5122 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5663,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2761 53),Z6582,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3840,(R Z7449 u110 110),(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),(R Z5280 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2137,Z5781,Z2137,Z2137⟩,⟨(R u57 Z2948 57),(R Z6867 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4302,(R (R Z7683 u110 110) u116 116),(R u68 Z577 68)⟩,⟨Z1388,(R Z5420 u103 103),Z1388,Z1388⟩,⟨(R u112 Z2280 112),(R Z6022 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6988 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4520 u103 103),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u15 Z1569 15),Z5582,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2608 u116 116),Z6309,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3465,Z7142,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7185,(R u1 Z12 1)⟩,⟨Z897,Z4616,Z897,Z897⟩,⟨Z1712,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1712,Z1712⟩,⟨Z2677,Z6402,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z176 1),Z3725,Z7334,(R u1 Z176 1)⟩,⟨Z1101,(R Z5193 u87 87),Z1101,Z1101⟩,⟨Z1942,Z5704,Z1942,Z1942⟩,⟨(R u53 Z2819 53),Z6715,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R (R Z7484 u110 110) u116 116),(R u65 Z421 65)⟩,⟨Z1310,Z5326,Z1310,Z1310⟩,⟨Z2182,Z5813,Z2182,Z2182⟩,⟨Z2999,Z6914,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z7737 u110 110),(R u78 Z635 78)⟩,⟨(R Z1443 u96 96),(R Z5456 u103 103),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2354,(R Z6094 u116 116),Z2354,Z2354⟩,⟨Z3256,(R Z7031 u110 110),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7218,(R u65 Z30 65)⟩,⟨Z942,Z4700,Z942,Z942⟩,⟨Z1760,(R (R Z5622 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u53 Z2728 53),(R Z6478 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3775,(R Z7392 u110 110),(R Z249 u14 14)⟩,⟨Z1127,(R (R Z5224 u87 87) u103 103),Z1127,Z1127⟩,⟨(R Z2001 u40 40),(R Z5730 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2907 u116 116) u128 128),Z6759,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),Z4180,(R Z7527 u110 110),(R u78 Z473 78)⟩,⟨Z1336,(R Z5352 u103 103),Z1336,Z1336⟩,⟨Z2219,Z5860,Z2219,Z2219⟩,⟨(R u121 Z3037 121),Z6938,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4452 u32 32) u96 96),(R Z7789 u116 116),(R (R u78 Z702 78) u110 110)⟩,⟨Z1487,(R (R Z5509 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u112 Z2428 112),Z6158,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,Z7250,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z5087,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u103 103),(R (R Z5645 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2748 117),Z6541,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3803,Z7429,(R u15 Z301 15)⟩,⟨Z1221,(R Z5255 u87 87),Z1221,Z1221⟩,⟨(R u57 Z2102 57),Z5759,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),Z6824,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z546,(R Z4248 u87 87),Z7600,Z546⟩,⟨Z1368,Z5404,Z1368,Z1368⟩,⟨(R Z2264 u48 48),Z5966,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6967 u110 110),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4468 u32 32) u96 96),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u78 Z1534 78),(R Z5538 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6226 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3380,Z7115,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R Z7283 u110 110),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5670,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2781 117),Z6602,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3861,Z7456,(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1271 121),(R Z5287 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2148,Z5785,Z2148,Z2148⟩,⟨(R u57 Z2952 57),Z6885,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4320 u32 32) u96 96),(R Z7695 u116 116),(R u68 Z586 68)⟩,⟨Z1392,Z5429,Z1392,Z1392⟩,⟨Z2292,Z6038,Z2292,Z2292⟩,⟨(R u64 Z3172 64),Z6996,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z833,(R Z4548 u103 103),Z833,Z833⟩,⟨(R u15 Z1573 15),Z5586,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2613,Z6322,Z2613,Z2613⟩,⟨Z3472,Z7153,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3543,Z7193,(R u1 Z17 1)⟩,⟨Z905,Z4632,Z905,Z905⟩,⟨Z1726,(R (R Z5608 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2681,Z6416,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z186 1),Z3730,Z7350,(R u1 Z186 1)⟩,⟨Z1110,(R Z5204 u87 87),Z1110,Z1110⟩,⟨(R Z1948 u40 40),(R Z5709 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2833 117),Z6721,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4126,Z7492,(R u65 Z428 65)⟩,⟨Z1314,Z5339,Z1314,Z1314⟩,⟨Z2186,Z5829,Z2186,Z2186⟩,⟨(R u57 Z3003 57),Z6921,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4432 u32 32) u96 96),Z7749,(R u78 Z680 78)⟩,⟨Z1447,Z5472,Z1447,Z1447⟩,⟨(R (R Z2374 u14 14) u48 48),Z6114,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R Z3260 u128 128),Z7038,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7233,(R u65 Z34 65)⟩,⟨(R Z964 u87 87),Z4729,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1764,(R (R Z5627 u32 32) u96 96),Z1764,Z1764⟩,⟨(R u53 Z2735 53),Z6497,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3782,Z7401,(R u78 Z256 78)⟩,⟨Z1137,(R (R (R Z5235 u32 32) u87 87) u96 96),Z1137,Z1137⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z5741 u103 103),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2920 57),(R Z6775 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z490,(R (R (R Z4202 u32 32) u87 87) u96 96),(R Z7557 u110 110),Z490⟩,⟨Z1340,(R Z5365 u103 103),Z1340,Z1340⟩,⟨Z2225,Z5866,Z2225,Z2225⟩,⟨(R u121 Z3041 121),Z6943,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4456 u32 32) u96 96),(R Z7810 u116 116),(R u15 Z707 15)⟩,⟨Z1498,(R (R Z5513 u32 32) u96 96),Z1498,Z1498⟩,⟨(R (R Z2453 u79 79) u103 103),Z6174,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3341,(R Z7080 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,Z7257,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z5105,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R (R Z5649 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2753,Z6550,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3809,Z7434,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1231 u87 87),(R (R Z5263 u87 87) u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2939 121),(R Z6837 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4262 u32 32) u96 96),Z7640,(R u4 Z555 4)⟩,⟨Z1374,Z5408,Z1374,Z1374⟩,⟨(R u112 Z2269 112),Z5982,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3105,Z6977,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z723 15),Z4496,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u78 Z1546 78),Z5548,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2573,Z6262,Z2573,Z2573⟩,⟨Z3415,Z7123,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3688,(R (R Z7288 u110 110) u116 116),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z5139 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5682,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),(R Z6622 u116 116),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,Z7461,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5303 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5792,Z2157,Z2157⟩,⟨(R u57 Z2956 57),(R Z6897 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4352,(R Z7703 u116 116),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),(R (R Z5433 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,Z6053,Z2318,Z2318⟩,⟨Z3202,Z7002,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z849 65),Z4568,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5590 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2634,(R Z6342 u116 116),Z2634,Z2634⟩,⟨Z3491,(R Z7165 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7198 u110 110),(R u65 Z22 65)⟩,⟨Z914,Z4676,Z914,Z914⟩,⟨Z1736,(R (R Z5613 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2692,(R Z6434 u110 110),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z208 65),Z3737,Z7363,(R u65 Z208 65)⟩,⟨Z1116,(R Z5210 u87 87),Z1116,Z1116⟩,⟨(R u104 Z1962 104),(R Z5720 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2859,Z6728,Z2859,Z2859⟩⟩,⟨⟨Z440,(R (R Z4140 u32 32) u96 96),(R Z7508 u110 110),Z440⟩,⟨Z1322,(R (R Z5343 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2191,Z5834,Z2191,Z2191⟩,⟨(R u57 Z3013 57),Z6925,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4437 u32 32) u96 96),(R Z7761 u116 116),(R u78 Z686 78)⟩,⟨Z1469,Z5479,Z1469,Z1469⟩,⟨(R u15 Z2414 15),Z6129,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3266 64),(R Z7049 u110 110),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,Z7239,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u87 87),(R Z5057 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1782,(R (R Z5631 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u117 Z2739 117),(R Z6517 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3789,Z7411,(R u78 Z268 78)⟩,⟨Z1153,(R (R (R Z5239 u32 32) u87 87) u96 96),Z1153,Z1153⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z5748 u103 103),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u57 Z2927 57),Z6788,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,(R Z4214 u87 87),Z7570,Z517⟩,⟨Z1348,Z5376,Z1348,Z1348⟩,⟨Z2236,Z5871,Z2236,Z2236⟩,⟨(R u64 Z3069 64),Z6949,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4460 u32 32) u96 96),(R Z7827 u110 110),(R u15 Z711 15)⟩,⟨Z1507,(R (R Z5518 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6193,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3355,(R Z7093 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,Z7262,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z5117 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5658 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),(R Z6562 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3833,Z7441,(R u4 Z339 4)⟩,⟨Z1235,(R (R Z5267 u87 87) u103 103),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z6853,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4278,(R Z7656 u110 110),(R u4 Z563 4)⟩,⟨Z1381,Z5414,Z1381,Z1381⟩,⟨(R u112 Z2274 112),Z6002,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6982,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4508,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1565 15),Z5558,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2583,Z6294,Z2583,Z2583⟩,⟨Z3424,(R Z7135 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3712,Z7297,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z5154,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z6646 u116 116),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R Z7466 u116 116),(R u1 Z389 1)⟩,⟨Z1291,(R Z5310 u87 87),Z1291,Z1291⟩,⟨Z2161,Z5802,Z2161,Z2161⟩,⟨(R u121 Z2976 121),Z6905,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4370 u32 32) u96 96),Z7713,(R u15 Z613 15)⟩,⟨Z1423,(R (R Z5438 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2334,Z6065,Z2334,Z2334⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7007 u116 116),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z885,Z4580,Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z5595 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6362,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3500,Z7173,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7180,(R u1 Z7 1)⟩,⟨Z892,Z4600,Z892,Z892⟩,⟨(R u65 Z1700 65),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z6386 u110 110),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z173 68),Z3721,(R Z7303 u110 110),(R u68 Z173 68)⟩,⟨Z1090,Z5183,Z1090,Z1090⟩,⟨Z1929,Z5701,Z1929,Z1929⟩,⟨(R u53 Z2810 53),(R (R Z6694 u110 110) u116 116),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3883,(R Z7479 u110 110),(R u1 Z402 1)⟩,⟨Z1300,(R Z5316 u103 103),Z1300,Z1300⟩,⟨Z2176,Z5809,Z2176,Z2176⟩,⟨(R u121 Z2981 121),Z6910,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4424 u32 32) u96 96),(R Z7727 u110 110),(R u78 Z632 78)⟩,⟨Z1436,Z5449,Z1436,Z1436⟩,⟨(R Z2346 u110 110),(R Z6086 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3237,Z7019,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,Z7212,(R u65 Z27 65)⟩,⟨Z938,Z4690,Z938,Z938⟩,⟨Z1749,(R (R Z5619 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u53 Z2725 53),Z6466,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3749,Z7374,(R u65 Z219 65)⟩,⟨Z1124,(R Z5219 u87 87),Z1124,Z1124⟩,⟨Z1995,(R Z5727 u103 103),Z1995,Z1995⟩,⟨(R Z2882 u40 40),Z6749,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z465 u14 14),Z4160,Z7522,(R Z465 u14 14)⟩,⟨Z1329,(R (R Z5349 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u121 Z3028 121),Z6935,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4448 u32 32) u96 96),Z7773,(R u78 Z699 78)⟩,⟨Z1476,Z5497,Z1476,Z1476⟩,⟨(R u15 Z2419 15),Z6142,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3319,(R Z7066 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3601,Z7245,Z88⟩,⟨(R u4 Z980 4),Z5076,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R (R Z5642 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u117 Z2744 117),Z6533,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3799,Z7423,(R u15 Z289 15)⟩,⟨Z1198,(R (R (R Z5245 u32 32) u87 87) u96 96),Z1198,Z1198⟩,⟨(R u57 Z2097 57),Z5753,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2932 121),(R Z6804 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z543,(R Z4236 u87 87),(R Z7584 u110 110),Z543⟩,⟨Z1364,Z5392,Z1364,Z1364⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨Z3088,Z6959,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4465 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1531,Z5530,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6214,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3375,Z7111,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,Z7273,(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R Z5123 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5666,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2762 53),(R Z6585 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3841,Z7450,(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),(R Z5281 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2141,Z5782,Z2141,Z2141⟩,⟨(R u57 Z2949 57),(R Z6874 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4310,Z7688,(R u68 Z580 68)⟩,⟨Z1389,Z5422,Z1389,Z1389⟩,⟨(R u112 Z2281 112),Z6030,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4524 u103 103),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u15 Z1570 15),Z5583,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2609 u116 116),Z6310,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3467,(R Z7143 u116 116),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3538,Z7190,(R u1 Z13 1)⟩,⟨Z899,Z4620,Z899,Z899⟩,⟨Z1717,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1717,Z1717⟩,⟨Z2678,Z6406,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R Z7339 u110 110),(R u1 Z180 1)⟩,⟨Z1103,(R (R (R Z5195 u32 32) u87 87) u96 96),Z1103,Z1103⟩,⟨Z1944,Z5705,Z1944,Z1944⟩,⟨(R u53 Z2820 53),Z6716,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3888,(R Z7486 u116 116),(R u65 Z422 65)⟩,⟨Z1311,(R (R Z5327 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2183 u110 110),Z5815,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3000 57),(R Z6915 u116 116),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z645,(R (R Z4429 u32 32) u96 96),Z7738,Z645⟩,⟨Z1444,(R Z5461 u103 103),Z1444,Z1444⟩,⟨Z2356,Z6102,Z2356,Z2356⟩,⟨Z3257,(R (R Z7032 u110 110) u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7223 u110 110),(R u65 Z31 65)⟩,⟨Z945,Z4704,Z945,Z945⟩,⟨Z1761,(R (R Z5623 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R Z6486 u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3776,(R (R Z7393 u110 110) u116 116),(R Z250 u14 14)⟩,⟨Z1128,(R Z5227 u87 87),Z1128,Z1128⟩,⟨(R Z2002 u40 40),(R Z5731 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u57 Z2916 57),(R Z6760 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4186,Z7528,(R u78 Z478 78)⟩,⟨Z1337,Z5357,Z1337,Z1337⟩,⟨Z2220,Z5861,Z2220,Z2220⟩,⟨(R u121 Z3038 121),Z6939,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4453 u32 32) u96 96),(R Z7791 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1495,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1495,Z1495⟩,⟨(R u112 Z2430 112),(R Z6162 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,Z7077,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,Z7252,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5089 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R (R Z5646 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u117 Z2750 117),Z6542,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z304,Z3805,(R Z7430 u110 110),Z304⟩,⟨Z1224,(R Z5256 u87 87),Z1224,Z1224⟩,⟨(R u121 Z2112 121),Z5763,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2936 121),(R Z6825 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4252 u87 87),(R Z7601 u110 110),(R u4 Z548 4)⟩,⟨Z1370,Z5405,Z1370,Z1370⟩,⟨Z2266,Z5970,Z2266,Z2266⟩,⟨(R Z3101 u128 128),Z6968,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4472 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u78 Z1536 78),(R Z5539 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6234,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,(R Z7116 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,Z7284,(R u68 Z161 68)⟩,⟨(R u53 Z1039 53),Z5130,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨(R u117 Z2782 117),Z6610,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R Z7457 u110 110),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z5288 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2149,Z5786,Z2149,Z2149⟩,⟨(R u57 Z2953 57),Z6886,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4324,Z7700,(R u68 Z587 68)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨(R u64 Z3173 64),(R Z6997 u110 110),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4552 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1592,Z1592⟩,⟨Z2622,Z6330,Z2622,Z2622⟩,⟨Z3477,(R Z7154 u110 110),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7194,(R u1 Z18 1)⟩,⟨Z908,Z4642,Z908,Z908⟩,⟨Z1729,(R (R Z5609 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2689,Z6418,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R Z7351 u116 116),(R u65 Z202 65)⟩,⟨Z1113,(R Z5206 u87 87),Z1113,Z1113⟩,⟨Z1949,(R Z5713 u103 103),Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z6722,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4128,Z7493,(R u65 Z430 65)⟩,⟨Z1316,(R (R Z5340 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2187 u110 110),Z5830,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3010 57),Z6922,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4433 u32 32) u96 96),Z7751,(R u78 Z681 78)⟩,⟨Z1450,Z5473,Z1450,Z1450⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨(R Z3261 u128 128),Z7041,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3586,(R Z7234 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z966 u87 87),Z4730,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1765,(R (R Z5628 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z6502,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3783,(R Z7407 u110 110),(R u78 Z262 78)⟩,⟨Z1146,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103),Z1146,Z1146⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z5743 u103 103),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2922 57),Z6779,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,(R (R (R Z4204 u32 32) u87 87) u96 96),(R Z7561 u110 110),Z493⟩,⟨Z1341,(R Z5369 u103 103),Z1341,Z1341⟩,⟨Z2228,Z5867,Z2228,Z2228⟩,⟨Z3052,(R Z6944 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4457 u32 32) u96 96),(R Z7812 u110 110),(R u15 Z708 15)⟩,⟨Z1499,(R (R Z5515 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6178,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,Z7258,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z5106,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R Z5650 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),(R Z6553 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3823,Z7435,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5264 u87 87) u103 103),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),Z5774,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),(R Z6844 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4264 u32 32) u96 96),(R Z7641 u116 116),(R u4 Z557 4)⟩,⟨Z1375,Z5409,Z1375,Z1375⟩,⟨Z2271,Z5986,Z2271,Z2271⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6978 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4502,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1548 u96 96),Z5555,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2576,Z6266,Z2576,Z2576⟩,⟨Z3417,(R Z7124 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3707,(R Z7290 u116 116),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R Z5142 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z5684,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2786 117),Z6634,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3875,Z7463,(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1280 121),(R Z5305 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2158,Z5793,Z2158,Z2158⟩,⟨(R u121 Z2973 121),Z6898,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z595,Z4364,Z7707,Z595⟩,⟨(R Z1419 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2319,Z6054,Z2319,Z2319⟩,⟨(R (R Z3205 u110 110) u128 128),Z7004,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z859,Z4572,Z859,Z859⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5592 u32 32) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3493,(R Z7167 u110 110),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7199,(R u65 Z23 65)⟩,⟨Z915,Z4680,Z915,Z915⟩,⟨Z1741,(R (R Z5614 u32 32) u96 96),Z1741,Z1741⟩,⟨(R u53 Z2721 53),(R Z6442 u116 116),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3738,Z7365,(R u65 Z212 65)⟩,⟨Z1117,(R (R Z5211 u87 87) u103 103),Z1117,Z1117⟩,⟨(R u104 Z1963 104),(R Z5721 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2866,(R Z6729 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z450,Z4144,(R Z7510 u116 116),Z450⟩,⟨Z1325,(R (R Z5344 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2194,Z5835,Z2194,Z2194⟩,⟨(R u57 Z3014 57),Z6927,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4438 u32 32) u96 96),(R Z7763 u110 110),(R u78 Z689 78)⟩,⟨Z1470,Z5480,Z1470,Z1470⟩,⟨Z2415,Z6130,Z2415,Z2415⟩,⟨(R u64 Z3269 64),Z7050,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,Z7240,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R (R (R Z5060 u32 32) u87 87) u96 96),Z970,Z970⟩,⟨Z1787,(R (R Z5638 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u117 Z2740 117),(R Z6518 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3791,Z7412,(R u78 Z269 78)⟩,⟨Z1154,(R (R (R Z5241 u32 32) u87 87) u96 96),Z1154,Z1154⟩,⟨Z2083,(R Z5749 u103 103),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z6789 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z529,(R Z4218 u87 87),(R Z7574 u110 110),Z529⟩,⟨Z1349,Z5380,Z1349,Z1349⟩,⟨Z2237,Z5872,Z2237,Z2237⟩,⟨(R u64 Z3070 64),Z6952,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4461 u32 32) u96 96),(R Z7843 u110 110),(R u15 Z712 15)⟩,⟨Z1509,(R (R Z5519 u32 32) u96 96),Z1509,Z1509⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),Z6194,(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3357,Z7095,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3649,(R Z7263 u116 116),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5659 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z6564 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3835,(R Z7442 u116 116),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z5273 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),(R Z6854 u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4282,(R Z7663 u110 110),(R u4 Z564 4)⟩,⟨Z1384,Z5417,Z1384,Z1384⟩,⟨(R u112 Z2275 112),Z6010,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6983,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4509,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1566,Z5562,Z1566,Z1566⟩,⟨Z2585,Z6298,Z2585,Z2585⟩,⟨Z3425,Z7137,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,Z7298,(R u68 Z169 68)⟩,⟨Z1076,Z5157,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z5697,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z6674 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),Z3879,Z7469,(R u1 Z392 1)⟩,⟨Z1293,(R Z5311 u87 87),Z1293,Z1293⟩,⟨Z2162,Z5803,Z2162,Z2162⟩,⟨(R u121 Z2977 121),Z6906,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4372 u32 32) u96 96),Z7715,(R u15 Z615 15)⟩,⟨Z1424,(R (R Z5439 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨(R Z3209 u110 110),Z7011,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z888,Z4582,Z888,Z888⟩,⟨(R u65 Z1689 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6364,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3501,Z7176,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z7181,(R u1 Z8 1)⟩,⟨Z894,Z4604,Z894,Z894⟩,⟨(R u65 Z1703 65),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z6390,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z174 68),Z3722,Z7304,(R u68 Z174 68)⟩,⟨Z1093,Z5185,Z1093,Z1093⟩,⟨Z1931,Z5702,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R Z6702 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R Z7481 u116 116),(R u65 Z415 65)⟩,⟨Z1302,Z5319,Z1302,Z1302⟩,⟨Z2177,Z5811,Z2177,Z2177⟩,⟨(R u121 Z2982 121),Z6912,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4425 u32 32) u96 96) u103 103),(R (R Z7728 u110 110) u116 116),(R u78 Z633 78)⟩,⟨(R Z1441 u96 96),Z5452,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨Z3254,(R Z7027 u110 110),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7213 u116 116),(R u65 Z28 65)⟩,⟨Z940,Z4692,Z940,Z940⟩,⟨Z1752,(R (R Z5620 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u53 Z2726 53),Z6474,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,Z3756,(R Z7388 u110 110),Z225⟩,⟨Z1125,(R Z5220 u87 87),Z1125,Z1125⟩,⟨(R Z1998 u40 40),(R Z5728 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2895 104),Z6750,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z466 u14 14),Z4172,Z7524,(R Z466 u14 14)⟩,⟨Z1330,(R (R Z5350 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u121 Z3029 121),Z6936,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4449 u32 32) u96 96),(R Z7778 u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1479,Z5506,Z1479,Z1479⟩,⟨(R u15 Z2420 15),Z6150,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3603,(R Z7246 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z5078,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R (R Z5643 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2745 117),Z6537,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3800,Z7425,(R u15 Z290 15)⟩,⟨(R Z1203 u32 32),(R (R (R Z5246 u32 32) u87 87) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2099 57),Z5755,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2933 121),Z6810,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4242 u87 87),(R Z7586 u116 116),(R Z544 u79 79)⟩,⟨Z1366,Z5396,Z1366,Z1366⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨Z3094,Z6960,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4466 u32 32) u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u78 Z1532 78),Z5531,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6218 u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3376,Z7113,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R Z7274 u110 110),(R u4 Z158 4)⟩,⟨(R u53 Z1033 53),(R (R Z5124 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5667,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2763 53),Z6589,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R Z7451 u116 116),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z5282 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2143,Z5783,Z2143,Z2143⟩,⟨(R u57 Z2950 57),(R Z6876 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4317 u32 32) u96 96),Z7692,(R u68 Z581 68)⟩,⟨Z1390,Z5423,Z1390,Z1390⟩,⟨(R u112 Z2285 112),Z6033,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u64 Z3170 64),(R Z6990 u116 116),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z811,(R Z4536 u103 103),Z811,Z811⟩,⟨Z1571,Z5584,Z1571,Z1571⟩,⟨(R Z2610 u116 116),Z6314,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3470,(R Z7148 u110 110),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3539,Z7191,(R u1 Z15 1)⟩,⟨Z901,Z4626,Z901,Z901⟩,⟨Z1720,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1720,Z1720⟩,⟨Z2679,Z6409,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z181 1),Z3727,Z7344,(R u1 Z181 1)⟩,⟨Z1104,(R Z5196 u87 87),Z1104,Z1104⟩,⟨(R Z1945 u40 40),Z5706,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2821 53),Z6717,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3922 u32 32) u96 96),Z7490,(R u65 Z424 65)⟩,⟨Z1312,Z5328,Z1312,Z1312⟩,⟨(R Z2184 u110 110),Z5816,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3001 57),Z6917,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4430 u32 32) u96 96),(R Z7744 u110 110),(R Z651 u79 79)⟩,⟨(R Z1445 u96 96),(R Z5462 u103 103),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2365,Z6106,Z2365,Z2365⟩,⟨(R Z3258 u128 128),(R Z7034 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,Z7227,(R u65 Z32 65)⟩,⟨Z952,Z4708,Z952,Z952⟩,⟨Z1762,(R (R Z5624 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u53 Z2731 53),Z6493,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3778,Z7398,(R Z253 u14 14)⟩,⟨Z1134,(R Z5231 u87 87),Z1134,Z1134⟩,⟨Z2003,(R Z5738 u103 103),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z6761,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4190 u87 87),(R Z7535 u110 110),(R u78 Z479 78)⟩,⟨Z1338,Z5361,Z1338,Z1338⟩,⟨Z2222,Z5862,Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z6941,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4454 u32 32) u96 96),(R Z7799 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1496,(R (R Z5511 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u112 Z2433 112),(R Z6164 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,(R Z7078 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R Z7253 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5102 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u103 103),(R (R Z5647 u32 32) u96 96),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2751 117),Z6544,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3806,Z7431,(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5259 u87 87) u103 103),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2115 121),Z5764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2937 121),(R Z6827 u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4258,(R Z7625 u116 116),(R u4 Z551 4)⟩,⟨Z1372,Z5406,Z1372,Z1372⟩,⟨(R Z2267 u48 48),Z5974,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3103 u116 116) u128 128),Z6972,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z721 15),Z4480,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u78 Z1543 78),(R Z5540 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6238,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,Z7119,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R Z7285 u116 116),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),Z5135,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5675,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),(R Z6614 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,Z7458,(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R Z5289 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5787,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z6889,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4336,(R Z7701 u110 110),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5431 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2306,Z6046,Z2306,Z2306⟩,⟨(R u64 Z3174 64),Z6998,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4556,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5588 u32 32) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2623,(R Z6334 u110 110),Z2623,Z2623⟩,⟨Z3488,(R Z7156 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7195,(R u65 Z20 65)⟩,⟨Z911,Z4644,Z911,Z911⟩,⟨Z1734,(R (R Z5611 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2690,Z6422,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z206 65),Z3733,Z7353,(R u65 Z206 65)⟩,⟨Z1114,(R Z5207 u87 87),Z1114,Z1114⟩,⟨(R u104 Z1951 104),(R Z5714 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2843 117),Z6726,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4137 u32 32) u96 96),Z7502,(R u65 Z431 65)⟩,⟨Z1317,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1317,Z1317⟩,⟨(R Z2188 u110 110),Z5832,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3011 57),Z6923,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4434 u32 32) u96 96),(R Z7759 u110 110),(R u78 Z683 78)⟩,⟨Z1452,Z5477,Z1452,Z1452⟩,⟨Z2412,Z6122,Z2412,Z2412⟩,⟨Z3263,Z7044,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3587,Z7235,(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4731,Z967,Z967⟩,⟨Z1773,(R (R Z5629 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6506,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3786,Z7408,(R u78 Z263 78)⟩,⟨Z1150,(R (R (R Z5237 u32 32) u87 87) u96 96),Z1150,Z1150⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z5744 u103 103),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u57 Z2924 57),Z6781,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4208 u87 87),(R (R Z7562 u110 110) u116 116),(R u15 Z506 15)⟩,⟨Z1346,(R Z5372 u103 103),Z1346,Z1346⟩,⟨Z2233,Z5868,Z2233,Z2233⟩,⟨(R u64 Z3058 64),Z6946,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4458 u32 32) u96 96),(R (R Z7813 u110 110) u116 116),(R u15 Z709 15)⟩,⟨Z1500,(R (R Z5516 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u112 Z2487 112),Z6182,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3352,Z7087,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,Z7260,(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),Z6557,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,Z3827,Z7439,Z334⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5265 u87 87) u103 103),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z5775,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z6846 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4270 u103 103),Z7643,(R u4 Z560 4)⟩,⟨Z1377,Z5411,Z1377,Z1377⟩,⟨Z2272,Z5989,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6979,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4504,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1553,Z5556,Z1553,Z1553⟩,⟨Z2581,(R Z6278 u110 110),Z2581,Z2581⟩,⟨Z3418,(R Z7126 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3708,Z7295,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z5144 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5685,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),(R Z6638 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3876,(R Z7464 u110 110),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1288,(R Z5308 u87 87),Z1288,Z1288⟩,⟨Z2159,Z5794,Z2159,Z2159⟩,⟨(R u121 Z2974 121),Z6901,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z599,Z4368,(R Z7708 u110 110),Z599⟩,⟨(R Z1420 u32 32),(R (R Z5435 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2320,Z6058,Z2320,Z2320⟩,⟨(R Z3206 u128 128),(R Z7005 u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z864,Z4574,Z864,Z864⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5593 u32 32) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2639,Z6358,Z2639,Z2639⟩,⟨Z3495,(R (R Z7168 u110 110) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7200 u116 116),(R u65 Z24 65)⟩,⟨Z916,Z4682,Z916,Z916⟩,⟨Z1743,(R (R Z5615 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u53 Z2722 53),Z6450,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3739,(R Z7366 u110 110),(R u65 Z213 65)⟩,⟨Z1118,(R Z5213 u87 87),Z1118,Z1118⟩,⟨(R u104 Z1966 104),(R Z5722 u103 103),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u64 Z2868 64),Z6734,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z456,(R Z4148 u103 103),Z7512,Z456⟩,⟨Z1326,(R (R Z5346 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2196,Z5836,Z2196,Z2196⟩,⟨(R u57 Z3015 57),(R Z6928 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4440 u32 32) u96 96),(R (R Z7764 u110 110) u116 116),(R u78 Z690 78)⟩,⟨Z1471,Z5483,Z1471,Z1471⟩,⟨(R u15 Z2416 15),Z6133,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3275 64),(R Z7051 u116 116),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,Z7241,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z5065 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R (R Z5639 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6522,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3793,Z7414,(R u78 Z274 78)⟩,⟨Z1155,(R (R (R Z5242 u32 32) u87 87) u96 96),Z1155,Z1155⟩,⟨(R u57 Z2086 57),(R Z5750 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z6790,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z535,(R Z4220 u87 87),(R Z7576 u116 116),Z535⟩,⟨Z1358,Z5381,Z1358,Z1358⟩,⟨Z2238,Z5914,Z2238,Z2238⟩,⟨(R u64 Z3071 64),(R Z6955 u110 110),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4462 u32 32) u96 96),(R (R Z7844 u110 110) u116 116),(R u15 Z713 15)⟩,⟨Z1518,(R (R Z5520 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2507,Z6197,Z2507,Z2507⟩,⟨Z3359,Z7098,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,Z7267,(R u4 Z154 4)⟩,⟨(R Z1018 u116 116),(R (R Z5119 u32 32) u96 96),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u4 Z1838 4),(R Z5660 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2759 53),Z6570,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3837,Z7444,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5274 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z5779,Z2131,Z2131⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),Z4290,(R Z7669 u110 110),(R u4 Z566 4)⟩,⟨Z1386,(R (R Z5418 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2276,(R Z6014 u110 110),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6985,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4511,Z758,Z758⟩,⟨(R u15 Z1567 15),Z5564,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2605,Z6302,Z2605,Z2605⟩,⟨Z3427,Z7140,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3716,Z7299,(R u68 Z170 68)⟩,⟨Z1082,Z5161,Z1082,Z1082⟩,⟨(R u117 Z1917 117),Z5698,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),Z6678,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3880,(R Z7470 u110 110),(R u1 Z395 1)⟩,⟨Z1294,(R Z5312 u87 87),Z1294,Z1294⟩,⟨Z2164,Z5804,Z2164,Z2164⟩,⟨(R u121 Z2978 121),Z6907,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4418,(R Z7716 u116 116),Z618⟩,⟨Z1429,(R (R Z5440 u32 32) u96 96),Z1429,Z1429⟩,⟨(R Z2342 u110 110),Z6074,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3211,(R Z7012 u110 110),Z3211,Z3211⟩⟩,⟨⟨Z889,Z4584,Z889,Z889⟩,⟨(R u65 Z1692 65),(R (R Z5597 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6370,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7184 u110 110),(R u1 Z9 1)⟩,⟨Z895,Z4608,Z895,Z895⟩,⟨Z1706,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1706,Z1706⟩,⟨Z2671,(R Z6394 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z175,Z3724,(R Z7318 u116 116),Z175⟩,⟨Z1098,Z5192,Z1098,Z1098⟩,⟨Z1933,Z5703,Z1933,Z1933⟩,⟨(R u53 Z2818 53),Z6714,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R Z7483 u110 110),(R u65 Z418 65)⟩,⟨Z1305,Z5321,Z1305,Z1305⟩,⟨Z2178,Z5812,Z2178,Z2178⟩,⟨Z2998,(R Z6913 u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7730 u116 116),(R u78 Z634 78)⟩,⟨(R Z1442 u96 96),(R Z5455 u103 103),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2353,(R Z6093 u116 116),Z2353,Z2353⟩,⟨Z3255,Z7028,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,Z7216,(R u65 Z29 65)⟩,⟨Z941,Z4696,Z941,Z941⟩,⟨Z1755,(R (R Z5621 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u53 Z2727 53),(R Z6477 u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z228,Z3763,Z7389,Z228⟩,⟨Z1126,(R (R (R Z5222 u32 32) u87 87) u96 96),Z1126,Z1126⟩,⟨(R Z2000 u40 40),(R Z5729 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u104 Z2901 104),Z6755,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u78 Z472 78),Z4178,Z7526,(R u78 Z472 78)⟩,⟨Z1335,(R (R Z5351 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2215,Z5859,Z2215,Z2215⟩,⟨(R u121 Z3036 121),Z6937,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4450 u32 32) u96 96),(R Z7787 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1485,Z5508,Z1485,Z1485⟩,⟨(R u15 Z2421 15),(R Z6154 u110 110),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3323,Z7073,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3613,Z7248,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z5080,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u103 103),(R (R Z5644 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2747 117),Z6538,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3801,Z7427,(R u15 Z296 15)⟩,⟨(R Z1208 u32 32),(R Z5254 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z5757,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z6816 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4244 u87 87),Z7597,(R Z545 u79 79)⟩,⟨Z1367,Z5403,Z1367,Z1367⟩,⟨Z2245,Z5962,Z2245,Z2245⟩,⟨(R (R Z3099 u116 116) u128 128),Z6962,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4467 u32 32) u96 96),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1533,(R Z5536 u103 103),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6222,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3378,(R Z7114 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3680,Z7275,(R u68 Z159 68)⟩,⟨(R u53 Z1036 53),(R (R Z5125 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1859 68),Z5669,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R Z6594 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3858,Z7453,(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5283 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2147,Z5784,Z2147,Z2147⟩,⟨(R u57 Z2951 57),Z6884,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4318 u32 32) u96 96),(R Z7693 u110 110),(R u68 Z583 68)⟩,⟨Z1391,Z5428,Z1391,Z1391⟩,⟨(R u112 Z2287 112),Z6034,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u64 Z3171 64),Z6992,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4546 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1572 15),Z5585,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2611,Z6318,Z2611,Z2611⟩,⟨Z3471,(R Z7150 u116 116),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3540,Z7192,(R u1 Z16 1)⟩,⟨Z903,Z4628,Z903,Z903⟩,⟨Z1724,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1724,Z1724⟩,⟨Z2680,Z6412,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z182 1),Z3729,(R Z7349 u110 110),(R u1 Z182 1)⟩,⟨Z1105,(R Z5200 u87 87),Z1105,Z1105⟩,⟨(R Z1947 u40 40),Z5707,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2822 53),Z6719,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4122 u87 87),Z7491,(R u65 Z427 65)⟩,⟨Z1313,Z5336,Z1313,Z1313⟩,⟨(R Z2185 u110 110),Z5828,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3002 57),Z6920,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4431 u32 32) u96 96),(R Z7746 u116 116),(R u78 Z679 78)⟩,⟨(R Z1446 u96 96),Z5471,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2371 u14 14) u48 48),Z6110,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨(R Z3259 u128 128),Z7037,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3583,Z7229,(R u65 Z33 65)⟩,⟨Z958,Z4717,Z958,Z958⟩,⟨Z1763,(R (R Z5626 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u53 Z2732 53),Z6494,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3780,Z7399,(R Z254 u14 14)⟩,⟨Z1135,(R Z5232 u87 87),Z1135,Z1135⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z5739 u103 103),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2919 57),(R Z6762 u116 116),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4201 u32 32) u87 87) u96 96),(R Z7537 u116 116),(R u78 Z485 78)⟩,⟨Z1339,Z5362,Z1339,Z1339⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,⟨(R u121 Z3040 121),(R Z6942 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4455 u32 32) u96 96),(R Z7808 u110 110),(R u15 Z706 15)⟩,⟨Z1497,(R (R Z5512 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2439,Z6170,Z2439,Z2439⟩,⟨Z3339,Z7079,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,Z7254,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z5103,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1817 u103 103),(R (R Z5648 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2752 117),Z6549,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3808,(R Z7432 u116 116),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5260 u87 87) u103 103),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 Z2117 121),Z5765,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2938 121),Z6831,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4261 u32 32) u96 96),(R Z7639 u110 110),(R u4 Z554 4)⟩,⟨Z1373,Z5407,Z1373,Z1373⟩,⟨(R Z2268 u48 48),Z5978,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3104 u116 116) u128 128),Z6973,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4484,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u78 Z1545 78),Z5542,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2560,Z6253,Z2560,Z2560⟩,⟨Z3413,Z7120,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R Z7287 u110 110),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),Z5137,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5677,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),Z6618,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3873,(R Z7459 u116 116),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1277 121),(R Z5290 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2154,Z5788,Z2154,Z2154⟩,⟨(R u57 Z2955 57),Z6892,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4340,Z7702,(R u68 Z590 68)⟩,⟨Z1398,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1398,Z1398⟩,⟨Z2316,Z6050,Z2316,Z2316⟩,⟨Z3183,Z7001,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z845 65),Z4566,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5589 u32 32) u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2633,Z6338,Z2633,Z2633⟩,⟨Z3489,(R Z7163 u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,Z7197,(R u65 Z21 65)⟩,⟨Z913,Z4648,Z913,Z913⟩,⟨Z1735,(R (R Z5612 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2691,Z6430,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z207 65),Z3735,(R Z7358 u110 110),(R u65 Z207 65)⟩,⟨Z1115,(R (R (R Z5209 u32 32) u87 87) u96 96),Z1115,Z1115⟩,⟨(R u104 Z1954 104),(R Z5715 u103 103),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z6727 u110 110),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨Z436,(R (R Z4138 u32 32) u96 96),Z7504,Z436⟩,⟨Z1320,(R (R Z5342 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u57 Z3012 57),Z6924,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4436 u32 32) u96 96),Z7760,(R u78 Z684 78)⟩,⟨Z1458,Z5478,Z1458,Z1458⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,⟨(R u64 Z3265 64),Z7048,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,Z7238,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u87 87),Z4732,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1776,(R (R Z5630 u32 32) u96 96),Z1776,Z1776⟩,⟨(R u117 Z2738 117),Z6514,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z264,Z3787,(R Z7409 u116 116),Z264⟩,⟨Z1151,(R (R (R Z5238 u32 32) u87 87) u96 96),Z1151,Z1151⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5745 u103 103),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u57 Z2926 57),Z6786,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4212 u87 87) u103 103),Z7567,(R u15 Z512 15)⟩,⟨Z1347,Z5373,Z1347,Z1347⟩,⟨Z2234,Z5869,Z2234,Z2234⟩,⟨Z3061,Z6947,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4459 u32 32) u96 96),(R Z7823 u110 110),(R u15 Z710 15)⟩,⟨Z1505,(R (R Z5517 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6186,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3353,(R Z7091 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3645,(R Z7261 u110 110),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),(R Z6561 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R Z7440 u110 110),(R u4 Z335 4)⟩,⟨(R Z1234 u96 96),(R (R Z5266 u87 87) u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2125 121),Z5776,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z6848,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4274,Z7655,(R u4 Z561 4)⟩,⟨Z1379,Z5412,Z1379,Z1379⟩,⟨(R u112 Z2273 112),Z5998,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6980 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4506,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1564,Z5557,Z1564,Z1564⟩,⟨Z2582,(R Z6286 u116 116),Z2582,Z2582⟩,⟨Z3420,(R Z7133 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3710,Z7296,(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z5148,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),Z6642,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z3877,Z7465,Z387⟩,⟨Z1289,(R Z5309 u87 87),Z1289,Z1289⟩,⟨Z2160,Z5795,Z2160,Z2160⟩,⟨(R u121 Z2975 121),Z6902,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4369 u32 32) u96 96),(R Z7710 u116 116),(R u15 Z611 15)⟩,⟨Z1422,(R (R Z5437 u32 32) u96 96),Z1422,Z1422⟩,⟨Z2321,Z6061,Z2321,Z2321⟩,⟨(R (R Z3207 u110 110) u128 128),Z7006,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z882,Z4578,Z882,Z882⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5594 u32 32) u96 96),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2658,Z6361,Z2658,Z2658⟩,⟨Z3498,(R Z7170 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,Z7205,(R u65 Z25 65)⟩,⟨Z917,Z4684,Z917,Z917⟩,⟨Z1744,(R (R Z5616 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2723 53),Z6453,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3741,Z7367,(R u65 Z214 65)⟩,⟨Z1119,(R Z5214 u87 87),Z1119,Z1119⟩,⟨(R Z1975 u110 110),(R Z5723 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 Z2874 64),Z6736,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4150,(R Z7518 u110 110),(R Z461 u14 14)⟩,⟨Z1327,(R (R Z5347 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2198,Z5837,Z2198,Z2198⟩,⟨(R u121 Z3026 121),Z6929,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4445 u32 32) u96 96),Z7771,(R u78 Z692 78)⟩,⟨Z1472,Z5486,Z1472,Z1472⟩,⟨(R u15 Z2417 15),Z6134,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z7053,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,Z7243,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z5070 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R (R Z5640 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u117 Z2742 117),(R Z6526 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,Z3794,Z7418,Z277⟩,⟨Z1182,(R (R (R Z5243 u32 32) u87 87) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5751 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),(R Z6791 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4222 u87 87),Z7579,(R Z540 u79 79)⟩,⟨Z1359,Z5386,Z1359,Z1359⟩,⟨Z2239,Z5923,Z2239,Z2239⟩,⟨Z3072,Z6956,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4463 u32 32) u96 96),(R Z7846 u116 116),(R u15 Z714 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5526,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3372,(R Z7105 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3671,(R Z7268 u110 110),(R u4 Z155 4)⟩,⟨Z1023,(R (R Z5121 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5661 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),Z6581,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3839,Z7448,(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z5276 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5780,Z2136,Z2136⟩,⟨(R u57 Z2947 57),(R Z6861 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4294,(R Z7678 u110 110),(R u68 Z574 68)⟩,⟨Z1387,Z5419,Z1387,Z1387⟩,⟨(R u112 Z2279 112),Z6018,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6987,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4512,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1568,Z5579,Z1568,Z1568⟩,⟨(R Z2607 u116 116),Z6306,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3462,(R Z7141 u110 110),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3718,Z7300,(R u68 Z171 68)⟩,⟨Z1087,Z5163,Z1087,Z1087⟩,⟨(R Z1919 u103 103),Z5699,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2808 53),(R Z6682 u116 116),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3881,Z7471,(R u1 Z396 1)⟩,⟨Z1296,(R (R Z5314 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2166,Z5807,Z2166,Z2166⟩,⟨(R u121 Z2979 121),Z6908,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z619,(R (R Z4421 u32 32) u96 96),(R Z7723 u110 110),Z619⟩,⟨Z1430,(R (R Z5441 u32 32) u96 96),Z1430,Z1430⟩,⟨(R Z2344 u110 110),Z6082,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u64 Z3221 64),Z7013,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z890,Z4588,Z890,Z890⟩,⟨(R u65 Z1694 65),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6374,Z2665,Z2665⟩,⟨Z3506,Z7178,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36645 ok36645)
