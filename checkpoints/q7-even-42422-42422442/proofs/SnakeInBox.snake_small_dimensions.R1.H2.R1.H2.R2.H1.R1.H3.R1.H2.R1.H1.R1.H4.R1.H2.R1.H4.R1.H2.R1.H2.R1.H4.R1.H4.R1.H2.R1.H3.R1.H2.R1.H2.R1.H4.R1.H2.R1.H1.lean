import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s40883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16712130791) (lf 7010510422517748121612) (lf 57349)) (node (lf 1269787) (lf 116561319460892) (lf 7010564480006927826982) (lf 1269787)) (node (lf 11879653521) (lf 1008919572671741980) (lf 11879653521) (lf 11879653521)) (node (lf 1712329) (lf 950362884595482632) (lf 1712329) (lf 1712329))) (node (node (lf 79790579942186610048679940) (lf 3440913) (lf 7674692289463813898254) (lf 79790579942186610048679940)) (node (lf 125905692598437) (lf 123156241842240) (lf 882808888305942588) (lf 125905692598437)) (node (lf 34638576115755) (lf 8264925063722461151272) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 14966587500) (lf 14564368537) (lf 14564368537))) (node (node (lf 87420906365067) (lf 3408183) (lf 765702107344224292) (lf 87420906365067)) (node (lf 58827831894059) (lf 8264979093723850162192) (lf 58827831894059) (lf 58827831894059)) (node (lf 105015911309487) (lf 819750793988456494) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851))) (node (node (lf 1204243) (lf 3211625) (lf 114359947591760) (lf 1204243)) (node (lf 61027123601455) (lf 9150485864056349065240) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668971721) (lf 8265096208204882935862) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 7674647250169005228040) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1597575) (lf 8523833403) (lf 8560081960708442816524) (lf 1597575)) (node (lf 10478164998020038606860) (lf 878304193193394216) (lf 7010555475006696325162) (lf 10478164998020038606860)) (node (lf 1089971177395601554) (lf 7822194193255813709854) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 950363984375562252) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110511187435657) (lf 3522845) (lf 1098966279941685268) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 1117015865977405536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138001528610987) (lf 1008898681950699560) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 1044951123033391140) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6420178585566483398790) (lf 3440961) (lf 882796797167697958) (lf 6420178585566483398790)) (node (lf 8633913991695749628042) (lf 1008885489824694288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1614019) (lf 8265096203806836424750) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 6272559592575707807752) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 6936741473815424745508) (lf 83418980840614172431630340)) (node (lf 131403519221931) (lf 1008893184392282140) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772278987) (lf 9150512904345811009594) (lf 15772278987) (lf 15772278987)) (node (lf 13503584176538449985582) (lf 936823496532164616) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 4630814725) (lf 8523817025) (lf 1044912086612508684) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 123151745310772) (lf 936842188229836842) (lf 8191210140627843104918)) (node (lf 1499191) (lf 1116979577059967006) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 122605076840462) (lf 581655) (lf 581655))) (node (node (lf 13624254603) (lf 3260711) (lf 6494019607249497178132) (lf 13624254603)) (node (lf 26940786663433) (lf 1008885487810871312) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738221977645) (lf 954857684640104492) (lf 35738221977645) (lf 35738221977645)) (node (lf 1040479) (lf 1004407181917274154) (lf 1040479) (lf 1040479))) (node (node (lf 44533509398537) (lf 3408207) (lf 801737501433020464) (lf 44533509398537)) (node (lf 59927477755949) (lf 756688304577249304) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670170696942895236) (lf 113254932676660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1098966279136378888) (lf 16040911047) (lf 16040911047))) (node (node (lf 3691241495) (lf 3359103) (lf 7010564478907416199204) (lf 3691241495)) (node (lf 131404458745999) (lf 1116987273641295900) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 113258154016832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857454665904) (lf 7010429357724455305228) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 6125057700878335901710) (lf 9597689991)) (node (lf 352291) (lf 954870335869190202) (lf 7674701315354766327856) (lf 352291)) (node (lf 9076653868811560468630) (lf 1116979577060065310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 122606553661476) (lf 2023575) (lf 2023575))) (node (node (lf 11610988683) (lf 3211569) (lf 801722104780570644) (lf 11610988683)) (node (lf 128104447402121) (lf 9150359758868735950864) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356146207) (lf 94566456229932) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 116010288775216) (lf 876647) (lf 876647))) (node (node (lf 88520417976457) (lf 3359067) (lf 855787294031331388) (lf 88520417976457)) (node (lf 103915460010125) (lf 1116976278525083672) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 123153758814260) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 7674593206973476683784) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573011789929414664) (lf 1008913528579162128) (lf 936838889694953508) (lf 10330573011789929414664)) (node (lf 35737416605713) (lf 100064014286876) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 9150593980134220103758) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434528969722038816768052) (lf 1098966279404814348) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 90119) (lf 1117028513516142774) (lf 6936741460621285212172) (lf 90119)) (node (lf 3959660571) (lf 10939777052) (lf 7674692302657953431590) (lf 3959660571)) (node (lf 63225610018867) (lf 1117009263874179100) (lf 63225610018867) (lf 63225610018867)) (node (lf 1712273) (lf 1044957718224109576) (lf 1712273) (lf 1712273))) (node (node (lf 79791760605869320014209030) (lf 3293461) (lf 738678309751390228) (lf 79791760605869320014209030)) (node (lf 8412490009117514285188) (lf 10939777088) (lf 8781695117560772362300) (lf 8412490009117514285188)) (node (lf 94905178124558541550600218) (lf 954855485616848936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 950350791846445092) (lf 16711885001) (lf 16711885001))) (node (node (lf 96216999387271) (lf 3391803) (lf 855774099891798052) (lf 96216999387271)) (node (lf 90068884532266470469812234) (lf 927820693310537744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 860289795624386718) (lf 837765192497971246) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403094675) (lf 3178861) (lf 130852622024812) (lf 10403094675)) (node (lf 61026049810471) (lf 8265096191712208519192) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769540) (lf 1008906380545622070) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1126030764498567338) (lf 7674692286165279014920) (lf 1126030764498567338) (lf 1126030764498567338)))) (node (node (node (lf 1335443) (lf 16846315707) (lf 801717706734059532) (lf 1335443)) (node (lf 34636696838159) (lf 94568939257900) (lf 9002803834970951778346) (lf 34636696838159)) (node (lf 33538661834773) (lf 6715398556030482104350) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726246480931749908) (lf 1044951121422778380) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 7379454313395251101828) (lf 3473695) (lf 6567779561946705330196) (lf 7379454313395251101828)) (node (lf 100617059360903) (lf 136352529105016) (lf 100617059360903) (lf 100617059360903)) (node (lf 9224227824150620029098) (lf 927833890671411240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728715) (lf 1071979317867429924) (lf 1728715) (lf 1728715))) (node (node (lf 7600842271574581174406) (lf 3547567) (lf 1071947981517602854) (lf 7600842271574581174406)) (node (lf 26941055131661) (lf 83567178907672) (lf 26941055131661) (lf 26941055131661)) (node (lf 55531042054213) (lf 1008901982499110958) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 666607518889443336) (lf 1892455) (lf 1892455))) (node (node (lf 83572884127876) (lf 3342709) (lf 8560054952304818077732) (lf 83572884127876)) (node (lf 105015240155279) (lf 92362466721820) (lf 105015240155279) (lf 105015240155279)) (node (lf 13624713357) (lf 954865384040333370) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 5460875833932270125068) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13221568645) (lf 1729451534196670528) (lf 666610817424326670) (lf 13221568645)) (node (lf 88521357598865) (lf 13087260724) (lf 6936777509209513541680) (lf 88521357598865)) (node (lf 11437512784544503578662) (lf 8264961087021922041886) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827033) (lf 122606285127700) (lf 1827033) (lf 1827033))) (node (node (lf 13624500363) (lf 3162411) (lf 765693307761541140) (lf 13624500363)) (node (lf 57727649128485) (lf 6715326490739862650896) (lf 57727649128485) (lf 57727649128485)) (node (lf 11658630518499585720364) (lf 819749694476828716) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1826975) (lf 116009886122026) (lf 1826975) (lf 1826975))) (node (node (lf 10035389090457605750792) (lf 3211601) (lf 936845490254381104) (lf 10035389090457605750792)) (node (lf 59926403915789) (lf 7822194189957278826520) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 8456241204) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 6567779555349635563528) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268893319) (lf 3473791) (lf 7010609514903689986084) (lf 10268893319)) (node (lf 8781505959783715651726) (lf 95661806960668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 1117015860944044096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 738678309214519308) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 8781388847497343172622) (lf 10134610055)) (node (lf 1400995) (lf 1008913531397734458) (lf 9002866888664269963312) (lf 1400995)) (node (lf 16711491737) (lf 900806795349000222) (lf 16711491737) (lf 16711491737)) (node (lf 5973385289) (lf 122606956314666) (lf 5973385289) (lf 5973385289))) (node (node (lf 11610988677) (lf 3162419) (lf 9002857866071852417044) (lf 11610988677)) (node (lf 11342749833) (lf 8264925050528321617936) (lf 11342749833) (lf 11342749833)) (node (lf 34638576148511) (lf 8265069181109560524844) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 950362887414054962) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114909770817677) (lf 3318163) (lf 1071960076145508412) (lf 114909770817677)) (node (lf 846773498580123788) (lf 819738703521300504) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99135754527527676485877828) (lf 8264979114614571089974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 6494019600652427411464) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520954929289) (lf 89620398735384) (lf 1071946878650515492) (lf 88520954929289)) (node (lf 11215841098488869093392) (lf 1116994970222805020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010252492816) (lf 1008922873220038740) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16443662549) (lf 6567779557548658819084) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1106053) (lf 16712130805) (lf 8560054939110678544396) (lf 1106053)) (node (lf 12550660251) (lf 1008893184392323102) (lf 8560145025396877279270) (lf 12550660251)) (node (lf 92487031301390908245950482) (lf 136347898544156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206673) (lf 1004392886252634124) (lf 15101206673) (lf 15101206673))) (node (node (lf 92919001325703) (lf 3473689) (lf 801728704534691860) (lf 92919001325703)) (node (lf 30239724216359) (lf 1008919579315667022) (lf 882809987817570366) (lf 30239724216359)) (node (lf 103916399648939) (lf 8264961092519480180776) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 950356289404665892) (lf 761931) (lf 761931))) (node (node (lf 113811198713999) (lf 3178813) (lf 90170691780644) (lf 113811198713999)) (node (lf 102815948431499) (lf 79173293441040) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015575691422) (lf 900815587818078254) (lf 105015575691422) (lf 105015575691422)) (node (lf 7315693637) (lf 6493893499862860808200) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 6936723459416915230756) (lf 7748434236364146507923)) (node (lf 34637770711055) (lf 1008889887871205400) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769480) (lf 954865381221597242) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 200118431989804) (lf 7231979435594699227144) (lf 200118431989804) (lf 200118431989804)))) (node (node (node (lf 872488965) (lf 16779215036) (lf 846753703007846412) (lf 872488965)) (node (lf 10551960982613777367054) (lf 94568939765804) (lf 7674692304856976687146) (lf 10551960982613777367054)) (node (lf 64324987412501) (lf 7822203200455068467230) (lf 64324987412501) (lf 64324987412501)) (node (lf 972894631594852500) (lf 1071979316256817164) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 1138699) (lf 3195173) (lf 9002749779680795328532) (lf 1138699)) (node (lf 8486322024707362447522) (lf 684626316653428752) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9224227823600260169882) (lf 1008898683964227624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 1004399485067329574) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854093) (lf 3260741) (lf 846770199171924010) (lf 26939175854093)) (node (lf 59926403964965) (lf 1116976278524887064) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295834821) (lf 1116992771199516724) (lf 14295834821) (lf 14295834821)) (node (lf 7986864231) (lf 792721504474628104) (lf 7986864231) (lf 7986864231))) (node (node (lf 116558232961156) (lf 3424633) (lf 6567833613938326896676) (lf 116558232961156)) (node (lf 96218744414351) (lf 900812289282998300) (lf 96218744414351) (lf 96218744414351)) (node (lf 13960298636) (lf 927851479636181056) (lf 13960298636) (lf 13960298636)) (node (lf 16040927441) (lf 6567680478356856487948) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 801728704132038670) (lf 11074183301)) (node (lf 88521290481808) (lf 1008906383028650038) (lf 9002812845468741419056) (lf 88521290481808)) (node (lf 12282388647) (lf 7822257243650597011486) (lf 12282388647) (lf 12282388647)) (node (lf 1728711) (lf 950356288330924052) (lf 1728711) (lf 1728711))) (node (node (lf 15944059559941) (lf 3309867) (lf 7010555462912068419604) (lf 15944059559941)) (node (lf 97318121824421) (lf 756683906530738192) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564735) (lf 8264979109117012951084) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 950357389721616432) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 97316511015053) (lf 3391829) (lf 846774597218435122) (lf 97316511015053)) (node (lf 103915728511147) (lf 783709902341521432) (lf 103915728511147) (lf 103915728511147)) (node (lf 15503777927) (lf 109959619084340) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757368004680) (lf 8560027915313891016712) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671546503) (lf 3277185) (lf 846766897147379748) (lf 10671546503)) (node (lf 26941189365801) (lf 102258474123292) (lf 26941189365801) (lf 26941189365801)) (node (lf 113813078204559) (lf 9150539933640156676168) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 801728703997820940) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 747675610717143054) (lf 13356032135)) (node (lf 29139809902597) (lf 102265521160250) (lf 7010609522600271380530) (lf 29139809902597)) (node (lf 136351657033880) (lf 9150593953745941037086) (lf 136351657033880) (lf 136351657033880)) (node (lf 8120967257) (lf 122607493185586) (lf 8120967257) (lf 8120967257))) (node (node (lf 43431850270727) (lf 3309875) (lf 8781532965983954173972) (lf 43431850270727)) (node (lf 15637815465) (lf 1008885487811067920) (lf 15637815465) (lf 15637815465)) (node (lf 69823216705567) (lf 954857687458938924) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 122608163848252) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559497) (lf 3473761) (lf 1044939577892864062) (lf 114910844559497)) (node (lf 26941189349415) (lf 9150422813661565763608) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 954863182198341686) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150634525732254580904) (lf 765686710691774472) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805780629) (lf 1116999920173121560) (lf 765703203366191142) (lf 10805780629)) (node (lf 97318524526737) (lf 116553870213148) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712335) (lf 1004379691844468744) (lf 1712335) (lf 1712335)) (node (lf 16443547861) (lf 8560027917512914272268) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1597573) (lf 16712016089) (lf 6567833600744187363340) (lf 1597573)) (node (lf 33537050976269) (lf 1116979577060089886) (lf 8560226090190170095654) (lf 33537050976269)) (node (lf 133603213631667) (lf 756691607272882206) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 1004396184787566604) (lf 1990867) (lf 1990867))) (node (node (lf 92918464454789) (lf 3391773) (lf 936836693356052500) (lf 92918464454789)) (node (lf 88858040197222780681601030) (lf 1117009266760155220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 138001394393259) (lf 837761898123837480) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007699) (lf 1004406082002976804) (lf 1007699) (lf 1007699))) (node (node (lf 96217938911367) (lf 3277119) (lf 792724804620124198) (lf 96217938911367)) (node (lf 6862972516324592599178) (lf 8265096187314162008080) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4362575921) (lf 1116988373153087534) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 8781289765007005958152) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801155093) (lf 3244399) (lf 747687705345048612) (lf 46732801155093)) (node (lf 91277957943850287122137102) (lf 819741997224149020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12175328513094792527882) (lf 8265042167208377647162) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826438324303) (lf 8781505937789120135176) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 2483134469) (lf 8523800639) (lf 855760902262603788) (lf 2483134469)) (node (lf 105014166282391) (lf 13086752820) (lf 7231979454286396899370) (lf 105014166282391)) (node (lf 64324987297813) (lf 819741997224329246) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 1004396184921784334) (lf 729159) (lf 729159))) (node (node (lf 2885804043) (lf 3326245) (lf 7010510426915794632724) (lf 2885804043)) (node (lf 1384489) (lf 819734300642738192) (lf 1384489) (lf 1384489)) (node (lf 35738222026781) (lf 8264925065921484406828) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321693) (lf 1004399485335765034) (lf 6510321693) (lf 6510321693))) (node (node (lf 44533509398543) (lf 3424585) (lf 1044928582776586282) (lf 44533509398543)) (node (lf 33538393350181) (lf 711652308303462424) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111478853765) (lf 1008908577555300404) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 936836692550746120) (lf 16577798375) (lf 16577798375))) (node (node (lf 2080579607) (lf 3539321) (lf 8560081973902582349860) (lf 2080579607)) (node (lf 131403384971407) (lf 92367432777756) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139599) (lf 109959619084352) (lf 44535523139599) (lf 44535523139599)) (node (lf 15973810384) (lf 6051198665889813790732) (lf 15973810384) (lf 15973810384)))) (node (node (node (lf 1105927) (lf 3318163) (lf 936836692953399310) (lf 1105927)) (node (lf 123156108083344) (lf 107214598553654) (lf 846773494217146416) (lf 123156108083344)) (node (lf 12819292311) (lf 900806791725056030) (lf 12819292311) (lf 12819292311)) (node (lf 2023647) (lf 116008409726996) (lf 2023647) (lf 2023647))) (node (node (lf 9887652997285959254020) (lf 3440943) (lf 792714905525813268) (lf 9887652997285959254020)) (node (lf 97318121824393) (lf 756683910691487760) (lf 97318121824393) (lf 97318121824393)) (node (lf 69823350956091) (lf 927836086473326636) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 1004407182319927344) (lf 843877) (lf 843877))) (node (node (lf 114908697059465) (lf 3359063) (lf 1044932980823097394) (lf 114908697059465)) (node (lf 103915460059277) (lf 819738698689445912) (lf 103915460059277) (lf 103915460059277)) (node (lf 40136939708425) (lf 1008922871206674484) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 6494001586253917896712) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1253401) (lf 107212047908880) (lf 855774096402137124) (lf 1253401)) (node (lf 26941189333009) (lf 8456142876) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125297806) (lf 1117002667207360584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 64329148440629) (lf 936836692819181580) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 22541666230281) (lf 3293455) (lf 6936768483318561112078) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 113260637044800) (lf 9002866889763781591090) (lf 88255274378863047984037892)) (node (lf 34638710399027) (lf 8264916056523206393896) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 116011228725310) (lf 8120901657) (lf 8120901657))) (node (node (lf 43433863667727) (lf 3424565) (lf 1044916484659019796) (lf 43433863667727)) (node (lf 1400875) (lf 819734301314039824) (lf 1400875) (lf 1400875)) (node (lf 69823216607263) (lf 95661807009838) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892547) (lf 5460866824533992112136) (lf 1892547) (lf 1892547))) (node (node (lf 7674638247921714299016) (lf 3162467) (lf 107762877825092) (lf 7674638247921714299016)) (node (lf 34637904994343) (lf 1008889885857677336) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107132035269) (lf 8265042165009354391606) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 7674638242969750470664) (lf 7449960523) (lf 7449960523))) (node (node (lf 119307817394313) (lf 107214866432028) (lf 8560081975002093977638) (lf 119307817394313)) (node (lf 11879702673) (lf 954873077803057180) (lf 11879702673) (lf 11879702673)) (node (lf 15101206735) (lf 950352988990685192) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 6272640659568023879692) (lf 8121147447) (lf 8121147447)))))) (node (node (node (node (node (lf 90117) (lf 16712130743) (lf 747674511205515276) (lf 90117)) (node (lf 2080612379) (lf 123156241842204) (lf 8560090982201348735014) (lf 2080612379)) (node (lf 797232803100295312) (lf 1117005965339246620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027399313) (lf 1004406080123928584) (lf 14027399313) (lf 14027399313))) (node (node (lf 79791760533807327459983364) (lf 3457297) (lf 8560136005003482988558) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 123158389325888) (lf 8781532987974186729532) (lf 125905692565637)) (node (lf 94902964506261946789871642) (lf 783718702595293224) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272265) (lf 130856850292846) (lf 15101272265) (lf 15101272265))) (node (node (lf 96216999387275) (lf 3424567) (lf 792723705108496420) (lf 96216999387275)) (node (lf 90067113590792198824411146) (lf 9150422809263519252496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 105015911309471) (lf 8264961095818015064110) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 6936606350433440595976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422724115) (lf 3228009) (lf 1071971071261786192) (lf 3422724115)) (node (lf 61026184060943) (lf 900803496814116888) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311039013001) (lf 9150539923744552026166) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 8560090965708674318344) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1204363) (lf 2056435) (lf 792710507479302156) (lf 1204363)) (node (lf 85837127663780156267462668) (lf 1008898686447255592) (lf 7231916403891613597738) (lf 85837127663780156267462668)) (node (lf 1089973376418857106) (lf 8264916051025648255006) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 1004407179904008204) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110512261177481) (lf 3359007) (lf 6125057704176870785044) (lf 110512261177481)) (node (lf 100617059377319) (lf 123156242088032) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816351084699) (lf 1116985074618204200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 1044957720103157796) (lf 1827019) (lf 1827019))) (node (node (lf 7600770206283894702214) (lf 3473729) (lf 936839992696242214) (lf 7600770206283894702214)) (node (lf 1417261) (lf 1116971880881782800) (lf 1417261) (lf 1417261)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 6493920521460625080328) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371454885892) (lf 3228021) (lf 7010528450110397169700) (lf 83418980840616371454885892)) (node (lf 105015240155303) (lf 1116979577059786780) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197963) (lf 927843786276061242) (lf 13893197963) (lf 13893197963)) (node (lf 13503584176538181550126) (lf 8781587002582412951560) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 9463472261) (lf 8523620417) (lf 1071933684510982156) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 123158389325876) (lf 8781587021274110623786) (lf 8191210140627843104910)) (node (lf 34638307680295) (lf 86869874737182) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 87970863013908) (lf 974871) (lf 974871))) (node (node (lf 11476787339) (lf 3309863) (lf 7231889370199221420052) (lf 11476787339)) (node (lf 57727649128487) (lf 1116971880478375952) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738221977629) (lf 1008900880973856812) (lf 35738221977629) (lf 35738221977629)) (node (lf 778271) (lf 950367284923760682) (lf 778271) (lf 778271))) (node (node (lf 10035244958226898321416) (lf 3440975) (lf 846773497706807344) (lf 10035244958226898321416)) (node (lf 59926672416781) (lf 8264898033328603856920) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 116553870213172) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6125057697579801018376) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691175943) (lf 3383707) (lf 8560090981101837107236) (lf 3691175943)) (node (lf 7010555477762724118670) (lf 94566456066076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 1008922871206674496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15570960560) (lf 7231790286609372577804) (lf 15570960560) (lf 15570960560)))) (node (node (node (lf 10134560903) (lf 3178761) (lf 6272631653468280750094) (lf 10134560903)) (node (lf 417827) (lf 1008908577555300387) (lf 8560145030894435418160) (lf 417827)) (node (lf 12282306713) (lf 86869874835486) (lf 12282306713) (lf 12282306713)) (node (lf 9076798002143725928598) (lf 116009618112550) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 95117487743109) (lf 3244337) (lf 9002812830075578630164) (lf 95117487743109)) (node (lf 11879653541) (lf 774698309201002512) (lf 11879653541) (lf 11879653541)) (node (lf 69823350956079) (lf 8265042159511796252716) (lf 69823350956079) (lf 69823350956079)) (node (lf 942183) (lf 122607358541872) (lf 942183) (lf 942183))) (node (node (lf 97316510998665) (lf 3440987) (lf 882808891795603516) (lf 97316510998665)) (node (lf 6936768500368374268044) (lf 83571339853848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166948361) (lf 136347898544180) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1261056275853262856) (lf 1116999919636250640) (lf 8781587017975575740452) (lf 1261056275853262856)) (node (lf 35737416572945) (lf 102258876825628) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 1008919574685155406) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724904574675183108148) (lf 6125057699778824273932) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 155655) (lf 2039929) (lf 7010528436916257636364) (lf 155655)) (node (lf 3959676955) (lf 13087260700) (lf 8560136018197622521894) (lf 3959676955)) (node (lf 32439150206995) (lf 116556688949276) (lf 32439150206995) (lf 32439150206995)) (node (lf 15101206729) (lf 950340894631034892) (lf 15101206729) (lf 15101206729))) (node (node (lf 79791760605869320014209028) (lf 3375385) (lf 747685509006147604) (lf 79791760605869320014209028)) (node (lf 1026913085091496068) (lf 13087260736) (lf 1071960072790048828) (lf 1026913085091496068)) (node (lf 105016045559987) (lf 1008898681950601256) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 1004393987374891044) (lf 14564270233) (lf 14564270233))) (node (node (lf 113809185431687) (lf 3440955) (lf 882795697656070180) (lf 113809185431687)) (node (lf 90068884532267569981440010) (lf 954842291477413904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 105015844192430) (lf 8264979110216524578862) (lf 105015844192430) (lf 105015844192430)) (node (lf 7047258181) (lf 630578721870413832) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3195245) (lf 134151156957292) (lf 12013707411)) (node (lf 34637770743823) (lf 9150539907251877609496) (lf 34637770743823) (lf 34637770743823)) (node (lf 7969930299079227113608) (lf 1116992771602710582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 200118431989860) (lf 8560136001704948105224) (lf 200118431989860) (lf 200118431989860)))) (node (node (node (lf 1597587) (lf 16846250171) (lf 7010609501709550452748) (lf 1597587)) (node (lf 10551960965571011592206) (lf 107213926957100) (lf 801734199408476202) (lf 10551960965571011592206)) (node (lf 64325524299827) (lf 6862972508620426952734) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771141) (lf 1044957718492545036) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 6936714443421567451156) (lf 7379454317793297612932)) (node (lf 127005875364007) (lf 684626312492679184) (lf 127005875364007) (lf 127005875364007)) (node (lf 9224227824150620029082) (lf 8265096200508301541416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056403) (lf 950352991003951142) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574514024582) (lf 3178821) (lf 1098969579281874982) (lf 7600842271574514024582)) (node (lf 59926672416811) (lf 900803493189877784) (lf 59926672416811) (lf 59926672416811)) (node (lf 11953940559313576148996) (lf 1116988373556199470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 8781316786604770230280) (lf 7449944167) (lf 7449944167))) (node (node (lf 954846693886673028) (lf 3252619) (lf 765702103854563364) (lf 954846693886673028)) (node (lf 131404458762415) (lf 819747494782369820) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027366541) (lf 9150593969139103825978) (lf 14027366541) (lf 14027366541)) (node (lf 16040911023) (lf 720654015100207116) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 738678309348737038) (lf 10000375941)) (node (lf 123705863954585) (lf 878304194132918326) (lf 7010564485504485965872) (lf 123705863954585)) (node (lf 11437512784544503578646) (lf 9150404802561591132190) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777863) (lf 950349691261059092) (lf 1777863) (lf 1777863))) (node (node (lf 7453250302387237781643) (lf 3195179) (lf 8781415872393642328084) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 711647910256951312) (lf 57727112224777) (lf 57727112224777)) (node (lf 11658617006051033448476) (lf 8264961094718503436332) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1843297) (lf 122606955888682) (lf 1843297) (lf 1843297))) (node (node (lf 10035389090457605734408) (lf 3244369) (lf 1044931881311469616) (lf 10035389090457605734408)) (node (lf 59927477723149) (lf 8264916047727113371672) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512007) (lf 954873077803057204) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 6936714436824497684488) (lf 1908841) (lf 1908841))) (node (node (lf 12282175639) (lf 3506559) (lf 7231970443788607258660) (lf 12282175639)) (node (lf 8781505959783715618958) (lf 1008901980485435420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 123153758814272) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 747685508469276684) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 6494001589552452780046) (lf 11208351879)) (node (lf 1466531) (lf 1116994973108994106) (lf 882802291236175920) (lf 1466531)) (node (lf 12215189656) (lf 8265096195010743402526) (lf 12215189656) (lf 12215189656)) (node (lf 8120901717) (lf 116010289201200) (lf 8120901717) (lf 8120901717))) (node (node (lf 774698310208405636) (lf 3195187) (lf 7674701299961603538964) (lf 774698310208405636)) (node (lf 15637749925) (lf 9150368766067990708240) (lf 15637749925) (lf 15637749925)) (node (lf 69823216705591) (lf 927836089694666796) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 103361341448252) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559501) (lf 3375457) (lf 1098981673909780540) (lf 114910844559501)) (node (lf 846771849111306380) (lf 837753097870065688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99135164195684672269221896) (lf 9150422830154240180278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016073) (lf 6936741458422261956616) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805780631) (lf 107212584779800) (lf 6494019617145101828134) (lf 10805780631)) (node (lf 11215908654132681342992) (lf 102263037575196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513262256791027728) (lf 1117009264277127252) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712114405) (lf 6936714439023520940044) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1138821) (lf 16712130793) (lf 765688909715030028) (lf 1138821)) (node (lf 12550627475) (lf 1008895937332641822) (lf 855775195913764902) (lf 12550627475)) (node (lf 92487031319405306755432466) (lf 6862945487022662680606) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 696403) (lf 950350790235832332) (lf 696403) (lf 696403))) (node (node (lf 110511187370119) (lf 3490073) (lf 846764700808478740) (lf 110511187370119)) (node (lf 30239321546759) (lf 113262784921678) (lf 8560226103384309628990) (lf 30239321546759)) (node (lf 103916399648923) (lf 819747499614322728) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007709) (lf 1004399484933111844) (lf 1007709) (lf 1007709))) (node (node (lf 96217938911371) (lf 3244349) (lf 1071946882005975076) (lf 96217938911371)) (node (lf 129205167038635) (lf 9150485859658302554128) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356260913) (lf 927837185984954414) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 6936615357632695353352) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3342701) (lf 7010510435711887654948) (lf 1220629)) (node (lf 61027123585063) (lf 1116976278928293912) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443753096) (lf 1008908577555349562) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194860933164) (lf 7674701293364533772296) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 1409359877) (lf 2048188) (lf 8781496932788888633356) (lf 1409359877)) (node (lf 88521357615247) (lf 107213927465004) (lf 8560136020396645777450) (lf 88521357615247)) (node (lf 33538661720085) (lf 8264925058224903012382) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070630109332) (lf 122606285078542) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 1006739467) (lf 3227941) (lf 6272640663966070390804) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 711647907975233552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548349) (lf 1116985075021316136) (lf 1548349) (lf 1548349)) (node (lf 2056347) (lf 1004407181648838694) (lf 2056347) (lf 2056347))) (node (node (lf 44531361898509) (lf 3293509) (lf 855777398426681386) (lf 44531361898509)) (node (lf 33538124898317) (lf 83571339657240) (lf 33538124898317) (lf 33538124898317)) (node (lf 15369576645) (lf 100064014286900) (lf 15369576645) (lf 15369576645)) (node (lf 7449927751) (lf 801728703729385480) (lf 7449927751) (lf 7449927751))) (node (node (lf 116558434312324) (lf 3449251) (lf 6936768495413189017636) (lf 116558434312324)) (node (lf 131403384971431) (lf 954855485616750620) (lf 131403384971431) (lf 131403384971431)) (node (lf 13557596300) (lf 954873077803057216) (lf 13557596300) (lf 13557596300)) (node (lf 16040927409) (lf 6936615359831718608908) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 846764700405825550) (lf 13221666949)) (node (lf 123156108132504) (lf 1008913531129298998) (lf 7010609521500759752752) (lf 123156108132504)) (node (lf 12282388631) (lf 8264979101420431556638) (lf 12282388631) (lf 12282388631)) (node (lf 2023635) (lf 1004399483859370004) (lf 2023635) (lf 2023635))) (node (node (lf 24740957921293) (lf 3326251) (lf 7231916391796985692180) (lf 24740957921293)) (node (lf 11342766245) (lf 7379454313390888255504) (lf 11342766245) (lf 11342766245)) (node (lf 35738356244535) (lf 9150422824656682041388) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 950362887279837232) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 114908697059469) (lf 3424597) (lf 855781796473192498) (lf 114908697059469)) (node (lf 97318390292621) (lf 8264925054926368129048) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 1008919572671742004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 738665112927502344) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12282224791) (lf 10939293760) (lf 8781496945983028166692) (lf 12282224791)) (node (lf 35737416622125) (lf 4295393308) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405532684431) (lf 954873080621727816) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 846764700271607820) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 8781397854696597929998) (lf 7305658333200028598407)) (node (lf 55528894308389) (lf 102263037648954) (lf 9002857882564526833714) (lf 55528894308389)) (node (lf 136351657033880) (lf 1008893186406088734) (lf 136351657033880) (lf 136351657033880)) (node (lf 6510288921) (lf 116011094507580) (lf 6510288921) (lf 6510288921))) (node (node (lf 25840603766799) (lf 3326259) (lf 8560226080294565445652) (lf 25840603766799)) (node (lf 128104984289417) (lf 1116971880478572560) (lf 128104984289417) (lf 128104984289417)) (node (lf 34638307647519) (lf 9150593961442522431532) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 1071972722408276028) (lf 1876131) (lf 1876131))) (node (node (lf 114910844690577) (lf 3490145) (lf 104464342941758) (lf 114910844690577)) (node (lf 34637904994347) (lf 837753102030815256) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035271) (lf 1008906378532094006) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 8781415865796572561416) (lf 1925227) (lf 1925227))) (node (node (lf 10268876937) (lf 89620399243288) (lf 6567833615037838524454) (lf 10268876937)) (node (lf 11879702701) (lf 123151745286172) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 950349690455752712) (lf 14027448465) (lf 14027448465)) (node (lf 1117027414004498644) (lf 738667311950757900) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 1138823) (lf 1121531563521933528) (lf 6936768482219049484300) (lf 1138823)) (node (lf 10478020865789331144716) (lf 1116999920575774750) (lf 8781695105466144456742) (lf 10478020865789331144716)) (node (lf 133603213598867) (lf 774706000816341022) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 950356287794053132) (lf 1728659) (lf 1728659))) (node (node (lf 110510650499205) (lf 3440925) (lf 1044923084413141012) (lf 110510650499205)) (node (lf 88859811120685952419553314) (lf 116559172321364) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911276715) (lf 900812289283194920) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 950363985986175012) (lf 1007691) (lf 1007691))) (node (node (lf 113810124955783) (lf 3350935) (lf 801732003874881574) (lf 113810124955783)) (node (lf 8633913991695816810658) (lf 9150539902853831098384) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1441187619047702576) (lf 95665967857710) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 720657313366704136) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509573) (lf 3285391) (lf 8781397866791225835556) (lf 46731190509573)) (node (lf 97318524510375) (lf 86865713807388) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695947) (lf 9150485882748046737466) (lf 1695947) (lf 1695947)) (node (lf 69826438094895) (lf 9002866866674037407752) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 4630618117) (lf 8523735103) (lf 9002866868873060663308) (lf 4630618117)) (node (lf 105014166282383) (lf 116561319460916) (lf 8560145027595900534826) (lf 105014166282383)) (node (lf 11363464594523139899412) (lf 837756396002246686) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 974937) (lf 950356287928270862) (lf 974937) (lf 974937))) (node (node (lf 9597722763) (lf 3162407) (lf 7674593213570546450452) (lf 9597722763)) (node (lf 26940786663461) (lf 837748699420655632) (lf 26940786663461) (lf 26940786663461)) (node (lf 33539064504365) (lf 9150368781461153497132) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241820701) (lf 950357389318963242) (lf 6241820701) (lf 6241820701))) (node (node (lf 26939175837705) (lf 3457353) (lf 93469226663978) (lf 26939175837705)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 26941055082509) (lf 26941055082509)) (node (lf 15369674949) (lf 1116994970222805044) (lf 15369674949) (lf 15369674949)) (node (lf 15638257863) (lf 1044923083607834632) (lf 15638257863) (lf 15638257863))) (node (node (lf 3691192343) (lf 3187075) (lf 792723701618835492) (lf 3691192343)) (node (lf 105015105872015) (lf 94561490010140) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 954876376337989696) (lf 44535523106831) (lf 44535523106831)) (node (lf 15973810352) (lf 6124985642184786214924) (lf 15973810352) (lf 15973810352)))) (node (node (node (lf 1006706695) (lf 3326211) (lf 87970460565518) (lf 1006706695)) (node (lf 1335331) (lf 102265520652346) (lf 8781496952580097933360) (lf 1335331)) (node (lf 16577454263) (lf 927828389891932190) (lf 16577454263) (lf 16577454263)) (node (lf 1826967) (lf 90170691575844) (lf 1826967) (lf 1826967))) (node (node (lf 9887652997286160605188) (lf 3457327) (lf 9002803822876323872788) (lf 9887652997286160605188)) (node (lf 128104984289447) (lf 6420241635954756255760) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356211759) (lf 954857684640202796) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 950373882396278832) (lf 876645) (lf 876645))) (node (node (lf 97317584773263) (lf 3424599) (lf 97867273175090) (lf 97317584773263)) (node (lf 103915728511141) (lf 837753097467363352) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 1117009263874179124) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757233557544) (lf 6567788562548890320904) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1261021641035644936) (lf 1008885487810928656) (lf 9002866882067200196644) (lf 1261021641035644936)) (node (lf 35737416622097) (lf 837769590141796380) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 8265096221399022469198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305913909) (lf 1044923083876270092) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 40133852274697) (lf 3326223) (lf 7010555459613533536270) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 113262784528448) (lf 8560145037491505184828) (lf 88255274414891845003001860)) (node (lf 34638710399019) (lf 9150359772062875484200) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 122608298491966) (lf 15101272277) (lf 15101272277))) (node (node (lf 81604190059559036492267526) (lf 3506485) (lf 8781695095570539806740) (lf 81604190059559036492267526)) (node (lf 32438747504683) (lf 8264961079325340647440) (lf 32438747504683) (lf 32438747504683)) (node (lf 96114251527134608856891438) (lf 1008901980485484590) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1892515) (lf 720652915320127496) (lf 1892515) (lf 1892515))) (node (node (lf 7674638256168252850316) (lf 3228003) (lf 1071964474192019524) (lf 7674638256168252850316)) (node (lf 26941189316623) (lf 1116976278525181976) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 900819989488533558) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 8560081958509419560968) (lf 7449960491) (lf 7449960491))) (node (node (lf 14563942553) (lf 10939269148) (lf 792724801130463270) (lf 14563942553)) (node (lf 97318390276241) (lf 1008916274136809500) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085573265) (lf 950356287525617672) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800679) (lf 6494001588452941152268) (lf 8523800679) (lf 8523800679)))))) (node (node (node (node (node (lf 155653) (lf 16577880247) (lf 6494019602851450667020) (lf 155653)) (node (lf 1946378259) (lf 123158389325852) (lf 7010609516003201613862) (lf 1946378259)) (node (lf 1466419) (lf 113258154016796) (lf 1466419) (lf 1466419)) (node (lf 1843409) (lf 950373879711924232) (lf 1843409) (lf 1843409))) (node (node (lf 79791760605864921497911300) (lf 3522833) (lf 846754802519474190) (lf 79791760605864921497911300)) (node (lf 774711505958748292) (lf 136350381572160) (lf 936852083834486844) (lf 774711505958748292)) (node (lf 94905178124558541550665770) (lf 837761893560385576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711950553) (lf 134154579869812) (lf 16711950553) (lf 16711950553))) (node (node (lf 113809185431691) (lf 3506487) (lf 801730904363253796) (lf 113809185431691)) (node (lf 90068884532267570048622626) (lf 837748703984304144) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 105015911243935) (lf 9150404811357684154414) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876069) (lf 7010393326728413020168) (lf 1876069) (lf 1876069))) (node (node (lf 3422773267) (lf 3309929) (lf 1098992669026058320) (lf 3422773267)) (node (lf 34637770743847) (lf 9150512885654113337368) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107132035209) (lf 954863185017077814) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 7010609499510527197192) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1335435) (lf 2056427) (lf 9002803818478277361676) (lf 1335435)) (node (lf 10478164998020038557708) (lf 1008913530189774888) (lf 8560081977201117233194) (lf 10478164998020038557708)) (node (lf 8929061901273685835922) (lf 9150359766565317345310) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 950367282910494732) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 6198790635083801870468) (lf 3408159) (lf 6272631656766815633428) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 123158389571680) (lf 96218610196615) (lf 96218610196615)) (node (lf 138001260109995) (lf 92367432974376) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 116009483468836) (lf 2056415) (lf 2056415))) (node (node (lf 7600842263877932630150) (lf 3506497) (lf 1044926383753330726) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 756688302966538264) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 954858786970566702) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 7010429355525432049672) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3277173) (lf 7231889378995314442276) (lf 117108257235091)) (node (lf 97318524477583) (lf 86869874556956) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415749) (lf 8265096210403906191418) (lf 14027415749) (lf 14027415749)) (node (lf 16040943823) (lf 9002947931467330224136) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 10000343173) (lf 8120967233) (lf 720657313769357326) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 136350381572148) (lf 1044928579286925354) (lf 8191210140627843072142)) (node (lf 65425170161703) (lf 6863008537417445982238) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038938879508502) (lf 116009215361044) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 13624270987) (lf 3326247) (lf 7674611227969055965204) (lf 13624270987)) (node (lf 57727112241161) (lf 79173293146128) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738221912093) (lf 1116987273641361452) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 950373881993625642) (lf 1843423) (lf 1843423))) (node (node (lf 10035389073414974177288) (lf 3457359) (lf 855780696961564720) (lf 10035389073414974177288)) (node (lf 33538124849165) (lf 756688308737998872) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302198343) (lf 123151745286196) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 6272631650169745866760) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893331) (lf 3408255) (lf 801730900873592868) (lf 10268893331)) (node (lf 8781505959783715651750) (lf 95661001654300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 1117009263874179136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 8559955859918876213260) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 6936714440123032567822) (lf 11208302727)) (node (lf 1351843) (lf 1008908582051905594) (lf 855780693471903792) (lf 1351843)) (node (lf 16711606441) (lf 8265042151815214858270) (lf 16711606441) (lf 16711606441)) (node (lf 1777753) (lf 122606687879206) (lf 1777753) (lf 1777753))) (node (node (lf 9731940485) (lf 3260721) (lf 7010609506107596963860) (lf 9731940485)) (node (lf 97318121808009) (lf 6715398548333900709904) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956063) (lf 9150485875051465343020) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 1071972721602969648) (lf 942187) (lf 942187))) (node (node (lf 114908697043081) (lf 3490139) (lf 1044938478381236284) (lf 114908697043081)) (node (lf 846773498580123812) (lf 819738699360550936) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259970569) (lf 837769590544482358) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 747672312182259720) (lf 16712016101) (lf 16712016101))) (node (node (lf 1261056275853246472) (lf 89619862372368) (lf 1044925280752042020) (lf 1261056275853246472)) (node (lf 91880723694654925561987088) (lf 954865381221548060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750412305) (lf 1117005965742243918) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114419) (lf 6272631652368769122316) (lf 16712114419) (lf 16712114419))))) (node (node (node (node (lf 548875) (lf 8121131113) (lf 7231889365801174908940) (lf 548875)) (node (lf 10671579283) (lf 89620801388574) (lf 846767996659007526) (lf 10671579283)) (node (lf 92484965266054652776169490) (lf 1117015860944044060) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085524113) (lf 122606285062156) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 84122371432583) (lf 3408153) (lf 765699907515662356) (lf 84122371432583)) (node (lf 1026915284114751620) (lf 1008916280780783688) (lf 7674728344649111994430) (lf 1026915284114751620)) (node (lf 105016045559979) (lf 92367432876072) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711884953) (lf 950352990869733412) (lf 16711884953) (lf 16711884953))) (node (node (lf 96217938927759) (lf 3506491) (lf 936838893184614436) (lf 96217938927759)) (node (lf 102816082665643) (lf 1008885487811166224) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015844192414) (lf 9150422825756193669166) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258149) (lf 720654014831771656) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3244397) (lf 6272640672762163413028) (lf 12013723795)) (node (lf 61027123585067) (lf 954846692342661144) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560226109437932765320) (lf 900822184887844922) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639370194860933164) (lf 846751503984590856) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 7158066364012550996100) (lf 16846332093) (lf 7674692288364302270476) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 7010609518202224869418) (lf 10551960982613777399830)) (node (lf 29140480991253) (lf 783713200876404766) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 116007872856076) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379454317793767399558) (lf 3522847) (lf 7010501419716539875348) (lf 7379454317793767399558)) (node (lf 127005875298439) (lf 8264825971336519286800) (lf 127005875298439) (lf 127005875298439)) (node (lf 9224227824150619963546) (lf 954855488435683368) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728667) (lf 1004396186532397094) (lf 1728667) (lf 1728667))) (node (node (lf 1187857) (lf 3195205) (lf 792727003643379754) (lf 1187857)) (node (lf 33538124898341) (lf 954846689523630104) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 100059853537332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 738678308946083848) (lf 7986815079) (lf 7986815079))) (node (node (lf 116558434312338) (lf 3375481) (lf 8781415881189735350308) (lf 116558434312338)) (node (lf 131403519221903) (lf 837761893560287260) (lf 131403519221903) (lf 131403519221903)) (node (lf 13960298692) (lf 1008908579568877626) (lf 13960298692) (lf 13960298692)) (node (lf 16040714415) (lf 6051171644292049518604) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 765699907113009166) (lf 11074117765)) (node (lf 123705863954577) (lf 100066497396790) (lf 7674647272159237783600) (lf 123705863954577)) (node (lf 11437512784544503480342) (lf 819742002056183838) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023641) (lf 1004392886789505044) (lf 2023641) (lf 2023641))) (node (node (lf 1155085) (lf 3244331) (lf 6567833605142233874452) (lf 1155085)) (node (lf 57727649128457) (lf 8264852992934283558928) (lf 57727649128457) (lf 57727649128457)) (node (lf 12685107373) (lf 819749698637578284) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 1071972721200316458) (lf 6510288977) (lf 6510288977))) (node (node (lf 79724190736521) (lf 3293521) (lf 96767761547312) (lf 79724190736521)) (node (lf 90671650296583557193433100) (lf 9150359763266782461976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503843527) (lf 1008916274136809524) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738633) (lf 7010501413119470108680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10671546515) (lf 3539327) (lf 7674692301558441803812) (lf 10671546515)) (node (lf 8781505959233624260750) (lf 1116988373152940060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 136347898544192) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 765699906978791436) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 6936723447322287325198) (lf 13355835527)) (node (lf 1351717) (lf 1116999922454822970) (lf 8781587024572645507120) (lf 1351717)) (node (lf 16644489384) (lf 9150539910550412492830) (lf 16644489384) (lf 16644489384)) (node (lf 5973385241) (lf 122607358967856) (lf 5973385241) (lf 5973385241))) (node (node (lf 1171471) (lf 3227955) (lf 855765300309114900) (lf 1171471)) (node (lf 128104447385737) (lf 783705508455759888) (lf 128104447385737) (lf 128104447385737)) (node (lf 34638576082975) (lf 8265096202707324796972) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 116011094081596) (lf 1925349) (lf 1925349))) (node (node (lf 97317584773257) (lf 3408225) (lf 882809991307231294) (lf 97317584773257)) (node (lf 846773498580074636) (lf 7822257240352062128152) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99135754527527676485877768) (lf 837769594705231926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016041) (lf 7010528434717234380808) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268893321) (lf 1008895936929988632) (lf 6936741474914936373286) (lf 10268893321)) (node (lf 11215908654132681310224) (lf 109955995140124) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 1117015861346893920) (lf 14027448521) (lf 14027448521)) (node (lf 16712114389) (lf 7010501415318493364236) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1204357) (lf 16712114409) (lf 8781415867995595816972) (lf 1204357)) (node (lf 12550627467) (lf 1008913529518686238) (lf 8560172046994641551398) (lf 12550627467)) (node (lf 92487031319406406267060242) (lf 756691603112132638) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1745107) (lf 1004393985764278284) (lf 1745107) (lf 1745107))) (node (node (lf 110512261111943) (lf 3522841) (lf 855771900063236116) (lf 110512261111943)) (node (lf 56628540153895) (lf 1008922875703066708) (lf 1044939574403203134) (lf 56628540153895)) (node (lf 138001394393267) (lf 837761893963087912) (lf 138001394393267) (lf 138001394393267)) (node (lf 761883) (lf 950357388916310052) (lf 761883) (lf 761883))) (node (node (lf 113810124955787) (lf 3277117) (lf 1098968479770247204) (lf 113810124955787)) (node (lf 102816082649227) (lf 900799098767605776) (lf 102816082649227) (lf 102816082649227)) (node (lf 4362592317) (lf 954858784151830574) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 7010402333927667777544) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004497941) (lf 3162479) (lf 7674593222366639472676) (lf 29139004497941)) (node (lf 61026049777679) (lf 756691601501437980) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 1116994970222854202) (lf 1663051) (lf 1663051)) (node (lf 200118431940652) (lf 8560145008904202862600) (lf 200118431940652) (lf 200118431940652)))) (node (node (node (lf 2483101701) (lf 16779215036) (lf 7231979437793722482700) (lf 2483101701)) (node (lf 105014166282395) (lf 107214866432052) (lf 846770195682263082) (lf 105014166282395)) (node (lf 64325524299813) (lf 9150368773764572102686) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098995421161226388) (lf 1004392886386851854) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 2885787659) (lf 3260709) (lf 6494001592850987663380) (lf 2885787659)) (node (lf 8486322021408760414342) (lf 756683904920027152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222026805) (lf 783720896652492844) (lf 35738222026805) (lf 35738222026805)) (node (lf 1126021966727823514) (lf 1044957720237375526) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 26939175854089) (lf 3342661) (lf 882798996190953514) (lf 26939175854089)) (node (lf 59927477723179) (lf 6346391613663047041048) (lf 59927477723179) (lf 59927477723179)) (node (lf 13490495621) (lf 102258876825652) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 846764700003172360) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 3473785) (lf 7010555471708161441828) (lf 1237015)) (node (lf 105015105904783) (lf 1008898681950502940) (lf 105015105904783) (lf 105015105904783)) (node (lf 13960249484) (lf 1008916274136809536) (lf 13960249484) (lf 13960249484)) (node (lf 16040730801) (lf 639588120148426764) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 855771899660582926) (lf 13221798021)) (node (lf 123156108132496) (lf 1116992774085738550) (lf 7231970450385677025328) (lf 123156108132496)) (node (lf 16577388723) (lf 9150422816960100646942) (lf 16577388723) (lf 16577388723)) (node (lf 1728663) (lf 950357387842568212) (lf 1728663) (lf 1728663))) (node (node (lf 9887580933094851559428) (lf 3391789) (lf 7674638249566820237332) (lf 9887580933094851559428)) (node (lf 92919941079177) (lf 7600815242275805528080) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356244527) (lf 837764097147093036) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709957996704) (lf 1004406082808283184) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 88520417992841) (lf 3490133) (lf 882803394237464626) (lf 88520417992841)) (node (lf 103915460059301) (lf 9150368770466037219352) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646665) (lf 1117005965339246644) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 8781388844198808289288) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282159239) (lf 878304191582781456) (lf 9002857874867945439268) (lf 12282159239)) (node (lf 26941189365777) (lf 123151745187868) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125297862) (lf 9150593976835685220424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224480056519836713138) (lf 855771899526365196) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1122313) (lf 3162383) (lf 6936741461720796839950) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 107214866989114) (lf 7231979458684443410482) (lf 88253503491431971867082756)) (node (lf 16644374680) (lf 1116979577463177246) (lf 16644374680) (lf 16644374680)) (node (lf 8120901705) (lf 122608164274236) (lf 8120901705) (lf 8120901705))) (node (node (lf 43432789811215) (lf 3375413) (lf 936830093601931284) (lf 43432789811215)) (node (lf 15637749897) (lf 79173293342736) (lf 15637749897) (lf 15637749897)) (node (lf 69823216672815) (lf 1008900882987483180) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 1071979319478042684) (lf 1925351) (lf 1925351))) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 1071961175657136190) (lf 6493974569610265067656)) (node (lf 26941189349391) (lf 900803493190172696) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 1116992771199598646) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 6936768480020026228744) (lf 7449976939) (lf 7449976939))) (node (node (lf 14563877013) (lf 107212585287704) (lf 6936768496512700645414) (lf 14563877013)) (node (lf 97318524493969) (lf 136347495432220) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027448521) (lf 1004392885984198664) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 8781388846397831544844) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204359) (lf 2056315) (lf 7010555458514021908492) (lf 1204359)) (node (lf 10478164980977407000588) (lf 89620801896478) (lf 6567833617236861780010) (lf 10478164980977407000588)) (node (lf 837769598262853778) (lf 774706001621647390) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 1004399483322499084) (lf 1744981) (lf 1744981))) (node (node (lf 110511187370117) (lf 3473693) (lf 87970863218708) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 116561319805012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911276699) (lf 927833887450071080) (lf 105015911276699) (lf 105015911276699)) (node (lf 614427) (lf 1004407181514620964) (lf 614427) (lf 614427))) (node (node (lf 113811198697607) (lf 3375425) (lf 846768000148668454) (lf 113811198697607)) (node (lf 8633859947400709554314) (lf 954842294296150032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 565315) (lf 900815591442022446) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 6051198663690790535176) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 3342703) (lf 6494019616045590200356) (lf 46732801187861)) (node (lf 105015240155307) (lf 900806791724777500) (lf 105015240155307) (lf 105015240155307)) (node (lf 1925323) (lf 900822188511789114) (lf 1925323) (lf 1925323)) (node (lf 13503584176538450182190) (lf 7674728314962298044424) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 882782500026875916) (lf 2483200005)) (node (lf 105014032031887) (lf 123151745187875) (lf 855777394937020458) (lf 105014032031887)) (node (lf 11363716799950764785684) (lf 86865713987614) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729111) (lf 1004399483456716814) (lf 729111) (lf 729111))) (node (node (lf 10403029131) (lf 3211559) (lf 747678909252026388) (lf 10403029131)) (node (lf 22542605918217) (lf 79169132396560) (lf 22542605918217) (lf 22542605918217)) (node (lf 33539064504349) (lf 783720901618548780) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 950362886877184042) (lf 794719) (lf 794719))) (node (node (lf 44531361882121) (lf 3342667) (lf 1071950180540858410) (lf 44531361882121)) (node (lf 59926672416805) (lf 9150296712871999160344) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295801989) (lf 102263037575220) (lf 14295801989) (lf 14295801989)) (node (lf 15638257831) (lf 87970057912328) (lf 15638257831) (lf 15638257831))) (node (node (lf 3691175955) (lf 3219847) (lf 9002803831672416895012) (lf 3691175955)) (node (lf 131404458746023) (lf 94562295316508) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806735) (lf 1008919572671742016) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857454665904) (lf 6272559594774731063308) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 1071944681774759950) (lf 2617319431)) (node (lf 303139) (lf 107214866481210) (lf 9002857881465015205936) (lf 303139)) (node (lf 12282290327) (lf 954849988058808350) (lf 12282290327) (lf 12282290327)) (node (lf 2023623) (lf 116009483894820) (lf 2023623) (lf 2023623))) (node (node (lf 95117487743115) (lf 3506479) (lf 6936777493816350752788) (lf 95117487743115)) (node (lf 11342766217) (lf 774698305040252944) (lf 11342766217) (lf 11342766217)) (node (lf 35738356211743) (lf 1008900880973955116) (lf 35738356211743) (lf 35738356211743)) (node (lf 942181) (lf 1044951123838697520) (lf 942181) (lf 942181))) (node (node (lf 114909770817679) (lf 3473751) (lf 1071954578587369522) (lf 114909770817679)) (node (lf 97318390243469) (lf 83567179104280) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852101) (lf 116556688949300) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016103) (lf 6936723444023752441864) (lf 16712016103) (lf 16712016103))) (node (node (lf 10330573011789929414664) (lf 1008895936393117712) (lf 8781532974780047196196) (lf 10330573011789929414664)) (node (lf 35737416605737) (lf 100059853537308) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092016033906830) (lf 9150539936938691559502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 64328208916533) (lf 87970326347788) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 40134926016521) (lf 3375377) (lf 7010609502809062080526) (lf 40134926016521)) (node (lf 88255274414894044026257412) (lf 116559171977280) (lf 855787290541670460) (lf 88255274414894044026257412)) (node (lf 67624193466427) (lf 774711503340535848) (lf 67624193466427) (lf 67624193466427)) (node (lf 14564368585) (lf 127557510103144) (lf 14564368585) (lf 14564368585))) (node (node (lf 81605370651179753903570950) (lf 3522869) (lf 1071938082557493268) (lf 81605370651179753903570950)) (node (lf 58827026571307) (lf 819734305474789392) (lf 58827026571307) (lf 58827026571307)) (node (lf 96114251527134608856825886) (lf 95665967759406) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1990891) (lf 6051162634893771505672) (lf 1990891) (lf 1990891))) (node (node (lf 7674638256168252850312) (lf 3309923) (lf 1098986071956291652) (lf 7674638256168252850312)) (node (lf 61026184060967) (lf 83571339952152) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502109321) (lf 8265069186607118663734) (lf 119310502109321) (lf 119310502109321)) (node (lf 7181262891) (lf 792708308456046600) (lf 7181262891) (lf 7181262891))) (node (node (lf 14563877001) (lf 13086752796) (lf 8781442903887011250214) (lf 14563877001)) (node (lf 11879686313) (lf 1117002666804314140) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1004399483054063624) (lf 14027448465) (lf 14027448465)) (node (lf 8523800631) (lf 6567788564747913576460) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 548869) (lf 16577781943) (lf 6567806579146423091212) (lf 548869)) (node (lf 1946378251) (lf 136352529055772) (lf 7231970444888118886438) (lf 1946378251)) (node (lf 32439284441139) (lf 1008922871206674460) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101206673) (lf 1004417075240370184) (lf 15101206673) (lf 15101206673))) (node (node (lf 79791760605869319544422404) (lf 3277077) (lf 8781496933888400261134) (lf 79791760605869319544422404)) (node (lf 1026915284316102818) (lf 136352529055808) (lf 1044938474891575356) (lf 1026915284316102818)) (node (lf 94905178124558541550665754) (lf 92363272126504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 134155385176180) (lf 15101272217) (lf 15101272217))) (node (node (lf 87420906365063) (lf 3359035) (lf 846766900637040676) (lf 87420906365063)) (node (lf 90068884478223274941366282) (lf 900799095143661584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015642808479) (lf 819750798149206062) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315726437) (lf 7674476113383164837896) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 3342697) (lf 127554087125096) (lf 10134659219)) (node (lf 25841409253391) (lf 927825094578389016) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 9150593966940080570422) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 7231970428395444469768) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1597579) (lf 2056379) (lf 7010564465713276665868) (lf 1597579)) (node (lf 1302559) (lf 92369916510248) (lf 792727000153718826) (lf 1302559)) (node (lf 33538661834789) (lf 774706005782396958) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974708232082422267924) (lf 1004410478438940684) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 6493992585651732906004) (lf 7379382255801213173892)) (node (lf 100616656707719) (lf 136350381621368) (lf 100616656707719) (lf 100616656707719)) (node (lf 7010609527555859234970) (lf 900812292907139112) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826971) (lf 122606553235492) (lf 1826971) (lf 1826971))) (node (node (lf 7600842271574581174410) (lf 3522881) (lf 91270203408422) (lf 7600842271574581174410)) (node (lf 33538393350187) (lf 837753097467166744) (lf 33538393350187) (lf 33538393350187)) (node (lf 1613893) (lf 9150593962542034059310) (lf 1613893) (lf 1613893)) (node (lf 1099005867796758692) (lf 7674512142180183867400) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 117108257235077) (lf 3309941) (lf 7674611236765148987428) (lf 117108257235077)) (node (lf 131403519221927) (lf 783718697226534940) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415693) (lf 9150539925943575281722) (lf 14027415693) (lf 14027415693)) (node (lf 16040943791) (lf 8781695088973470040072) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11074084997) (lf 211114689232960) (lf 6124985643284297842702) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 10939777076) (lf 1071950177185398826) (lf 8191210140077751713934)) (node (lf 11437260579116744491030) (lf 819741997895434270) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777875) (lf 87970863112212) (lf 1777875) (lf 1777875))) (node (node (lf 11476885643) (lf 3457321) (lf 8560054943508725055508) (lf 11476885643)) (node (lf 26940786647049) (lf 6420178585559972954128) (lf 26940786647049) (lf 26940786647049)) (node (lf 33538661785629) (lf 94566456131628) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 1044951123436044330) (lf 1827023) (lf 1827023))) (node (node (lf 10035389090457605750796) (lf 3490127) (lf 882802294725836848) (lf 10035389090457605750796)) (node (lf 59927477723173) (lf 774702703086764056) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893181639) (lf 136347495432244) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 6493992579054663139336) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671562903) (lf 3441023) (lf 9002812838871671652388) (lf 10671562903)) (node (lf 8781442908838841073806) (lf 837765192095219740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 116556688949312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 666609717912698892) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 8560027918612425900046) (lf 13355786375)) (node (lf 1368227) (lf 1008908577555374138) (lf 8781505959779352690736) (lf 1368227)) (node (lf 16711606425) (lf 9150485867354883948574) (lf 16711606425) (lf 16711606425)) (node (lf 6510288981) (lf 116009886548010) (lf 6510288981) (lf 6510288981))) (node (node (lf 11611021453) (lf 3326257) (lf 846758101054357524) (lf 11611021453)) (node (lf 128104984289445) (lf 783705504295010320) (lf 128104984289445) (lf 128104984289445)) (node (lf 34638576148527) (lf 900814491930394668) (lf 34638576148527) (lf 34638576148527)) (node (lf 942147) (lf 1098994319367241776) (lf 942147) (lf 942147))) (node (node (lf 97317584773261) (lf 3539291) (lf 103364831313980) (lf 97317584773261)) (node (lf 792728653582860428) (lf 8264961083723387158552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874249) (lf 7822257256844736544822) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 8781397851398063046664) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268893333) (lf 878304192119652376) (lf 8781695104366632828964) (lf 10268893333)) (node (lf 11215908654132681343016) (lf 1008908577555300380) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53331750363153) (lf 9150593983432754987092) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641320661) (lf 6493992581253686394892) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13872496543863466164312) (lf 7674611223571009454092) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 107212987432990) (lf 8781496947082539794470) (lf 10671579275)) (node (lf 92487031319406406334308386) (lf 123153758814236) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027399313) (lf 950349690724188172) (lf 14027399313) (lf 14027399313))) (node (node (lf 92918464454791) (lf 3424537) (lf 792721505279934484) (lf 92918464454791)) (node (lf 1368103) (lf 1117002671837872200) (lf 8560172060188781084734) (lf 1368103)) (node (lf 105016045559963) (lf 819747495453573160) (lf 105016045559963) (lf 105016045559963)) (node (lf 778333) (lf 1004396186398179364) (lf 778333) (lf 778333))) (node (node (lf 113810124972175) (lf 3522875) (lf 1044925284241702948) (lf 113810124972175)) (node (lf 129204361732267) (lf 1116971880478670864) (lf 129204361732267) (lf 129204361732267)) (node (lf 105015844126878) (lf 837765196658720814) (lf 105015844126878) (lf 105015844126878)) (node (lf 7852630117) (lf 6272532570977943535624) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 3260781) (lf 6494001601647080685604) (lf 12013756563)) (node (lf 61026049810447) (lf 9150593950447406153752) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 927843783054721082) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194860933164) (lf 8781496930589865377800) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 1089541) (lf 2048244) (lf 8560136003903971360780) (lf 1089541)) (node (lf 10551960982613777399822) (lf 1008913530458210348) (lf 7231970447087142141994) (lf 10551960982613777399822)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098997070630109380) (lf 122604942622732) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 7379454317793767399556) (lf 3178789) (lf 738671709997269012) (lf 7379454317793767399556)) (node (lf 6715398561535624495238) (lf 9150269686876188377104) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9224218816401005428890) (lf 9150593959243499175976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 950356289538883622) (lf 2056395) (lf 2056395))) (node (node (lf 9346855575561) (lf 3227973) (lf 801734202898137130) (lf 9346855575561)) (node (lf 24741897609229) (lf 1008889885857382424) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940565910645915652) (lf 1008906378532012084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 765699906710355976) (lf 7047274535) (lf 7047274535))) (node (node (lf 954846693886673028) (lf 3408249) (lf 9002776810074652622884) (lf 954846693886673028)) (node (lf 105015105904807) (lf 92363272028188) (lf 105015105904807) (lf 105015105904807)) (node (lf 114362766885004) (lf 1116994970625966138) (lf 114362766885004) (lf 114362766885004)) (node (lf 1076488969238724782) (lf 6272532573176966791180) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 792721504877281294) (lf 13221601413)) (node (lf 123705863905425) (lf 107214598045750) (lf 801737497943359536) (lf 123705863905425)) (node (lf 12819292339) (lf 837756396404949022) (lf 12819292339) (lf 12819292339)) (node (lf 1777815) (lf 950352989795991572) (lf 1777815) (lf 1777815))) (node (node (lf 15944059559947) (lf 3260715) (lf 6936768486617095995412) (lf 15944059559947)) (node (lf 10920940892388331929608) (lf 711647914417700880) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12685099180) (lf 837764092986343468) (lf 12685099180) (lf 12685099180)) (node (lf 12986944728738600517712) (lf 1098994318964588586) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 88520417992845) (lf 3375445) (lf 1098975076840013872) (lf 88520417992845)) (node (lf 97318390292645) (lf 774702707247513624) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165191) (lf 1117002666804314164) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 7674584199774221926408) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159251) (lf 3244417) (lf 8560136017098110894116) (lf 12282159251)) (node (lf 1450033) (lf 95665967710236) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8265096218100487585864) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846348531) (lf 792721504743063564) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 11208417415) (lf 3260685) (lf 8560036925811680657422) (lf 11208417415)) (node (lf 29140078370853) (lf 102263037575203) (lf 1044931877821808688) (lf 29140078370853)) (node (lf 16644489368) (lf 954849990877544478) (lf 16644489368) (lf 16644489368)) (node (lf 6510288969) (lf 116010423418930) (lf 6510288969) (lf 6510288969))) (node (node (lf 43431850270731) (lf 3277107) (lf 9002866873271107174420) (lf 43431850270731)) (node (lf 11879653513) (lf 79169132593168) (lf 11879653513) (lf 11879653513)) (node (lf 69823216705583) (lf 9150539918246993887276) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990885) (lf 103361341546556) (lf 1990885) (lf 1990885))) (node (node (lf 114909770817673) (lf 3440993) (lf 936853186835775550) (lf 114909770817673)) (node (lf 1433647) (lf 8264979098121896673304) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 900819985864589366) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 7674611221371986198536) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520954912905) (lf 1008913529116033048) (lf 7010528451209908797478) (lf 88520954912905)) (node (lf 11215908654132547092496) (lf 113254932676636) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206735) (lf 950336496316022792) (lf 15101206735) (lf 15101206735)) (node (lf 136905641205973) (lf 7674584201973245181964) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1335429) (lf 16712114393) (lf 9002776796880513089548) (lf 1335429)) (node (lf 837756402512576650) (lf 1116979577059827742) (lf 8781532975879558823974) (lf 837756402512576650)) (node (lf 102816619585683) (lf 8264898036627138740254) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 950352989259120652) (lf 1728707) (lf 1728707))) (node (node (lf 84122371432581) (lf 3375389) (lf 882793497827508244) (lf 84122371432581)) (node (lf 56628540203047) (lf 1008922877850550356) (lf 56628540203047) (lf 56628540203047)) (node (lf 103916399583387) (lf 8264979106917989695528) (lf 103916399583387) (lf 103916399583387)) (node (lf 680011) (lf 950362886474530852) (lf 680011) (lf 680011))) (node (node (lf 113811198697611) (lf 3162431) (lf 765703206855852070) (lf 113811198697611)) (node (lf 129205167055019) (lf 9150512881256066826256) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362592305) (lf 1008901980485582894) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517))) (node (node (lf 46731190542357) (lf 3211631) (lf 8560036937906308562980) (lf 46731190542357)) (node (lf 61027123585039) (lf 783713199668314140) (lf 61027123585039) (lf 61027123585039)) (node (lf 7181295691) (lf 102263037624378) (lf 7181295691) (lf 7181295691)) (node (lf 1957999) (lf 855758703239348232) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630585349) (lf 1999036) (lf 8560145011103226118156) (lf 4630585349)) (node (lf 88521357582479) (lf 10939269172) (lf 8781496949281563050026) (lf 88521357582479)) (node (lf 64325524299797) (lf 783713205037154334) (lf 64325524299797) (lf 64325524299797)) (node (lf 778329) (lf 950352989393338382) (lf 778329) (lf 778329))) (node (node (lf 5033271307) (lf 3309861) (lf 6567788569145960087572) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 783705503086903312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738222026797) (lf 783720897457799212) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321749) (lf 950356289807319082) (lf 6510321749) (lf 6510321749))) (node (node (lf 44531361898505) (lf 3408201) (lf 936842191719497770) (lf 44531361898505)) (node (lf 59926403964941) (lf 711652307498156056) (lf 59926403964941) (lf 59926403964941)) (node (lf 125908377215173) (lf 954865381221548084) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 855771899257929736) (lf 16040927463) (lf 16040927463))) (node (node (lf 1677910035) (lf 3506553) (lf 7674638258362913259556) (lf 1677910035)) (node (lf 131404458746027) (lf 1116985074618007580) (lf 131404458746027) (lf 131404458746027)) (node (lf 1695823) (lf 1117002666804314176) (lf 1695823) (lf 1695823)) (node (lf 15638077617) (lf 720657313635139596) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 882793497424855054) (lf 7231862348606289805445)) (node (lf 1008894837821472912) (lf 100066497904694) (lf 8560136023695180660784) (lf 1008894837821472912)) (node (lf 12819292327) (lf 837756400565698590) (lf 12819292327) (lf 12819292327)) (node (lf 1827015) (lf 950362885400789012) (lf 1827015) (lf 1827015))) (node (node (lf 9887652990688889487364) (lf 3359023) (lf 8560081965106489327636) (lf 9887652990688889487364)) (node (lf 11879653543) (lf 8264898028930557345808) (lf 11879653543) (lf 11879653543)) (node (lf 35738356244511) (lf 900814488306450476) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976446263456) (lf 950363986791481392) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 97316511015049) (lf 3539285) (lf 936846589766008882) (lf 97316511015049)) (node (lf 95119232770189) (lf 783709906502271000) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 113258154016820) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 6272640657369000624136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6715326495144419672198) (lf 89619861864464) (lf 8560145024297365651492) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 136347495333916) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191291231262545068174) (lf 1008916276150272072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 882793497290637324) (lf 2007157) (lf 2007157)))) (node (node (node (lf 22541666164743) (lf 3211535) (lf 7674611224670521081870) (lf 22541666164743)) (node (lf 88255274414894044227608610) (lf 109962102112320) (lf 8560145031993947045938) (lf 88255274414894044227608610)) (node (lf 1531963) (lf 774711499179786280) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 104464342736958) (lf 5973286937) (lf 5973286937))) (node (node (lf 43433863553039) (lf 3391797) (lf 8781587009179482718228) (lf 43433863553039)) (node (lf 8560081976655523119240) (lf 6863008529720864587792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216672799) (lf 1116987274044571692) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 130856849883244) (lf 1990887) (lf 1990887))) (node (node (lf 7674566190327676371080) (lf 3539297) (lf 1098982773421408318) (lf 7674566190327676371080)) (node (lf 61026184060971) (lf 954846689523925016) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 100064014368822) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 7010555456314998652936) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805780617) (lf 13086654492) (lf 7010555472807673069606) (lf 10805780617)) (node (lf 11879702697) (lf 8456241180) (lf 11879702697) (lf 11879702697)) (node (lf 114912858284177) (lf 1004393985495842824) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523817079) (lf 9002749775282748817420) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1335431) (lf 8523833451) (lf 7231916387398939181068) (lf 1335431)) (node (lf 10478164998020038606868) (lf 107212987940894) (lf 6936768498711723900970) (lf 10478164998020038606868)) (node (lf 1089973376620322978) (lf 7379472335485979164702) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 1004406080392364044) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001391241) (lf 3490077) (lf 1071944682177413140) (lf 92919001391241)) (node (lf 88859811120682653817520134) (lf 1117015863829921888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911211163) (lf 954855485616947240) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 950373881590972452) (lf 1007643) (lf 1007643))) (node (node (lf 113811198828687) (lf 3408193) (lf 855775199403425830) (lf 113811198828687)) (node (lf 8633913990596238000266) (lf 9150593946049359642640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 614467) (lf 927837189206294574) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 6124985639985762959368) (lf 15638241445) (lf 15638241445))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 6567806592340562624548) (lf 83417800140907063963435012)) (node (lf 97318524510351) (lf 954849988058529820) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663115) (lf 8265069188806141919290) (lf 1663115) (lf 1663115)) (node (lf 13503516619794991923246) (lf 8560226073697495678984) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 4630683653) (lf 8523817057) (lf 936825695555420172) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 123156241842228) (lf 882798992701292586) (lf 8191075032088930599054)) (node (lf 11363716799950764670996) (lf 1008893184392462366) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 679959) (lf 1004407180038225934) (lf 679959) (lf 679959))) (node (node (lf 11476770955) (lf 3227943) (lf 8781397857995132813332) (lf 11476770955)) (node (lf 57727112241189) (lf 900799095143366672) (lf 57727112241189) (lf 57727112241189)) (node (lf 33539064438813) (lf 94562295382060) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 950363986388828202) (lf 778319) (lf 778319))) (node (node (lf 44533509398541) (lf 3359055) (lf 1098971778305130538) (lf 44533509398541)) (node (lf 33538393350157) (lf 711652312464211992) (lf 33538393350157) (lf 33538393350157)) (node (lf 15369543813) (lf 109955995140148) (lf 15369543813) (lf 15369543813)) (node (lf 16577847527) (lf 1071944681372106760) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080563207) (lf 3416479) (lf 6936777502612443775012) (lf 2080563207)) (node (lf 131403384938639) (lf 1008900880973791260) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 1117005965339246656) (lf 61028197556239) (lf 61028197556239)) (node (lf 15973613744) (lf 6493920523659648335884) (lf 15973613744) (lf 15973613744)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 1098966279539032078) (lf 2617368583)) (node (lf 319523) (lf 900827140340645946) (lf 7231979457584931782704) (lf 319523)) (node (lf 16577388711) (lf 1008893184392560670) (lf 16577388711) (lf 16577388711)) (node (lf 1630359) (lf 90170691674148) (lf 1630359) (lf 1630359))) (node (node (lf 9731940491) (lf 3178801) (lf 7010564470111323176980) (lf 9731940491)) (node (lf 15637749927) (lf 8264916043329066860560) (lf 15637749927) (lf 15637749927)) (node (lf 69823350956087) (lf 1116987273641459756) (lf 69823350956087) (lf 69823350956087)) (node (lf 827459) (lf 1044957720908464176) (lf 827459) (lf 827459))) (node (node (lf 114910844559503) (lf 3539287) (lf 1098976176351641650) (lf 114910844559503)) (node (lf 103915728511117) (lf 1008889885857579032) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 1117015860944044084) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 7010510420318724866056) (lf 15638257865) (lf 15638257865))) (node (node (lf 1261056275853262868) (lf 1008885487811190800) (lf 8560226089090658467876) (lf 1261056275853262868)) (node (lf 26941055115281) (lf 1008906378532012060) (lf 26941055115281) (lf 26941055115281)) (node (lf 1712209) (lf 954876379156611150) (lf 1712209) (lf 1712209)) (node (lf 13724918087124272316468) (lf 1071944681640542220) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 40134926082057) (lf 3408145) (lf 7231970431693979353102) (lf 40134926082057)) (node (lf 95119098552453) (lf 116561319460928) (lf 8781505966376422457404) (lf 95119098552453)) (node (lf 33539064487979) (lf 783718698434543656) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 14161281132) (lf 16711885013) (lf 16711885013))) (node (node (lf 81605370723237347941498886) (lf 3359031) (lf 747687708834709540) (lf 81605370723237347941498886)) (node (lf 32438747488267) (lf 837748699823554576) (lf 32438747488267) (lf 32438747488267)) (node (lf 96114251527134608588390430) (lf 6863008546213539004462) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1925283) (lf 6272523563778688778248) (lf 1925283) (lf 1925283))) (node (node (lf 7674638256168252833928) (lf 3178857) (lf 1044949473497514064) (lf 7674638256168252833928)) (node (lf 34637904994319) (lf 8265042148516679974936) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595131529) (lf 927841587252805686) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 7010564463514253410312) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969714099905612644488) (lf 116559171977244) (lf 9002803832771928522790) (lf 7969714099905612644488)) (node (lf 11879686289) (lf 109959619084316) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 846751502306869256) (lf 15101206729) (lf 15101206729)) (node (lf 16712130803) (lf 6936723446222775697420) (lf 16712130803) (lf 16712130803)))))))
set_option maxRecDepth 524288 in
private def p40883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c13a93b9916226f447083e6a7634c2c7a7818b1e4e00f446488bb1ec23de412e86db0dc20a74004805f1e2e4ec423b93b51ede126c2488f931f124bec19c851304f64ede45989ab122613229dac25d064a0c0a9d8c02304d63e843b9877727624ece1908f6ea7631ddc3ba8f6f07723e8a9d7d30b1e9e097422084511ec20aec14d53ad803a10729d5c71d08da11d4229845503ea4ea697386630e761dc29d3c67d0cc54e9602993a38c5a06c29d0d30b1e9e4e7e3898fa0a73b26249858f4f1f421ddc389878ca7374ae47d0539980e20ad29cbc45104ce1f344088421003a063415a93958e8e198a4d4c26726163d3c7c492fb084e10d47c08fa508a21f3494c485d90ba26a2006c307001a1ba29c9c9ab13054e4610a821300594e3e23b84cea71b098445d88c9053a0024183538b919a214c97f5389904e12ba9c3c77b1f45212e425800ea70b0e041f353498f9a3e92985d34926154e0e12f836f05360a74221805f1f260ed478b484d91d221344d087e2a7031e1435a537f935626329bec04d051b0994146533d8a3a1c5430f852ea53b099494e530ba67a4c2a44ac9bb11d121864308894a6f71abc2d849a790b2269a9bcc8ed135623329bbc3bd1f254dae9a38474a6174c2c9b58836a6eb01b4331537380e2198a498c51d0a5e1f8c4989371933626929b7c78d07ce4db69b2898aa6d74d4c2da828584ca01341b08284a6d31ddc13080b526714d9e03582b2a6cb26f44705363855e0ac400d86f506414c2e985936106ae1c8c132934b05154d86391935f84ca0a1a985c72304ca0a1c391930b04ca4d7c1b4804d05154d7e7b78fa10eee4d7c130836126a63c1c7ce80b50e224ce29afcf6f26163de497a837526be01ac78b535f9ede4c2c7bc826506de4bd41bb82b30e863e8a9aec01d03614c36132930ca6734ce4183535b8aaa15029acc79526af21744c95355937622ea99ec26506464cf4142535384ca0154392828aa6a301342da534f91762134995534d853a017c78b534b80aa16d2429c853117d4d2698582eb0f854d1e0f88f388ba7148c03685d30e82154a987d30f1edd4d163bb8304a6870f9c9a0c8bb1376237a99fc0230622108a99ec04d1e0e4c2c7bc83431f414cee13287230f9a0a3400a8420a6732324426898925714c7e18287771f414c2e985931ea66f26f4465532585a209941cd933705121bac3769324a66f004400982b30dea0c723f0c7e111d226ec4d0533583061032984c38526123dba42ac85511dd4c261b7839307224c22435d33310d5222629080550e4a150242cc85911114cce4dd88c8a66322f44de88eaa64b0acc00d831ca61709941ad835d069e3e847c48f071ede4c949858f9d0e4a0b8c145532f8b3e16c2996c99110e325a4438532b93121e4a994c86d264f26ac497530b86ba3c1c01d8fa10e2214741ad8f89069e3dbc99280b50eee0984191826505c60a2c37787231f4a1e4c4c4898d109a214c464892f061214bc23b847f0c3e3e049858f26a64b02d43bb82610646099400a802f00aa01447ce8f270a3a1c4410c80d910d621b44268853119224bc184852f08ee11fc30f8f811f4a4c863e68422a63f0b8c132931b1f3a4c7c9908286a6470e7418c532180a23c9c0268f07005e0054009851d04ca1bb437787050e3e1c8c7cf8fa11f4a187c297892b125e213442988bb12f226349908f6f0eee0cdc3c95321863a0dbc1d0839f07363e8c78b8f610eea1cac02f825f0dd20a843e3844108423e0298fc2e3263b0994142531b84ca01543928288a633263498bc9ab11654c56389803d04f94c4e3c380c9063d4c460c587cd0922108a987c4911f114c3639187cd08460054146530b8316108a984cf171f46030c983c78306394c167d08777060a4c0e3c79301919226ec4c452ff84c2017c1c3829ca5fb270c45141298c8a229c4d9895a824f049c00d8128a5f73d3c7c484331e4d4be65798b6100f6353a7b9c05d0e5e0a72788c0c90d693c3e7888f0f1eda0dd478a4f0f86fe0dcc7874f119eee3c441c58f689e334be497d8f1907163dca97dc397071a3c3a97ccf6d1e2a0e3c7cc52f7933e24ea97acf611ef20dc47b752f385860aec7a852f18d8a4bbe34286d2a5db1b142f7859b0bad4bae36392c8a5d302fc1a980eaa5cf15ec2b78662a5cb1e1418e47cf8cc61ad43e78808a5c720ac4148702a5c34ad412392df841e00b22c9c5490a960ada2c6c5930c96163296ec7810efe1ad296dc96d0eb726fc4a847598eb61b643ac52d9841e032a96bc6bb0c46087496ac9531366226a969c6b9043a1b3c968c899137e25b2967c4c30a354b3688582e3228d251e7e482e31f9d217e42f89468bdb1b1c2a3859b0bda175a965c827061a133425652c98a8e176a963c59b0b594b163c18320a587078c960c8a31386222a95fc8ab12ea272a95ec209097a121a95dc7870d69252624b80c7063d12a62b0852b0bd624b44de8948894f12a435984a6a5731ddc3c652b78e561dec3cf52b5839a083412352b3877e0ada958d2b117ce12dc5df52b18972131466852af8d86080c95252ad84220902955c4d32553101c22552a7880e12d421e52a589ba4a82951c1ff0d1f027c23646378c2618dc3478624a5430704116529f817a030435a529d80a20a3294dc261071a11ec18252998316108294bc25d04f1) (ReplayFast.packedGroup 6 0x62c985939725f63e247938015033e11dc0068f4f04ba1c4c98a88b31356263448984cb04323ce4783816725d24ae47b75397a6163d3c0c58f27007a067c00e8477001a09ac12e8e051c0e4e84248848b1ede3e4c0d18c3908723e947d09345119a26ac4598279057211b440a88171f3e4e5c98fc2bf1ec130e69858f4f04ba09f445789bb11924c7a0d1c36f070a3d8416b82ae833f0034135930b1e9e09749a681a3083e10743e6818b1f4a3c9c38b803d087209f445989ab131a067c7c484cf06a24e6c7b7419f801a4c2c7a7826b0346107c3e68fa5083a062c7938439269a063c0cf821918723c1a0d1d34d001a4c2c7a7825d089e11447c98f610346133c1af83511e0e3dbc7d083850eee02d49ce9333060d068e2288f61089e3e4c22a845308824d34006826b26163d3c7028e071f124f147d287cd2642008c0c58f2725f600f40d193af27523e7a9d7d30b1e9e0974386872f057e09f49d789bb115d4ea6178881508ea4ea43f953c58fae20da9dcc1f108e932166438c8509722ea29d9c04b03514ebe9858f4f04ba22ec464829b06060dbc1c98f6f258a3e8a9d4c681275218c29d6c5a90d691d5e3d98fa31f421cd43ba8393084b20ec3ce41a3a6163d3c12e86ed0e0a1c6c13e8f9f115e1cbc15f89bb1176109414d83851edd067e9a6800d04d64c2c7a7825d083e107437787010f9a00540c0818b1f4a3c9c38b803d087209f445888b5137a266c4c088870346067c30e861f03b23e74237846b0a82202c15c82f105ae15547cf8f610e5e1d5a9a6c32325ea133c7c452f5a6163d3c959c3471f414a6e1cf8fa31e2e1cd402f82a086070e1423d830506061b8400482a09873008c7028e0718724a6c7b74c3986a630e49899380a5374c2c7a7825d0e2e00f413e88b3135626349858f4f0e2e4e6a212c26b26163d3c12e929b0642008c06184251e2e110402f829ea5374c2c7a7825d06de0e7c9a64c3986a60c7a20dc54b005909d628e861f0a5900367bc930b1e9e003415d8f610572114413582c91f3e1cf415a806f00e200747028e0708421bbc3e88663103211c43458770801b3de4135930b1e9e097497a845104ea11dc959836f27663dbc1928c39275a4a6c15a8f8905be4e8424a8f9f275e1c043e2841b277222bc4dd88c912f24ed400680b91f460efc78b53b9a6163d3c12e8e051c0e09e40178039005a4a7c78353afa6163d3c192836f04d6097494c93af1e4e3e8c01e83bf04f23c5c45780b91376232418153ada6163d3c37b87430e7a3e8c7cf870d275d30e623b8e051c0e004400e807100de01ac9d68f170fa21f343318c391f494ece7bc92f504ea4acc1b7930b1e9e0ebc24893b91f254ace23b845104d64c2c7a792b3275a0abc15b82df0e863e7c7d1870d275e3dbc248849b1f123e4c19c838127654ebe135930b1e9e097419283770ef60c1446689ab116609e401e92991e4d4eb6228826b003a10829d1c0b927694ace23b845104d6381470386f70dfa106c3e887cd056e3e94008801b00e201bc03586631e2e30e47b7831d0922126c1918f891f260dfc9d94c39a6163d3c38b825d06ea0c9405c8303119a26ac459827708723c9c0fa81a884eb4bd4228826b04ea30e437b93ad056d30e61358451083d09d697a845104d630e49d6827498734bd4228826b0dee107a13acf7925ea11449d7826b26163d3c12e8e07056a0b7c7cf870d278a3dbc192841f083a1f143e6818f031a062c7d28f27007a10e413a88af116226ec4de88c912f223840068fa3077a0efc7c982471e2e02e49da83e709ae134c61c400d8ef61cac006529ba6163d3c192845104d64e8c45789bb11924ddc05c8f1725660eec7d18f930ef64a6a9e2d2f507661ef29dccf8906724ece9d1851327714dde9858f4f0672097418393b50ef611ec9bb8fa2a75f09ac1b793af0036008c15b86f708494ebe1b7826b275e0adc00e806b084a3c5c37e837527654ebe1b786f50e860c847d183771edd4bd67bc826b1ec24ebc1b7837b25ea0df41bc8f171f463e4c061878309360c829d7cf611ef209ac9858f4f04ba381470393af137622bc9d18f89278a4e8413c802f0002000c020803d00723e747938f070a42062c0d481f503ce07c49e387d30fa24a7c331802d00da16a435a8493042e10742278244a78f062c135930b1e9e097494c8423088211dc24882991ede22f499b8302a78b4c2c7a793b1867a3e829d1d30b1e9e0974259833927623e947d0871304ee09e497d802f0082062c9d18f9ca763097438b843504ed4ebe7b08f79275e4ec29e1cfa11f464ef63ba878ca75f232445d826b26163d3c12e8441275e113c14c86d90dc21cd47c980010012017c7d18f17277a09e418388b11ede26f43c183b90186238419084911f12144c1f353bd84d64c2c7a7832306760ce41928f071f123dbc05f849107720c629d8cf611ef209ac9858f4f2762107421087cd1f4a4ef49858f4f0e2e11dc12e93bb1ede126c2488f931f12144c21a93b704ed4eee46488bb060a0c0c370800905394ec64648f7904d64c2c7a7825d0046062c793803d27624eec20f86fd0f9a3e9438b843904f622cc4d5898d277e4f063c98fa0a77f4c2c7a78323064a0c7c7b753bba6163d3c9dd93bd86720c9498753bb88ee4c2c7a78f27007a09741828f6f093612447c98f8925f6)) (q (ReplayFast.packedGroup 6 0x1f1c0d1847709023dbc1cf839b07423c5c7b08fa300be110c39a82a1117622f44dd89bd115e23ac2088005269a09f20d1c00d1f020b6c7d287c726163d3c38b842f06de097445f8f6f03463d841d289a51e2e02e418588cd135622cc4768413000a4e6c13e41a3917e3dbc0068f8105b63e943e3930b1e9e10bc0038f9306de0974221840f11de266c46088cf1c0a3c5c1d68fa30ef61cd40d14e058172017c9a3830a917f00347c082db1f4a1f1c9858f4f085e001c7c9836f04ba0e7c1cd83a11e2e3d847d1844300be1cd4207933105410b6e70282da8dbb1b7436c825d117e23b414d8273081d38163708e071f4638147d04e078eea3e824d2c39b074e4e1c7b742db800e3e4c0068f81134a0b6c22084431ec20e9c16b8fa30e56264c7cf42db85b63e8c1d38f610e5e1ecc7cf42db8dc6001c7c9836f001a3e049858f4f04ba1cd43958f611f3e0e6c1d282db1ede3c5c24080b9061623344d588ed082a060c793881526d526967d08e05134a3e8a702c0071f260dbc0068f8126163d3c12e83a1074e0eb47b78f611e2e26a4221805f119a214c15049a59f42001c7c9836f001a3e049858f4f04ba26944de88cb13523dbc1cf839b1e2e3d8402f84430f9e0a824d4c25d09020cc49a249a5800e3e4c1b78997084925ee0a880ea8f9f22fc41d89ab13321e720d1c2a100120c2a003d30b1e9e068c7b7939b000d068e0d1930b1e9e0e741d78f7905763d82003c1a326163d3c12e8007135623344d48f7905763d841de83bb1349001e0d182b906de00347c0930b1e9e097445988bf12f64e843e783a307520eac7b08f171f460afc02f877b0e6a3e7c1508441000e264c7d2400784ba10bc3e3800704f9264e40a846c8f9f4e840d1930b1e9e09747bc82bb1ec20ef41dd8fa31e2e1d5c469891b13264f0a0d1d30b1e9e09740d18f6107460ebc1de83bb1ef23dbc7d18f17064a1dec3ab88d31236264c252d39f2781068e1b7800d1f024c2c7a7825d25f63dbc7d087130eee0cc40d1842d085e3c9c7d284a5080e15bc4d588cd060e000c0048279272e0a622b7c25d116622fc13c8001053112969858f4f06621c4c12e8e051c0e4d149dd88cd137626ac45788bf04f200bc000804100720a7414c8f9d1e0e1ca439784410a421c843168f9f0a8206cc2d481b1102a15ec2b781e703121f3a0d1d2fb1ede4c2c7a78277094a22bc78b89bb0782068c7d14007800e1ba297dc00d1f024c2c7a7839d076e3de47d18735270622ec4dd898927623e8c9858f4f1f424bd638993bc84ef4c2c7a7825d273e09da959d36511614a6e06386b4996b02fc99149a987564e1c9858f4f04ba0dbc1d4830701723c5a0d1c77b034526967d18f170eaf1dec1c780b9060d132e1d2873d05b64d9a252c05f070e0974252829d0db21b8413b93c70605129612e88bb117a26ec4de88af119609dc36d8302893b266c48a430381720e1c18341a387121cd49c6419f80e20aca006c49d1f12068c2288f61089e3e4c0cf841908aa114c220800d04d64c2c7a784a525660c0c7b7930b25f63c9c7c484771e9e09743ab88af116626ec4d588bb1226132c9848cb507424a6a265c3531e0e08642654757a6163d3c793803d25f609747028e070ead0c0e9858f4f1e4e00f497d8f8904ba3814703832d060626ec457875784fa26a438b8f9f134a3e92181c8bb11920c0a252c49d1f12068c2288f61089e3e4c0cf841708824c2c7a7825d1f420d1c3ab88af137622ec46492f506063dbc25285b5260a4c3a9a4c6e10f1d4d1e37082a0a61f014c0d853058c5a20d23abd30b1e9e068c0cf84170eae00e497a8f068eaf4c144d58999093a3e249858f4f068e068c2288f61089e3e4c00689a90ead4c1624e8f8926163d3c1a387130346067c20b841904ba3814703892f25ea3c1c01c827d04f226a421a82b91f3e3e9440a871b27561fcc7ce861d0a5f147429752f580964d1c0d4449d834611447b0844f1f26067c23b930b1e9e09749d084911ede0e1424e93049873246c4c9878e934b1c6c9d447578eae3e7a24ec19f09223dbc985939b1e9d068e0cf930b1e9e3e840d1834706624c3a0d1cfa126163d3c97a93af1f4a1c5c0cf8477001a09ac12e849d1e0e00e44d28f890922122c7b78f930eee02d40d183091872233421c89ab1e4e22cc13c82b9268e11aa4d2d30b1e9e1274783803925ea4ebc7d28717033e11dc135825d269209f445988b51356266c48989a5099608649ce8f270c3a4a643e287e2a79322cc4d5898d0f25127697a93af033e09ac9858f4f1c0a381c24e8041007a3e7479392990fa620d4251c4932759127697a93af1f4a09ac9858f4f1c0a381c24e84a30872108479387d3009606c40d481f50d6a16a431744a3a6163d3c97a93af1f4a1c5c0cf847704ba09f445989ab1226128c7b7849109363e247c985150991128e45989ab131a3e849858f4f25ea4ebc7d28717257112767d0930b1e9e4bd49d78fa50e2e067c23b800d04d6097424984a3093a3e247b78f9326921ddc0d1827d060a4f1e99988aea75f09ac3e6842083470e2c1c281a31e2e01ac7b0493392d224ca9cec2191e4e3ce40f881aca69309ac9858f4f086a4d242105397a6aa22ba4d4d30b1e9e1c3412e827d04f226a498f52f5833e4c2c7a7939725ea3e242488f6f27370cc47d053979f42) (q (ReplayFast.packedGroup 6 0x84436492ad048e50b60868258a8570a448fb54298cda4f52a10cadd18ee32dc20184f52841509e0618a29063a1e0c233825902b605743df542591d620daa11c7fd09ea0a44a0d542185220f648fb541f8d9208fc88c941d80d60abaa0dc1bb0ce6113447f89c3111650660ef9417832a32faa0ac2910899504e2fa92eaa8230e64a07c9c911b7267c46d4c79832e087a63bcc7918ed503699181dea8171b240e98211048d502610484bd032a087aa03c59b0d6950160d2802ca8071fa438154018b3616c29ffc19d0d761f6c47753fd8d76065c9fdc1b9131d4fe60ce86249e2f1b2478b53f78b9e049a9fac6c527c54fce36293d2a7e31d6c4d753ef812e023401653ed8416112c9f5c48727d324049f3c9bf12114f964e188fea7c71a1c36949599386256432253e18d0218ca9efc6c50c161a0c36849279252249a9eec9c9128b267c4a253db8c1216c29ecc07b03c54f5e3629398a7ab065c0ef4c7d8d8a1b4a63dc7f9255131e663e8c79108231ea9e9c6110da94af620392bca7a3186435a53cfa53e00b29e6c5fd0bb54f2e3b287032787209441753c18e3e0a1a9dfc66f0bce1b3a456c92911594eee453844b276f26cc48153b583be4ec64b793ab9366223a9d4c80127471ffc3814c7998ee31f44218c7927431b149cfc68527314e763649398a737209c41853998c0a1b424d1c9ab13454e560dd84e927194c1698288a2a71b19cc35e820b261208b29c3c10f0bad4e0e30a8632a6ef14c4317536b819a05d29b2c6150c5d4d6e4ba8972a69b06e433681dea68f062c20e5345841212e410f534183be4cc610f932391ca2232987c203037222fc1165309a582077a057c1b913a102b60568011015d4c1e0cb88ef8c2623ba982c9c312d54bee1078101047d263e3368613131d4b9e4b98fa592ea24927d1c6130cda06e40cc81df111622344e189bf1146254411686950c493e764e189c09f031dac3e14f6f825e08727b0c82710653c5e28181d325593c1e15584609c0f151c2c84e05a5b618924e8c6c309ae082c116493792a226fc49b49a59366254a4c9c9bf1389263e31281df130725444df888c922b25444df88a491df18944a989b31136087a475c7e50fd61c0a474c975115523964df88989197228c4e1891c9193080c95788bf843e22ee45189c3112d22ce0e392ac909f19cc3674849841e090213cc04104f11296298863087cb02fc1d9930685b71d1c3a2866284ef1c2440687528347099c3a39398833f099c0d1845f0cc61d1c0cf41a384ce0ac423688012729002e37f86f500ca0aca003d30b1e9e068c7bc93b103463de413b8849000e3e4c1f28f890a260b6c0068f8126163d3c005884f099224544cd898f0949213e12e86db0dca22fa005c1a31ef209dc42483e51f12002c7b0836f26163d3c12e88ef1336263c46784a50db609f400193771ede0ecc7038fa2894b4c2c2528f4e909309dc0038f9303463de41f28f890a260b6c9db46dd92ea224a1f2c27705b6068c7bc80071f26145c69a84cd197d09de0068f8126163d3c2178fa507ca3d8436e844104ee0b7c4c94277801a3e049858f4f084e3e2413b812d05b6068c7bc80071f260dbc12e8f9f05921c342b788e311be26ac4dd88b3119209e4017800300724ed47838f6f06b21b7e05f80ea8dbb0f947b0800d1f024c2c7a7842f1f4a1b7c16f88150dba3ce236fd30b1e9e3e84389800d1f0210bc7d2842d1e4e0b6c0d18f7904ba3e7c16486df135622cc476898304f200bc0028041082a3e7437185210e4218b49ad87548dbf068c7bc8f9f26163d3c16480071f260dbc471856f8a2e0f9a1f2c00d1f02001c7c9844326163d3c0d18f7906de145c7d082bb0e2615bc1f389ab11c509de0d18f79000e3e4c28b83e48017068c7bc930b1e9e0aec0068f81000e3e4c22182db06de097413b88af137622ec47482990016103236ec00d1f024c2c7a7842d08ea07c479343e585b6068c7bc80071f260dbc0068f8126163d3c12e86df1e2e0f947b083bf07623e8c7b7877b060a232c4de88e107d50f9622182bb07ca238c4d586dd0add1b7e0d18f79000e3e4c1b7800d1f024c2c7a7825d0dbe3d8422182bb00be0f949a082988dbf0b6c0d18f79000e3e4c1b7800d1f024c2c7a7884f085a3c9c36f88df11ca26ec4cd88c9122e27449d18f6f07663e8c41d84fb09fa11041138f3903e211bc129880b0d962122427c2db03463de40038f9306de00347c0930b1e9e213c7d183b31ede02e49da88cb137a238436f48bf84fa0014209484f84ba20ec1f588e311be26ac4dd88b311da2654427827d000a104c37286e30f39213e36c86db0f391b7e0d18f7906de0faa205c71d25ce1dc216dc1a3000e3e4c0068f8109023dbc16d83b30f7d0b6e0038f93001a3e042408f6f08f23e2423b81a31ef20dbc9858f4f04ba3d8422182bb05b63c5c1dc8fa30e6a0a6c45d89bb131222bc2058f07081e3e843b98713067a4f02205d30b1e9e0aec12e833b00724e7c13c42db83463de49858f4f1ec20aec0068f81000e3e4c22184791f1212047b7847706de0974076805f07960a643c188bb117a26ec4de88af109e0b6c13b840b081e3c1c01c80b304f21b7c007440f84d202fc1ac831e85b709a49858f4f06764efc05f8f068347001c7c9836f001a3e049858f4f04ba0b6c7d2842f0e2e) (ReplayFast.packedGroup 6 0x26fc452945599ea1394116545388ce332aa27c7d70fda33b4477c6bb11dd4a86a1f800d0c66119c950543d8fae1fb467892c1833a23ba950c68d1c0a1ae42618843199a23248f9c193033a507c6784e77833a087a366d44119c11a663f6943d0c26336a319ccbf001a50fc4138c7719c2337435c82030d86089c31984f909ee32dc664846704a62d1c0dc8673032a5064445888d111e270c4df89b3114622644b7822b043a213c07680cd0266177c56e83f902f518ce66e82030d8618cc6648467168e06e4339822d25825062319ccdd04061b0c0e092a11146270c4458633168e19cca0c46338406337435c86c32542228c4e188970ffa070445389b31206112c36693e3196e113445589751396256c4b5894f145228ac113868d0c661b3c34c8e7704aa0fe4a2887ad0f561e9c66c88eb0bc249a466b81f705860b043b58f949cef39dca1e91768d9b10c4215821e8d331b0c66e86cf0bbe1a3411391f30f2e1eb4366883d19b2095434c85e10c8a335c2a1876b014216428f9c5df28a20fe41d48add277e179466b92eb19b11b361d5944e8c671ae433386cd19b647cc30a8632a8a3177c3df544f8bbe1eb41e08cd90bc2179466b8add014205f2a1fd427287d513645393b70899215e007896910ad512e2598832a89306e40ef53e18c2a4f82a23c0a10c1e05f2319c8310c6612cc0c9821ea8831b0c27b92a0a87f308466e542f837250629cfc1ff039611b2610d43b19bd307e36184f325412cd632f81fe801b0034362939f1669306e472887e966b0034a1786c527322cd412886050da92cd6006942f184a4e6459a8c1b18ed25564ba8954983719e436293df0c22307c368807f0cf6308430986bb032e079444689bf12a218943ed8c1aa7331b143439398910b24a4442542fa74250baa1bc1e5275622027b3cfa71eaa0afc7b3493f938624faa17c63f08e950ae02180ea83cb079431e81daa83b1d3c9ef8cd6a82b1f5c41753e389ea5052933c7f710621f5c9ef880f0e9e335a31fc6c504964f8a006c00d184630744218c26801b3d8400694410c7e330c702c843198d18fe00682110d9212cc63b8e050c7e2d2ca0e8cf508d6502c78b81d310060964a17810f02b6055465c8ce907ae138c3cd8f771dae499c03f943f0d12338aa0ec4d10a06141467a8ccb19721ff40dd8edb852249b422693e5123918fe702800d0d9212cc413863f1166092476d53f98d3e1a4c10f52db83260674a0f8cec9db7119c67a8c7715be0f8c66584df0a36247c4df889912a220bc3eb87ed19da184c35d819d0c523b6c11285270cd203346718f798c0216d247fcccb145a5074a15463f9c0a31dc00684b3104e140c2828cf5199632e43fe926d123a247c4e189bf11fe254496d863d0c7e20bc76dc7d70fda33b435d93f89c0b31dc00682110d923814281940b1e2e074c401846704b250bc0ae810f02b605544218b4f197a33ac1eb94371db63de403f8ce70d121daca1f87c0a86f17847c08ce69c0b0034702846aa86b077ca19d3ab124138162598e0495b70f8c1eb8adaa83f1854a194e05838e1ae435e8c7704221b244138843283e22cc123943504922b8ca1b811f19d6179441787d70fda33c43098667033a3814367543794623334a0e9436a83f210c35e8211104e31dc2688505199a50d465e851b0522247449289c312ea235c47f8973283e09245718403277e339c3b594430d9e511631e863b0899510e2ef87c2a83f31dc6668cbd052228c40e386c9047e507c076840302be0e643cb882f102a1ee2a20cf61001a509e1438e3b9c7633caa10c6130cd606743ed86bb0c494dde30a9376894b1854252541b8e9e19d403e85450bc615b296dc4d10a0a11341488cb8a4db0f5c26d851a9c77210467a4287908a210c67b400d99ba1ae465f8a29145608444138c7719c20a1c281940b1e2e074c71d8b4704b250bc0ca810f0202041c0ad815d029e055441f8cdf1006509c2588417005a32dc6708cd90f3632fc10886c90966506c00692db00fe49b476d8cd70d1250faa0dc5e119ae14d42da52db880a1af4427800d12da0b1c4df88f7087538ee41f846719bd0a1e6708cdd050e11ac65f86c91166092456e8211038e091c71d811f19b2179441f8cdf23e647fe413882ea3fb20043ae881aa3e71ae435e87ed19b6184c333943d25b61b3a835c7650f753b96331881b0ed6154a71dccc914525074a10428798ee332467087fd0422209c268848d0916141465b8291050e506c5a34287850e50ec66f868d038e31dc6648cb7052232fc51486c9288208ec1248add080647cc83582b105b638ec772838f1d6d41ae8f5906b071e47f28f9cc77199232dc1488a2923e61d0c15851f3945228ac8f9906b03e203dc85a8cd908621e943d488eb23fd510634681c718ee332465b829119c228a4364823f283e100c087810719b20abc3cd8e63225250fc408882e850f50ec66f868d038e31dc6648cb70522338451486c907b22b74124823f021e041c66c82af0f36398c894943f1002204c3d791250dda0b2414390fea87f198c3a092dd0f5d50f63eb87ed27f2336aa1dc83f19c118be29b862ea85731dc56f83e3285632e2a1cc7d70fda331c6788195131d50de6708c77197a50ae20184db285550d636483e307ae2b8c65e82490a0a22caa19c7ed0c6550c63c187bea85f)))) (q (q (ReplayFast.packedGroup 6 0x223e13293c0850f15d405641db904a208c381400d98ee003434c81db050e1a3433f86890d0a223c44c49098d1a11aa451c9b31271188e3098197268a4b54311489999c63344676946f1695223e669884328e1076e1438699001a31dc44c876b27be228c4848cf516963344958820903b6332c401881b19861fb496d8ced0cda513a0edc4d927be1ff40dd8edb197223fc56f83e300f2146ca36892119da26cca0f888f0326076a47fc76b11fd25ce38188eb0ffe206a484c76b0d72334c10484b910862d3c3398973199a134c484497390064f5440d49098ed606eca1c881b0fea3b6c65e88ff15c60f8c03c89038a3650cc0f148ff8c1e0fe43e148a391324f7c1438699001a31dc23388a312e633d49588cc31996136496d87fd28c6101c4848907137e270c48f890111ea146c22482bb0875228e2678cd309721ae42338843198e33348f984d311924d14613889f1f4a28c451988a30a360f8c57148a384922704a2c916091330a1c34c800d18ee228c47f89cb12061a641438c7711324e74369489989b212e41048ce3169601fca368ced0fda507c0c981e5111a223c4df89b31132248410d851b019a0f8c56f882f0c124dea4e5c699050e228c63b800d12e623fe66986b91086339c5a7947100fe507c0c9946a914731dc0068699050e228c47f8903a7ae33d247fcc77001a1a6414388a312e612e426c88ff15b64f5c26c86c10972082461184671996240c95283cf115722ac7d2851a9207308c26c88210d82143466587fd254a070445288a7115626fc4d989751212240c4e58489089a20f417c828f0f2e0f1256dcc770a1e119c67486c50da2184456d8403099e494a674cc231972332c3fe81c11db523fe34c8c77001a0a1c451897309b212e4104863f19c628b451788ff13822b7c1f1851b123a270c4838cc328c6514a47fc63f09b2208463b8cb907ae146c48e89c3120e122417c8ce915be01f4233840318ee32e41eb850b11fe45140fb8f0e99d30924a2e8ce919ea071c63b8cb907ae1e6c2338cb919ea1b04364850b199609143fe829101da504441e4973a7ae3342451ccd3287a12e410486b90d7a25cc4218ce7184e19bca118ae325ae0fe46759451114533ae33786b90d7a1eb467585e111471b3c4b589c311464abc93352d7984e119c65e8ccd254a232c9364973a5ae25caa1ec4d909a6499a9ead43d198d4b5e9ea84b90d72210c5198a3125ae508e35e83e3277e38ee973851a92e725cc26c84d5197925ce9ea84b90d721af43378843197a0f5c28d892512ea25cc9df86cf15c61784a2e8cea99a7210c66a493b9276146a143cc77001a1a64a1182870d06509a450c92911410a1ea34828719a638ec33d947110822d34672946f19dd51c65a78ce719e251be03f946d8d76065ca35c1e526464d12a34c687284d519e1fc87bea8cb247428d543b838e092405081fe91231eb444854238d320a1c34c93d71c75334e669884119a94f564218ce6a5af2b8c4e0c609011923b64d588ec92a750240ca895191364eac0f24699a8761a649d08cdc8d3331dc006943b27aa333c6708b470ce608244e08cc90d3219fc3448cdb19ae184c0cb89510bbe178466c859b0b5a16c429380cd25ad25460cb86130ce61ae435e884f12da26fc44c8951043e189425993c48d33200c33986b9197e50240ca8899113626fc4d9888d12a6079434c807f10361dac66b49c190422d1c33986b90d7a13ac3fe81bb2846506465b888b111e270c4d989c112de20f442787970bbe51441fc8add277e335ca30c76b0f71264e4c98908a7ab50ec34693d527ae33729ead43b001a338435c868d199e082465f84bd28c2087c44b89c3120e4f54a31c82109d64af2a30c193033a507c66d408d8492071c36483f9021a05f411f808d012e517e10692dea8bb09240e386c9021e17f4122823f0d6217643d6945988ce142aa1dcce1001a337ca2c943b19ba333c10486c110422d1c63b93df19ae01fc33c86050d8a1b4433d8cdb0c261aec0cb81e5111622344e189bf12c222644a886a1043a188c2ca80cd0a4e16ba9e9c6c5049a4f4aa2dd409197d516666f943b273233729c3c6c90a8e17dc9c352c9899e20ca448c6c911213816072802c9123047c96446338c26188a006c00d044e18cc702889128ab1a1436948919c0a003431982270da619ec4488cc7169e33dc67888938372065435d87db131d2246319800d044e381444886d38d8a224c36952ef8c220942448c6330cf6381400692ef112150be35d941d832e263a977d2ef10823312977c4e5098621043618b4d19de065435d930ea4cf119c666493b91ca247a448c6330d8a0034113882718ee38144488cdf25de1a14449c2510c221b42448cb470406089c33c942f111a224444989bf133e25d444c893b136e2d1c33c941d28aa19ec66d8ce10d76065c93384b3043d51565a386c50da61b4412885df0c1a17ec66b8cd900fe50fe2a2856ca7ab119c66452a1927e21f2702d3990c670034a1f8633254238145a581b928aa228c4e1888b27aa199433b866d19c633b43f69376a8ab080c3619454a7ab4f540ef8ced0326515e33f941e9c0b003431992a11c0a210ca2b8673169d515e42184c30d72080c5a781b9032a4d02950c00d0c6650fc9508cc30d1a080c36184c325b647fc3f6944f19da18f435d821f1132) (q (ReplayFast.packedGroup 6 0x11f6304847ca77f08fc108850aa66b032c016517f8b3617523a6c5450b8d11f623e86d50e9932de34286d68e9b33743a693bf168e4cd40f2474da77e32dc66f847d0d3204b415c8f3905ea0ba417780a322fe44348a48cd70e9a00f494b92b307dd4efe23e8cdd199e4efc60e8075168e19cc34c8bbd15be25ac4b7893f275610040ef817f02fa190406680ed021e26f466c940b8d3a170a9dfcb470ce606e40ef9335a75625bc56f8bbc999f2d1ca0b8bbc997f2d1c5de81970d6e2d1c33986cf12da1d6c31287db197d32de99a8cdc926f07340c8486f926e15aa15bc743056d1b3698b929688fb11f43088cce893b215c4b0447da8222ef4a0586cd19be4efc1268c1d04062d1c0dc867903c6222c97e822d045622343ad88e527561b0c09686990c261aec0cb86332842272c65b821d0a4e00ec0b080b301ae16bc4378595093a257c23e84c8a82333745a38bbd15be25bc9d5940b282e0792a05cbbd199e093460e93bf168e06e403a86990d76065c65b9428a7c71a0c3684cb78406222c44692fd11ca32da667d3e319b618545a38bbd19ba2b7c4b688e512d624fc35c8253281619040dd8cc92822516c66754118d920844413938d0d6a03b408785950b863362a05cb47177a337456f896f27561b3466f867928314f8e5a38bbd19ba2b7c4b6875b0d9a337ca108cbea79b260c0ee53cb85460f2a9dfccdb276b19ec368533f80aa4c1e392828c95bf1ae49e046cd977a2d1c98393bf266a3374126860d183a335c33b82030d32119456f8cc911164bf43665335977a4efc5a386b90ce64f044b79315a7562b7e34c8b4708ca2b7a983cb47260e33743399334a60f4c1c98a5335968e1a6499f8bbd262a2d1c99a93c1276a4efea0b8b46a66b19fc35c86d119b9214642880d699c3166c2eb4cb7845a08ac10e80ed019a05e41fa8cb709f2338298acbbd168e336c34c93350c0e337499f9314a66b4cd466e93698d0a1b4299ad33519b54d8e0dd9428a66b2d1c34c9335267f06ec2328cc8a66b2ef45a393158d764f044b7886da75650a2428c85110d94c3e2a38588a60f19fc36846998d322ef2979d3ab12de4f02970c045009218c296bc0670cc54b4e29d9364839f073c01652c18eba4f2a7d1c6bf25ad12a628e84a89ee71aec9604cb58d864c3a4e1c6bb260d24c638a8930937f1b2497049bd8d7a4b4a4ddc7fd27c526ce3618fa2884b1cac21249b1866e4da24d5c6c72799267e35e93be84f31c6413c499d84d24d8a4cdc707277926561a98cb48607097c181498b8e2214ba4c3c2c125e525f6012933e92f3098c99a4975858a3dca494c25d262908be361822e8533097c14c441584c61052208c2630821104e1318412881b098c206429d84be0a72150c25f05410a6e12f829a860f0984183430984c20c22182c26106090c2e130830a8a571474295452d8a3a14b2313c6130c4d09f612e827c8b871afc2e146258c261892310c6130c4118a6309862884571b0c11542318d8608c241ec6c11079172635f85c88b8f1afc2e345c18d7e17022e2c6bf0b8909ee12e827a921f24a448748fd925223f24aec97512b9227e4ba889e90a326ac428486593562192496c9bd125922c64de88b092d326f44c54883933e220a463c99f118d216e4d9885a92b726cc4d848f9936623e247bc9bf11ed23564df88d49237270c4ad49079386241a46bc9c311ad166648d859892cf246c4ce49659236261a49ac91b126925364b4894c90f325a443c486792d2219a48cc99b1231221e4cd88868dd326ec374484b9376212a4b1c9bb1329245e4dd891690eb26ec43a46e992f21ba24b0c97d0dd11a864b386a092bf258c350495d92ca1a824adc9610d4119164ae8644927b257c322485b92b619122ccc93d0b31003e42d800e90a321440075339866a1ddc1309338a7e31cbc14fc25f053d4f560e0822d8d8608b29e0c6730d9f1af436744538f9a06342298420a6ef19f49bb539d838e0902952c6c325494d9e345943a912317d444848498d9221229a3c26b268d4cf601f933c8eaf09843ab532184ce4d9a1f2c26907c94c2e13593208b27099c2c952e584d24b92962c26925890a2e132828a8a8314842a047d58c321f524a4c2691291064630d81908513099414442b584ce0ad215bc267056d0c6613483188dab1b1436a46d18d8a1b42159c26705650ac613382b0855f099c15746358c2a18d2318c6150c61175e36385d68daf1b1436b45538a46154a190c26906410c6e134831a863f09a418f431d84d20c722ecc6c70bb1175636385d48bb71b1c2ed45dd8d8e17727a7d30b1e9d108e1358422884309ac210441d84d6107220fc26b083d4a661359298848b1b24122423f8d9208fa956c6c925590906364824084871b24121538d8a06502a265c26709954c4e1349312a64b0d3c99252b58d924ad29bfc1c503fd4bee0e98507048f1b241234adf95be077a96dc5490cc54b5e115869d0b8517de2a385f70b214ac600e81ae909f06ec33986bd03c64ec4427526783724e328f9c6890ed6206a7d2cc2300593c3e02180a49db705bc056462f8c2a1fc43174ceb8e721dc2674c6c70a8e198a669d3e71149308e36492fa95bf06ec664492f8f1e4dfc4974adba7e2203a519c101020e00b24e5d33103c922ce362824b116524e636181b90459226635d81972689) (ReplayFast.packedGroup 6 0xbdaa9cc6ef083d54de3aa953592ca22e2a99c76f2a6318043e1552f8d5e16b2a96c211048554ae327865f0b1d24560dd8914aa5316b4357882eaa4f24b443b55258a9e042c2eb5523867a468aa90c6fd0fe554160519504aa135484a84842d0852441aa90d09122a210cc882551f841a073412046758cea14aaa8ec60f02fd24de1068936aa370c341b4551986fa20f2007c0d1001d545e3ed9421033a12f42039228aa2b0cec1a490d8aa271d54042951190ce2612366c3ef0e261b34471550f832a1ae4a06550d841a1ad2a06d40d28112416a83890519b553be0dd94eea8230744a0847f9880e13a49f595068d7f1fe43fb8be08adb1afc2a2856c95b719ac56d8624a83b1aec0dd941caa17080c49c4a2b8cf201ec51555078382541a482c8e91209542684984272111541e2748c7aa613070498493d4a9c31894914d4e108794096812832f245154163b7860f0b1953fea7f95072a0a487c1a29004aa0f0c9419d833920115416196832f203553fea7f91b31fce0ccc8ce54ffa9fe3f9419f91a0aa070c9419e833924695406196833124b153fe19483271fd5405e192833b202d4ac600892b0a7f70144933c723051926e620391528c6f1adc9fd455b89e2499a2abc67129fd07863098557129e255c3ad895910c226bc0f0855b101d189e0dc93091271155e30986370c4e54040f0888b10c225644dc8556aa0315642b28959135a203aa7fc66b0cf22e222b9c5810ae6198aa7ec73b0e72198aa7dc6b70c492dfe333866d0cd22dfaa7ccb8b0ce6379aa7bc7230fe553b638d8836a9d7101c57d54e7a9da539c21594eaa9eb06ec0ef54eda2d653b48af54f38fee1fe46c254f180260c72a77c1b9189553b62139114a9d710d488254e7a9ce4542a74c5f90da9539e2179106a9cb11341ca883ca9c70c4c38154e192aa23eaa6fc1bb27d3101c27587fd28c64fa422554dda66e2382a6dcfab1e1a04ec82754d98a8e17d42c854d7832a077aa3ed3df0c0a51f441954d590c20792a69c7970f75534610f889f12194e8e8f991fd2745533e9828cce836701e40f241ad836600540d654cd8fae47faa65c6890ed616229e6c60902f13dbe0dc82030cda065c35d93cd0c4a253c4ab92fd11423dbc115498f9236225a48ac7d7131d033e11689150c49003e067852b126a003aa64c04d01d5531e08f85dca98b1e0c1d9831ca98717e48bf54c18be21efaa5fc19903bd52d605f831ca9174f9444554598f5a17c42ec4cdf80ca3c3a66cc5250d691d3649f874c8aaf155c4074cd780fa0522667c6b70d9d332627980f3046131f61058c2189da08ba60ec961126614aa5dec0f5199e17125a4c20b29152b7656e8b490ce633b256ec66d0cce2d2a33ac935117111f623e8c210d0e19d463e46978ff2203a33ac47d18422ef4006824b183a093c56e86870da217bc66c80f527be335c2a285df04061b0ca5a846319be332433a87f903825164115885b11521a5c4a285c2a97b083c08a823ea883080ca2054bb840608b2a5cc5530cc55236a46822aa96f4bf411754b588fa11a400654b38b3a1e22a58c59f0b6552be05d80eaa95b151c2ea54ab83b620baa54c091039207faa53c203043d5296326866103fd528e30487c2a943013ca4fc7210a8152764178827099d526e07a822ea933042c0165497848e044e089811900594caea428834a58f17c49634fa18dd24caa66ed3050d9d1f5620c87d486030c042cc800e98432ef40068cdd1f423082a49d4930c49525631994938eb652464b686cea91b19042e154758bbe1b3a7d0c46908f9336e274820b27a9333e34e822a968f149c319447d9f4211f434cc6050da911f623e8add19ba1a6466d8b470bce523433e8cd6968f2ef466e8b4708fa2b7456f896f2756333ca3a8cd7291f01ec0f2547588fa1a6466d93158cfa1804252853128e91a6666e847d15ba1a642ef85e70bca335c66c85ed0b3616c42d68cbf817614d407546998d3232fc66f4699977a2d1c0cb86b908fa2b7434c876d262a22044b78adf133e177c2f28cd719b21a242a385ed0b361f0c2d8859101da0f3c06680750285523623e8add0d32177c2f385e519ae33643b78531261d522e2788938a9134eaca2c54878eb61892a27c5f5289d4f369e686248ad7228c2b546838d0631f27d0c47d1f42181412c54858d5e16ca98acb470cda4c52a41c061014d51e60cc898ea8a7076c35a4fa188fa514ca3c93b519b62d1c56e93df19ae01ec34c82b9177a065c7d082f529030bbc3e1547f8092010c2da4fa19e9e3c9c7d087130f2a263498b9297005e06caa3ec6af0b6251ee2d6804f0a8151e6368864b27be335c56e85e319b2166c97685b10b5a51de05d804f01d551d62d685b50b3e4bde02580ea8c8b1674381456d8c8a4bdc2b654738e0651c62d087a50ba951ae4b48980a8d30844123545d808a029aa2dc0230351516645389431f45514e23e8258a89f151c2eb543d83b620caa1dd1fd03b620c2a0fc59f0b5d28ae0dd81e2945315142e141d58b3a1ad20e7c1d5039d11f6a0f847d0bbe1b54a0f847d0bbe1a645a38a291456093460e8bbd040610049b48cdf0cf21f0c36887690ec219ec0ed8cdb106620bc0cb84b328731f5c477541f99ba507c610542392d64bf4115541f88fa177c34c94198eda10043e154178cf631f2a08c1cd0059))) (q (ReplayFast.packedGroup 6 0x121434f8482938719b44e1564f8e6e1dfc38155a381861e0cad15643ac86593c19c83471dc5593e74983411d4d59366528c1509ee323ab25c7ab0f4e1c0ab24ca8b150620fc54356479b8e370c41f8dc4ac8325b4667561b9b2e364c41f8d949d730044009812a9d6b1cf4168871f051200441594ea39b9a1e6c6df4e8b86320c6c00996409c3f586c70f8e11068e38ba73ace751d020d1c7304e0984d609a42574df78f121c0a4bace931dc60cc475c425f84be25d26facdf71d163a8c1628df49bef3ad46fb82bf1c113ad615e82cb1d69337e0b18cdeac23019405255fdabfa5842b22d5350ea52a4e4218a92ac873bc476a833d1d3159063768288ac7f059c12a563d817e0c62b1dcb9310862e3ab1cc71f2c6f013414456359cc23a0419e8e6cac6701940bb4e19ac6638641988e2eac670cbc1a48ecaac63384474783371d4d58be0ad83a9024d58b622b962b8e7a0ac2b14c7c70825589e4218bc2ac4b210c65756238e361dc2b10c20b1271587e38f82ed008e0a22b02c2e12c09586eb0d8349068a3bc2b0ec08510ce22dab0dce9906963a9aafed5fd1c120b1c75155fd859257f2b0cc7430569585e2c280a8ac2b2fcc5fa883f17ed584e0f88252ac233a4c6fe82cb1dbd583e39e82b4ac1b03d47194eb39d66318ab05c4f11ac958263ab88cd262e24a24d8c7111361581e3e381830821581639e80650569580e3bb8306ac031b24ae4960109f213bc62756018d92318c2768d96abff345c68d883f1a3157f61668df4abf71d0c15855f580d60abaae4d5c92be957e627c8d969d6357e47588dfd057a3a4aafcd5f905760b046fa55f99bee0b1c7454d139a2603d457355f789ca13dc68055f58d9257d468784e5185557d636484d709b230daaf9c5bd256d576e39e95daabe3019415955ef80ca0abaaf6c73d056557aeaf595ed1d160b2475a55ed85860aec75155eb9d263b7c15f8eb0abd304c41f755e7907e2ed2af2c12f00b6020295fd2bf107938fe35288329c7b4e5cae343819c7e0e0471e4e3f9c7e3b62aeed5dd1cf5578e3378db2abc31c5c3e387deabbf139426f84d91889577636286c904a9576e15980210e0557665da95d790862ee2aeac4f11949574e26c8c18aba313dc2758c4eab8b1b246848c2d09e2346a224c3b108913b0602e95c49d6713a46cb4e3d86de0e5c1c98e3d08923ac271fc36f07060df471f84491d6538e63a182b286ff1b1c364836f0a1e3b041b9837f06f238e2ae4c6c909c6138426a8c569d830dbc36386c91d820dd41b88e3f2b923acaae7c05d053d57362b38754ab7f0eccadf55cb80c20492756c72b0ea938e67568e392b9301ac05d812aab8f017c1ca95c485374d0c14d55c58e6a0a72ae1c0bb02455706370936eab7f1b1c3c187430f5d56f636387830e6e1ebaaddc0c3258956e610186b9043956de4b58ccf8cce333aadac843182d56ce14e95b18eaa56be4b288c4ab5b1d0c99044498d8e1b24061806b0255111e2248643088d4ca606183b10639035601d852b26520352ad5c035252d56a6038806b0bad569e395870d2a6e569601c9296ab470ee418e53498db24d22ad0c5450bc2170aacfc11f2719567633f87ed26c9566e3d4854d0ba956662cd85f12b2f14ec2d655958afe1c740248540ab27197c2bb81feab2317f41ff87bca60b18e432086cf260a08b204bc681012e069c0ff558fa03646cc1a49258a4070c6c19080bf06d9467e1d0831c804b005c01280ea9eb31c8441b4f479e8e0b2416182cd1e853d1e7a382cb057e3d627a3d19f1e8d3e0e3c194b49eb73e0c16582bf1eb53e0e90182bd1f054566882911b057e4562ac6c1f303595616ac6958520120cc47f55585866e5612ac6d03123a20cbc91a491392260ccc1a291aa9227404c1968ff292230afc16191b28993132448891d906824722488c339067a49f2264d1b524ca0d1c92940038e1a11fc264958d1226244498b933304fa000c184558d8dca1b6c23f84c912264c5c476827d000a104aac5c7070f15524e3339492910b22144bb54cf8cce533aac4c4bd1ee5561e2f786d0aafb1f6cabe558586924682ac1c04d26393376098813f19ba08aaac0c88d11ca086aabfd2d1044152464729490aafb50840ce957b92ae23f421f5577874255daabcd3130f06252435a55778f060c6aa83c3312139467e162918e85cb0b9498e49018416541c2748900a00f401c8cf8331065e40a28cfd1c5066e3fa2803d22b233e0d2480355758376543e339950eaae355c4aba924f064a4712abac32b066246c2ab9c023036155c6915921d067a467aab7c6b9032a272aab6d29f2a8203aa9ffc66b27fd55ae3ed8ada99a3012c0d8490192024f9c241422599a2034c580421b84361a5411255698fe220baab3c1a90c6117162e295658d221b3aab1c11b022a00b2ab0c7c30b9e1eeaaafc0510c69557602880550c61556e3cb87beaab319ec9eb55578cf2077aaa8d3652aa24e0aaaac8330ec21da40ed5553a7064d940c5955180a606a2aa7d4d3107955363598832aa974ad4aa48247137e1ac42a785d6aa93197c0e885d70b4600b22edc5db0bb2197c3588246894b19f42525547904e1ad2aa2c76f0b2150c6a18831caa8718240bf55418096013c3184a33aa3e28cc96fd51f048a090c0e892deaa7f0264047802caa7b02ec092553ba67e) (q (ReplayFast.packedGroup 6 0x5da63339768909f01fc42757738e4216b2b74c82b0f4a45faa05c93f25fa03d4118822f0c82502a8bfc6c70b3617c4b74917eaee3183c2c687670ebe076abb6c7672ed95dbe327846089db13b46b2576d8ebe1c0abb5c59f0195336630b8cd8aed31f5ca7d45c18f2e1702bb3cb071b6317946d857658bce178458457638c0216b2bb0c6190fe559fe20b967eaebf0bb43e14111822217cc2cd85d8aebb06e4aab575b8d6e1882bacc59b2dd21772babc3f708d95d562cd85f10b615d4e1f083e318ed5b4e30a86c70b3617c4acd96d2a80f1b1ca0357518a7a18c2a2cc59b28b15d3e4968980977b03d45de86410b8d30861058c20aacb22a497e894512d655942e153d18d8e566c9e856d3ab325b4aa38c5f10b36566c363854728e24f4429992c6a7a31c0c97193d0a91b03d4a46574d91524bf44a2896b0b8930860798c20ae9705a40b387c2a43315344d551df833218da7cfcf9f23be0af490c4b478eb62d1a9e7c65503924f3aba4c54d0cc55d1e279820327a95d1625f847c9e0f14047835743832e1892ba0c0cd04355cfe0cb8d42ae7b005c01481a8ae77328441f8ca4ae730cc48985737968209bc5ae54a98d0252a4318853d00595cd601a871304f55cce02881b0ae6303740ba448580a61212b97c55100e55cb61a4914cae571f6c4d956f789ba5bdab94c7250a8124166d689051ac15a6e2ef85e1180a166cb4d572792ce2312b92c0e72de15c8e028931c932f25a44cb57218382137411840578d16069c02b571f84d6099c23055df89ca577ab8ec6090f7d5c6e10181950c4d1f563f487d4ae330b047605717821611d2b8acbd90332302ab89c26b04d2129ab88c3ff06d95c3ea929390ae1b0334111544da6fe00b260fc1c109e6307c148944cae174c8ca245709894a36d2670c5f319c15c1e2768d1aae0b13e46885703813e10040bf5701a6a616ca669ccd309115bfe030802cadfb1a4411046e98dd22682b7dc6090b694cb606b932d0f1d5be62f3814aadef138467f56f58a7618d2b79c60902f55bc62cd85f30b615bbe105949aaddb034c11056eb8a8a15a229cc06b0241015e29c92e12a82557402b56e98ca21ad2b73c92d132d5b969a983668ad715ac4b756e38e06167418b8788a96f52dc48e56e1924e255a2e5c5cb0cc55b7e47c843cadbb183c3e14ba7974e0f8c55b56db90be2492b6cc3cf0f755b5e33587db0406067426188eeac1713dcb0556d5900e4b6aa8ec3ff2a395b4e97186b48837148c20d56d184fe0d9ab67cdb9289e3702b66c4e509ba3622b65c86701095b2664083d318ed5b1e27284e11a51023e047802cad8b1fc49c153bb8fe220d2984c1b926124f5421493ba82170a8c1fa83c2811f073c153808f02165b0e2a78072ad835b046c984e51b595b0626b84f11b955afe02696a2ad7b0b6c15a56bb8df21c044049684ad7302ecb5a56b7838a00b2b5ac06102415476050951cad67014414556b18a9e00b2b57c0bb02415ab60c58422ad570abc158806f05b53e9e03c8f18936f0324190454b8a963e9a482c9051b111b7636e89b6ad53018405256378e460d74b1b56a78c921ad2a4cc7d7292504160829498ad4b0c4425656a38e460a2ab50d6a109e213e468556a19b5a13b4694569f84de10fa36ec6dd28915a762a785dcad371eb408885d8ad331b1c2a38fa6ad2f1c949be52eb81da17d4975569580ca02a2a90c6ed2a415a4e25d969185f61222b47d2e103fd577e26e84d71ad927feaef89ff18ad5a36008801302415a2e2118460ad1346eca7c9226ad0f0c7c376828cad0b148c30b866281bb0374071802ca6ff1a040d2937ead07191c32a81fea47f5a0c1a18329247d5a0e935833724455a0637686f50ee159fe0e28190acfb072403955d1a6be1c8c4174c3b9f8e3ee419e8fbe966b192c59a4a0189ca136461d49ff89ae5742045c061008602a2044c9ff140200b2000c0890002022ab3dc1c9012607fab3cc5052a594ab628292aca5d71eb4975560189b2134c5f055f783a6141c12245fb8bf61b5c325864f0bae576e358823eaba3134c26c8c4cab8b099caed4901880e24023fcc20b0ff1535e0dd94d6ab27137cae8554789f257daa4ad4952b89524e35b9492aa03192cac954f9864a5402a53c55729f133260e08cc88b331ae4a53451f8a3e1662242c7210909337e16c8cdea92b0dbcb00519f8f06467a172c04705c909e612e8278932b09a44ca498b8076262a988c26b26214e9e33386b7292918be33e862e9f4f18549d345c18bc215142e04f7b84221b24aa34f67842208fa7b1cf631ece0b14165919a9ec73e9c90d82bd23cd261e7a38f7b130e465c1638f62acef109c7ad56758032009c07596738c125992b38c26d2b0a0d1c489449f893e1ad2b37c8a1044559b63348f72acd7480c1b240cf8d76033aa4dc4f1293559a62f89664accf177cb32c5210a4a16b28fcd1f9108a210c55451f9950e20fc54551b98a4214942d94f7b9e8e3dec8dc82bd23f1532e2908523299555fe35b957f199d598e2599340acc308244e1565f8d1a185c29188030396198ab2ec4bd0412087ab2dcadf25a25022b2cc199032a2802a67d4cf0459033e0ce8203019d59562619654acaf1484ace5655833a1aec4645653a12210bc8445651927622622d1c1050b46175a987c5f5261d121631685408907) (ReplayFast.packedGroup 6 0x21ae8b991331faa26c48b647e188f234f45008d3481b31c7c06c881526be0d6c41b40d988da1c7c3f0911b089e447c145935f005e0134191834f06b63f2c88b911d224e086405a877708f6036443583088fc31c7c39e84cb264a117422b84510ee244bc8a98e711cde41448ad85550f661edc1c58777081645748ab9155107616f401f87110f425b9c295447181ae5fe4847911908e21f8439e871f056a004414547e18e3e1cf43f087711cda39ac22e840b0ae64d4414547e18e7a39b4735880b102a20648a78c77088211448a093530862060c3e391472fd61c5430f87e088e3446439e8e6d1cd6423c06b97f9220611c440588151032453c38b843918ee1104228914103061f1cbf5885d91e621743ef4c7783460ad40378662918f1a0c426c83b0e73358c6a488451ac111c68479103007a446439e8e6d1cd6035cbfc847108821174228840b2282451c21681830e321ce48a7871b0ee215548a6852b125624cc44a899108221b96372878a8e731c640c1842d0c3e1f1c42697ea88e3423c01e873d1cda39ac15a8471003a01bc0ec956d08161dc48a386ef0e0a1c6c210914f228210e43f140d7aff21934330881301ae117cbf881ff08e1035e40986610c9a5fe406b81ff08e915762b0852b059f24cc4c8878a81af5fe488c908b01ae5fec3d997f90e72204c88c912722521dd4bf9911f06de4efc890803f01ae1c4403a87f50e961edc1f991232c3e20ec87f97ef277a31dc4c4898d059e258c99388c70f4214ac99e89b50bc615744078ae0afdf0d241988fcb2fde445a06bc8130e724efc89091270e9604b40ab81631f961ecc1ff80d72c3e0d2487f57fba1165fec3d99128aff7204c39c93bf2242449c388803f2ff55ffe1a393bd2ffb4c6413e57fb88060c8c89387750f1e2634993852b267a1554b11912aaff30bc416f9118afef080c60f53bf8afe4f8a71ece3d04f549ce9df8510a3ab0cc449451c7807e44bc498913ea37f03ac05e823ea1d336d42f18dbca1c7006c00980a8a1bb450c15d911ca16342c493990dd086a109c87150b1a16243a48ea8431237d43a62148437238d42c685490ab085642c286ed27321ba10bc8745273887210cc2169272afeb04cc7e755858036004c0524913ab0a244c1a583351fc95fce22d881305ea11b2bf8c45f2c095fbe02192e88b0f07f42c380acafdb22dc499933c8343060c0d057eb8f8e1042bf4c717087200f413d57e78e7a205422f840aafcb02e43ab80ff10f223429fac8c511a60a740048306846303e40e08230a7c71c743b8460d8c1a4f8a9ecc24f27e9162e33b93d888371a2c20d802d0126162abf1c0612a795f860ac97df841a08fabeec1c90492041c11f541f81421a2c29884a50c06015c2c581a50836037ca0f49a786624ae23f1c1830c3e1f1c0d089a70fc524c630f87c7126153ae58094eb15e15f6e2a4858eafb300740118124acdf59bc4ab418d883a4d1c0c681fea4a310a492857d78312085abeac1c127d15f4e0618320a92319c435c94910b315f464428146ad935b241eb83dd19715f3e1b4931caf9b0a4464557cba9fa1a043f957c981860c62be3c61b0c2a06c2b47c681034e5a3abe2d3832f871f3420f577d838e308c11f817d041a4fbaa01d569280620baae6c7070e5e5732ac7c2ef03ee0292ac6d421033a255c996c8a10435486e0098124a42f563cbbe52158f0a0c7a839c10d271941be148839890e7006c15940d78e2241bc17a80d710e3011c06dc71f0515035e388803b10e61dd43c7898d13224c5c99388711316035c06d861d0166418413e819d2b1a411a439c71120e64d644395073a42e41cc01d80b301ad41be90d906f242a1dd4059803b26595f0602f837b0539563ebe0958f06720cec818558faf82408c1a2958eaf830d1c1a4833d20355df6be0977d1fce0d2cac7577d86825df2be0d1bb1fe60cfc8e857bfa22a422430f910aaf7b0b6ca5c57bb8a0211babdcc7fd08995ede3c2831aaf6b0fccbd9d64b0f755ec60ca8cb4aef71334bbd548d927e4bf4a4657af831206a22fdc10f0bf55eb632f823e82231eb408857ab846208bc32086430d3a1a7c2e493dd10795ea600a801108421bdc15a57a7810e066429657a5917a5e8e496852aaf430054009849106aa0c7c37e8422af3f00c4383979d8aca14aaac4c2092b1132de3088cb6af371e1c18e5799832e189ab4ec1971969047608e969caf2f119c526451f8a3e234abcac79728c15d6ebad84f109ae3702badcd8f09ca368aa30c60128c15d366e988431b6559fe6d488431b212ef649f92fd1779335e1f18cd6abbf22a4ba689450c72171a969c7ef0cfe4b4a4ffd5df13fd17ee12685faa9f7199ca7d567b842659faae4c6672eb5022e0a6808aaadb1a2cb3d5495ab9252524dbc787136d3b968fe8ee483c319dc0f055498c2a55b2001c4270005526e0e69548895300dc254530589e2082c07a85e529364c14ab257938f2e20f2bc8c7ed26ed5e3e2ef85b0ab6f1794bc395b6af1b13742728d84af17177ca49578980fa50fabc3c5e528155e1630085b0af0715242c457818332524a7d1c5e501ea19bc4cf854512d6559449f8fa2aeff17946f2577d86863faab7ad2672dea0a32bbdc30d07e20da2bbcd64b0f7d5dde30d861908411ba637487de862b0c54065569d8b365a72bbac76b0b19))))) (q (q (q (ReplayFast.packedGroup 6 0x10342088e81081d11ce63b84512209104673784512eed103e40c873d18ee11448ad440d89961cf4888915b1cfe3a0482d803d08a2347cb0282b12c1e1edc2058f3d06de0e6c1d3801d00b246048bc913b23124ebc2b081370e3202e42de918b01fe549c13a41a181b24224848908b08a2068484e40b1aff2035c23880d901624224845909d099641147228e490e7a347c389840d056601940388f1b0cc600d440c87b70816426484b8561026e14ac993894b0bd21ecc84f440d8342115c84a871306de0e6c1d3908d213e0cc44d488d326ae4ef20d0c4cb208a1cf4b0282b12c1e3c6c1b7839b074e0164846909f0f6e0cc484c81370b7a5f92058d7f901ae11c406c840f0e7a068442380b10e361dc4206960f2ada11ca206c8470e7a1c6c3b886830f66132ca0987b70882115c296840d06de104482591092226443441d85bd10d51046216854b2266213489e440d85660164032857b0066221c42a885d081a4134899839722791036216818304c647544578895081a104417f86e71095217682591090716440242ac85d0a96412c884885522252176826913310aa44f22bdcf2d1e5e3c642a5c42d10b914b6423873d0e361ecc22b84cb0ee2504c3db839b056601942968f371e7e3ce445a8f0c8a5b1cf415980710036115c22e84410e361dc4a098555110e14b42bd854b119e38cc45a8e828a97117439e871b0ee2152cbb097e6910f44348b79059230610b41cb883b19f914b6296916d22f622d482b452d80661c442959327129614b48259113026e17a62de85e88a5b24cc45b892b112a060c2168929081a0c8c23b83188163068442384cb0e7a060c1318b270a5a3a1488a905f1d0e347c205803d0e2645f428e87b7230a221c7a0805b0ac214ac4958933112a212c45b80b1017224a489f832307360c641588477088225e2443c73d2c0a019422b82b306de0e6c443452d964e068442384cb0e7a060c387893105620accb16844108ba006c03297eb11e223cc44a893326ae22bc2968e7912520c8c18e87730f1539e67308e5d1e5a102c01997bf0a5e442a296c7c7164e060c2028e7923aa412c884838b0a5939e67348e670816471c89a49318f8e211c265818306de0e8c1cd852d10ba399c734873d1a3e102c89a803d1261347e327845d18ed21768ea8777066222bc99989a9060e02e482a452da096442488087770a59211e39e880b102a20645938a0106de0e8c1cd888710ba11040d1960f00de211a443cb27222a45dc89f91d5278e26a242ec1830f8e2174bf54847964e060c4678d1f0f8e21744438481108e440242ec70f10b9347e7428e870cc5280640c88150e7a0ac4159845d00e22802593c42d08624452500c9a30cc6273e352882e93471aac41748cf9cf639e433148b5872e21562de88b48343068442a48599cd621648b04887882610343e384411d0a3a1c63b485988f2120489841a189961cf40c187050e3a1c6c8bc918b2222416c21c87c703420dbc1d1839b074e45cc89d91890ef614b605c848106164de420941a18872187c01f818305620acc22080652fd63cf4478889512662164457852d034201fcbf4485589961cf40c1911120b610b442a87710f661edc3419413231246042de88872c5a45cc1cb88b59076347a443c3a322e620ec435cde51b8221146f148558996416c7408e7f0e7a205440c918b18ee110422e84572fd6067c8b9885506de0e6c1d388cf227646243bd80b909020c2a423d13f1cd2399caf08c771342110444a97ea881f449c23897f901ae21ac88e80d921fe10b42028847081e44ac38d846d08ea11040ec81cb08c2221c8ea8929222e0d2424689951f95221e216803d030622bc45a8895110e10440d087c50c3a1fca207d7f908e2035c06c90ff108e1ecc89487750e2621ac88e842d134622e49ab878d06920cc47e5840f222d268e06c90ff108e1ecc389886b223a10b48ea8929222e0d247e5840f8f8e44a43ba8183081e11dc20988f3118f4d5c3c5440fa252103c4ca9681118e447a423c713085a060c405881522561f1c3ef89a126e2268c44a88b5139e5fac20991d5125211dc88b8323069255dc7e59129132a447c41d84d3108d21ae06c90ff085a00f43d99129094e449a3f0c3471251129e38997fe81b321ac3f0908b094e03623f0c71f0fc2036484884512f520a2a3f0d32510d61f84846847f0996411405c909d0f661edc3bb8335213e4264184838f0b7a4ce446986d912ce1e7a3f0c86b094f1f84253486b8e3e2804435911c94030d6c9af486b8e7a132c99287b310d63ad4159835d06b60ffc0328fd320a644c48b48f35025e58b48b0838b10762bb2435c71f07e64d7a253c71f10d61cf43b887b7094e4c6cb1c85b4894f1ecc99284cb0e7a10a4259840506460d741ff83f305620accb16844100ca55b42538e6b12f2280442a8219119e3eac7e687571fbd28065008b269cd711e423f913294032f1c55d8fa7175921ae2148a0108da11044bc8855119e223c191835d069e3f2c88b9127016a1ddc18447e1902a1f844354a0188ee11e423f911f222e0e741a78e8a90d71c7c1459353002200bcb07886a8fc3205438f828b26a64d7c008802f009a0d3c1ad87e110d744ac890843112611f86202873d0996117422b82b3048a129c1b7886b0fc2458c8b3913113623f4a3f0c4290fc1) (q (ReplayFast.packedGroup 6 0x1ee2179c2f30afe438a89ec01b01d544de0218935a1c603aa251c33d066244b413684a3126a00d4389949d0f661edc89e91370eea1572a4ed7e104da128c49a8565059600d4389852b126626444c287550dc21e2a372c2f1102a11d2251c3232e725fbc19e833106923f34bf38035293a541c37297f12fd222bc44a843906620d247e68e692fde5ce419184cf08ee209cb1484a3225d58a60c196288dcb39a438984cf105a11dc251912f085a060c13d88af117222549ab86e50825527619197392fde0cf419883491f9a5f9ca4e81d91cd2013c26797af104e4eb2bf3c5211cd20b2c15e97fb2272445c38e82670e7a133cbff92e3105d527619883491f9a5f9c84697391cd25fbc191949d2fff013c31685a90362062441686b4afcf0cc41a48fcd067a44b473487132fde5ce419197e7085a10e4897913f105a128e25184ceafcf013c01a83232fce09eabfdc2cb057a02c489c57e7916e219cbf38081025a013ca5785ab209a04dc89b57e780b641344bdc0bb12f524d6bf3910a90d30c8c9b0872326fa5fec1719744810f24d44348086aff70b8cb7e5773aee63f4c7e683351fb95fe68809111066a441abf8d13f0662462abf7ce67066239fabf3d179066244d2a83d50721195f8689c8331230d5ce6bf083472e715f8689d832d22cd5f2e3979154af7f0bbc0f98474901b1c244068750af53206c40187ff08415e76171931aaee75dcc89d833322cd5dce1a5833722615d16ba28343066e44b2ba2d13b06524532b7ecfcf1fba0cac7e6530186121c4c98089a6a91b03d410180d307c2051c43e887f291a2394b7e49bf822626faba1c24d1e2d5be60f296f7a866146ab48c4b72d21475626b820b23a95896b128cb2aabf0154aaf56e781d216cab52c10d2bed59e612c8255038e51a2b1cc6bb032e135c25c8cb4828b01ec2f18144ac5f5044331561f8a8a178c2e35609a88a189266bc88519ad581642188411abd578641f8d4691671414459533d87aa4cf2ae7c4c507a6146aa93c1970c6554063f6882ea9ff1aecba154f9832a254410d54ad8a0a51a2a45c6bb032e0872a43c4cd106151f660d821aa85b1e6c41e54138d821aec3098209113220844c7540d80f651b29ead2fd2975093e12792f0a79f08440e3824904814efe0e382491ecd4e2e1eb851aa6f3071c1248c232fc24fba9b8c93b04414d461a18f8ca67b034c0a553398a36232c05752cb80f65be28eac1990c4d471e0869678a3131d3c79d51858d1233a229ac535094a507cbd7486d90da226a29ac6b10c0614d407285aea30713bc3cd8821107946063448590a2fb1c8cb59517b8e165e728b7d35526664bfc3708302a2db48cc90583872105456e8ad9195058a3e7a8adc26d05963e7a8aac29d2b5e1d4a894c5310b59448ebbb92990fa61ad2837c3d920dd0d8ea7f836308f9448626e84d71ad5425e13582690961417e17781fea0b718642115057a90e25027d3c1c7047d3cfe06281249d6b3f3c0978f30988b3ad479f8c4509aa30a279fc4d309b630aa06ac56501a93c660e492d69d6b135cb7b4e8b866e46722bac57500ce154a680cd09185a13a46804cff89020e142218cfe997707149e74cb9997632e2742c6070da132ee74293a119753a1623e8841197924f63098899114224f2741c16702a208fa73cce792a0653e490f4e79a366474419591a09cef19b4101819d0c4d3996a2088bb18ed0b9e173888e9bef00b49c896a498f71e94a564c778d7639da60ec4c30d72232258ec23b2c5d2c6e16f960e963307ec0f586629617002417f82a0940300d4ae79397252d26a61ad82e4833f5aac22e819e92f3124421149318e260d24ad2492986fa1e7a479c1c704963d9a443c887161523c627b97b0916b082425f9690909b08444264887910e2c644218b1c8af715ec34c4887a7422c6c4208b1c90d731eca4594d690ab0754381484d8a0a4b2a423c071056508c626d851b119608c240cc6550c361aa412385ad0b62013c08946e78c0a20cc41b947d0d5e5dca36bc827099a20ca341c195281915ee113939904a115ae45593d48a9719bc2a285e10ad61b3a296c0e101d200b2239c1d308e30904a1682468823147460e440f89725d12206d38b0605102e1d8873d2641068630b86190d521aac6fb40d98e3a150206bc5610a5502c6bfc80d708e2036405881a1081a14b4208840b081e1cf440a881908e610e48af8e870a9511ce73084728a97114463b440f8816103c882845108d9103e208873d087211d423681cb08a239c48af871b081e1dc2205c57b08da15ec20884cb0e7a114422e8e71220a41443db840b007a1c4c8ab91550a960acc00d80651e66158409b852b12664c9c45b894b125247542f48323225e53148ae454b87360e9c2a5457b8822132c39e8815103228041cd83a7139e31dc228910520a2152e897915d06625822296c40d0342446c29688152256036487f843904d615ec235844f0eba1ecc3b2911f225220ec2a5457b8a5a205406c90ff08ce44ac21c875d0f661d9489484a7223a09ac2a5883b223e122c28583a90a1a10740e397de8a972924a55452d81b243fc7318e650f6644a43db852d08ea11b40e5844f223e20ec2a58739087244ac38d87cd2f961dc22a5c6870dad129e01e8433094d14b623a846d0396103e34595010cc510360d080d9224e) (ReplayFast.packedGroup 6 0x6065a58a2d145e199433b8add19c61fb49d140ffaa1e2f0a07dc1930332515c67840c19972210c65e40b18916107a038c84316c500ce1d38e38800b0604019833706560cd40608323000a5fe48b1979d2285001600280711fae251c98d4071a6fa0a1439292cc800b02c48818fc9221600142d5910c800b01c40278e611cba001479682ef0aee03ec87f806519be02a40fe85710cc6117cb5e40fb85de100c94e904b009e15dc383877701f625fc07f8555126903fe02f872f01720dbc29080ff054222f4462933712ce0c2caf99113075644244068481222a4414390826b0f9a592a07fc72f0ea2202c177844108d903ee825805f0e5e02e41b793552666258c150830b01f657cc88940fb88ee0eac88482452b2613a42698c62800b01c402787070eee0014a4e40838e561d544bf93550712097a002c07501da02e402d8137000901c63838777025a058c0a8816b1e5a412c88680b900b600160029113071e16f495b887b01fd0016796904b0ace098487f82d700b602e472d8e5f1cc239741d387432bf60acc220845f08a2117422b8071220a442442e86630902199418588cd11a223b49c9886510f203fc07d85bb04521574371872d082a256400281831116077c041455d809e398472e8751101a202c88a87210c5611d4bff956d0a81098639782c50eaa56bc97f40b1816209847e4910f0aba442a495c7350b7a03fc3cf887b92ce21ea2aece611cba1ddc2ae857e90ef5c9c150457f809e133c0758827253d157688187b7221a04b40a8904b0172016c3d99113071e16f407f8877266e4e3c18542618afe451cb4b8fce830300cc19b832b01820c8c6a5818104c215742bf8fcf209a452a2bfc2e305ce0a147ed455d806e1c443bb9103221e1edc2ae910c84c306046a58033066e0cac0608323016324ac72e8e6122063f24796910f05de010c0b185770b0e100c94e80b1015a02a4032857f1e3102c63b597bf016106066a58033066e0cac0608323030215542b2855f04c224ae4958285263a011c77d492b85c64c1a130d1031f923cb4130886985de44da425c68126c909860b1816b1e7106066a58033066e0cac06091390302440c1428fce830344e46a58181050a00cc6a59139030209841b78711066e1ddc1918869263a26a47f080511df63edc13a892b26aa258c12f8fcb07460e9c7ea84251fbd098619b832304c20a1498e89a926be004477d86eb05663f2c3e2c2c51f99098619b8323050a100c3e28fcb0e5e0e1c7d581571df600dc13047c58f8a3f544258fab071e3f7c3a187b52c660aca425c4572be91f161c2838d07163f2c7ef95ad1f550b3e22b95fa8303030401983371f92060487f8711059e0dbc1d183a72212444c3e2852b006e00fc796908903e6337a3e2c7770823104449542cf8066030419b8fc90e221ddc3e281631e5a00dc167917a8f8b0c8c89c84028823258c212418181821cbca2781811e5a098616291168303513c39780c100660cdc7e491390e961c443bb832302c6010c201836f253a412c0759585030207cc844418180be02e4147851d04c2104429587c512564d5442592ff054206040c1915908821082a4ed4af2095513e0608033066e3f2489c8323005e00dc01f8f2d2112058c07581f32b0944e601980c1227200dca27949d05de3cb2a4ec2e3289f0cac881930785d23cc289cc0330656030489c872f289e0b8c06091390e5e4c1aa27d10305a64462983c2d721fd4a760218163295d44e615c87110eaa5e8c4c05135809a25ea88bd117130224b48bd51178e221d526a5c03306560cd406097f922860b8c6a54fcd8e5e15943888f2fab62097a6a5c0c12ff25dcc02684a386464c72019cd4b226a1c4401980c122020c8c4348fcd05d20bac79784a322713f3689f87110aaa4c749af8011002a014402386eb0dde1c7c8468f2f2272187c13a892b26aa225494e913f1f9a0b1488b82b508821144b03912e9f9b4ddc6444275807e09d26a5c0c1220209ee02a8323260d00ce060910100660b8c01980c122020c8c13d82e7227109ee060910106465c8c13d8f2f01824404191931b226a159484695831f9a5e7c4959355263a00549b0935f227e1bbc30f8d4b253b10c489784210882114488b829f80ba1cbc162829e9a97557c6a540338182440419197452dfa013498e832301824404ba296fd009a499c89f870f04f63cbc019929d0e3e1c9489c91350947128c8aac03722f500ce19180c122025d14b7e804d04f63cbc8468033226a5bd4b9440338646030488097452dfa0134933913f0e1e00cc251c933130a128a826c71f26f9128e15c82d305d6445c89c872f0aca1d52019c0330646030488097452dfa0134933913f0e1e09d42b282eb227109ee060910105d20c8c023931c81830c8cbf7833d0e260cc41a48e69225a3f342518f2f0086058c177840306de15dc06080a9015a022c02c806700ca07cc0fe8663222e541c01e857f2fc20afc397829d22aa22f440588b104f610b42368455225d15fe3d995b28183010c896816306460304075457780c607b405240c18aaa44b417781630646100c1b78e692fde006c06080bb2b0a513c82681ed03e607f405897e1293a445cb5e82db08be198c2ba857e81631ecc2bb80b10cc60a3cad9d7f3079915fe1b7874b0afe445ca4ec2bf0e5e017cad9457f874e))) (q (ReplayFast.packedGroup 6 0x281c35c89e30bca03d482c8a871f4618045474a8793c6179407a8a070456080c31e86412aca08bc41d8aa884571ae410185e501ea577c5de822a91e70224536802700422a1c550824b11e63f340924a879552210c54353ed8d7231e29c7d3730181022604485210a4a5d8a99bc521003200acab3532b84925a92735c10d1f4d2b8603d89ca81134e8c0444a258c12039c2da4089944a022453d8a5915422a3c33785e1140e12e410486b90d9e25b4472938f0441296642288411549293e1ff80c0949318048944a2581124e8cb244a1f877e0492507d1611cd6454a4ecc5450bc25592044c9d9274202242908a8313d627f4b33959d14fe1adc33985210412065c56f89bd292625b406687d711ca087c259932a94170304489d6711225276604489d9151627f4290959d14fe21f451c49e18c02532a4ecd6730d1a4e840448a7b004e00844ec8a4f2cbe4cdc507812304aa58320efc6b3105d02269d08a1f1416077c50284b9011227bc10584d714f659cc4f080f5045e4bf448e8469144a0f8c28d4a1f83be02245248a1f154a1b24b2f8a53140a29645214a8dacea46e252cc2090972518c486889f27d646e435d819d2e1929269d089ee943f092c9784a0b83be4e8450a41df83be282c4218a1e9417282c26b820b1086599c9f694cf0382119c52c4a0b8112210c4fa41df8d92022442193ed141627d4b33965f199e29644b5896d09a6241c47291ef1491022653d942727421b2404481b50c8606ec4fb81df14a64cdc5498689152e2a3444c889d1106225c7ce84b90412270c3eb9665105e46e45528609103a033426c9413107a278451dc5bf0289077e9d089f710864fb444c88e512da599c667408983be02240ef93a127d619cc35c86832cae28ea4fbca051086282a0efc66d0c3a4e845708a052cce333c4b793ab03be59644fb543b8a420064015867f2acd509ea13943b27da58e4505543b943e509e0ec8843282e515450a541783b251544218a051ede4faa9f6c5212b3a2a729f5c5212b3a2a5a044c521003200ac01380212b3a0222998c20326625122438c82710e12a4e33f88032d092a461ed851a94f729ec9d18a9315214e8e3029664a71f03348dc4cd98d0218c2438c6c904223362176c2ed10e14dceb9c97f8a66f200c36481d32d094c1e35586a50cc5026e04d817ea5ff1dd4977c7130f1a4c64ad552e7afa21b3a966c4bf2dd91e8e69484d51b591e863d086e10f4533ae38d8ceaa5871ae4b2d52bbae16086a95bc6590ca61e1c18c84970d694ab61ad9360a5574f0c9b285210e054aa61d2932092571dd449547098e12159413a52a186aa1244b435229827e0fba90dc2e92d4547be25e92bd033a4fe277dc1311df547560d880112435251eb2b8946a2f71db43dd5163a78a50724a3c67f128d451ea9c828aa2733d2c1609190a22f047ca2c46e9a9fe549c38a86e8a09b1ac42d64fdf83764aa27edc1c704924ab27ebc1c7048208fc086850a9f9b071c956486f8d7619dc4379526996f093465b4fcb833251227b7c4e5145d162e07a85e30a8a06e4a44858a9e3355749334e5f8fae3dba72dc6bb18f138e611d81269a974dccbde4ce78406270a672c4bd04125344a314ce3873e5f22116c2030b3222ec1164cd58c365432662c6672b1132f607280d8969b1f6c5a649938ffa2084a318993107932e695d84b0984f149c9634c258f9a4a625e1c37710792f069f292aa977f179ca4c4b4da84212f40ce922895c74c6413c4ae190da226256ec7670f8508ae115896b0c7a1b3a466c6030b6111fe14884e723de11fc90245c585222332060c5c527420302517c2030cda5e624b8c76b2a610306060800d12e22efa4bfd2c3169125c6060847d001a589a4a9c67329ad251eace87ed1eb250ea49ad3eb088d23b60fa81e70cc523a64748cda91a30ac4afa82af0df2004496f48cd89ce4802449c7fd2fed21f6a318209097a243444f8c7690f71bdc3b8485d833a217243cd361106d219603c89ca90bb1aecab545c58b8a030423e800d10822f0a396d4b70a351716060800d1781117635c895284c319cc03c83d90bca03dc0a4887d110624fc4b885c481830304130846308ca11f422e93df0e5a21045a78cc7184e339c9e98ae3178601ec0ca81e5111a1d6ca10955919e11cb69ef8b4d198a3394612867727a62b845e0807b098606540f2888d11ca1d6c10d80cd0c0a4ed42da8cef0a4e1aeca93445d84c2119423180c108ba33dc5a78cc70e5a19ec678889317851cb611386d288bb11f442084e5198a2d34113847d0e5a2f0467784c3082b1aecb4e426181824e6423793a1018108a633691d483031ff40e084dd096a208407fc40727d903ee9b193231131030623e942708ca11a422e80c1108619cc6638ccd01f653d4446875b01fe098466a40ff908603fa060c47d284e33d423e81810eda117466584df0ffa330c1148bbf0986535c20a888b111a03047ce88e507ee4fe4aa740ff837603fa406c2030c4d1cb6a0b92ef27691b8e95085c28b77146c9738cce8abb31dc44b88e527ca241c48f844709060dc428d4481adb6146a22ec47d1696210c5a744158ffa06ec26194d70617222c44693ab27ca3e7447289212f724fe4a8c851a84c347fc3eb87ed29f633c20c0cb4b0cee2b74671959d0fda14dc9e181808453064c0cc945719d9) (q (ReplayFast.packedGroup 6 0x3adc09b8e371d92573406b494d85ae4aa22f5c0010f6a3ada1ddcdf9006a0b2ca8c88b912ca22dc433870d00023adc1dd8ec50bd61ed476645eb9bf200d438682cb2a3222e44b2872b2b750eee2b3808500b6017471b80d79d560b5c95487290ea900066fc83bb1d8a050401a82c72a3222c447088b912ca22dc4a688690646000476385670bd61d6442283ee800337e41dd8ec5006a0b1ca8c88b710ce24cc1e785ff10d209b4764836701ae3b0c00081d901ce096473343bb9bf20f3cad78ad31d8e1ec46fc83cf2b5e2b4c7638ecd2c0e04d41dd8e36ab5f0f3c434826d06ce37e416380352a3222dc433954f1c6e56bc76387b107773b1c6fc83bb1d9956be16380352a3222dc433954f1c6e22e44b2870d2c4d287e39787548bff37e401a826d2b5e3adc1639519116e22e443389652bca582c763870d15a6553c2ff8e3705ee58a450f962d9d5a3b32b14c86904da0d9a569c86904da55941b345ff9bf256bcb058ec70e1a3adcaf28035058e546445c8965116e219caa78e370bfe589c70b813b15a6057473356278eaa1cbc3958eab143e3b322ffc5ff2bc958361df8eccac173adcaf2960d026a38dcb0583bb806a0b1ca8c88b111c222bc9aa8869064657cc5308eab1d7e0eec414560d9d6e5794b03960b8f623b32b03c035058e546445888e1115e4d5443483232be63aac16f873d07d20dbc1c193211c6d57ce1be9718abcb191c36845eb8282159c2f555afab5e37e2addc6190c2a1d543a982770aca202c7678ec30e421fcaad7c0352b5e3b1c165951911724d5cad78ec71d9221a419186470da21ed44cd8eccab5f191c3db86d0aa3321a419192970e2e1c3476795df1d8d512630b861b04ce019401686ad0d52337c05281570195268ea248e6690d321a43eb89a290d33b3c06095191d7a133cad78ec90692385cadd87132bca21a473386ad0d56186430d825904aa11a42338403084214142584869abbe3b1c30c86150fe61c8443455e582ce399a434cec31d921aa42d6816b0c021ed476687750f162634993915510d237e2aefc6190c2a1c6c40a87f2ab77191c9eb55b383ee399aad7ceb701820cf476455ad8c3e393a284d7c1053a142471b558f86ca0302ab3c0430ca2191c05580a502ca1622ab2c5650ace3b0c2d58ec4aa9f016c09a8084aa730d9c06040018c2a013c06c85ab0aaa3b140a08000aa4f012cbe3450984760dbc28441ab8356399a0f7c0430c2e186c05d96fe8357185430d81ef0355546ea8c8ea5066a3a32a8cc347065a3b22a87c6472d4d17a609b85e8925704cc495479f8e6a571cb93879eaa1b0c9c8184333866654348028335203554361a58337243d0cce811922706664962a83d50706760d0c19491aaaa0f541c7f983252025541e195833d1fc92c7619d83431d49297e58e8a5f0476056c2fc8254a9ff116422d930694bf08ec0ad8a5f04a9174636386510ba21ad2a68c8411ba5297e11d815b0da9280636a825492971cd450043058ef60e2418244a184f2297c940449f8942127a495c05f125500ce16c80328bd3035c2b09327129617a2495c395016624aaa65d03323a60d2494545718a9215c42ba85ac943f02ec0a985cf00d6287aa5bc7070e56266ca3587549a3f198468f549d871e5f92680cc451a0119d60208674a91300c4af2499389d6264aa27c66d2a4d035e38880d6a89305b4ac749a78e26269a8dcc719237129661958a58a5435e8495042cf877a0b3a058c44f016150ee0a696b8a84f19b4a7f47e188661f8263dc5a118f5161e17a858684eb1c5413a482985be58b23eac8290fa9486e023921a81930324bcd5423acd2009a1eac3db07aa11f2772c0271dc9003e28e800ea82f19e431353dd8d8e5d62001c32d00054e8e0739710a70b19cca2447d5900a1f52783c8071e0d4afe272960aa37301042974fa3a7ba587a66bccd7133d2a3e26296ec951b071c04b8a32950f07041164a83808652ba53dcb63032e2f6253ad21714db0db40604a69808602fc0b280ea94c3145c9c246758e3219d413c403380ca00ca1dfc3bf2b59297e389929694b30dd405c9602831f124c0c7930a94a70cf41a18fc89497429c7dc90af06860302521d35f263a1bb4009831e946b1c4cad54a21a49e46ec21690d894371a2c04e81fe8533214c14c4a15877256ea10ec8431b09066ea8f841d22a5034635d80d103360872044c0f909c208ba013ca15004e022436b847c942b0c8c5464027a746009a36ac6d50da21a1c128402794b2009a503c60f0ee10226013808914ba210453a4a05acf254b24fcc203045d278636b80c091e71314a46402793c2009c4798aa493e313dc3fe92bf288123ce0138a83004e27c450a88f3140a281c4fc8a52940f009c4f88a1511e6119ca0b89ee93f34facb2a8a4293e3009c4f0808910e229a24f3c005229927869d088f293ab1334a8d40a78966086a015c0f90f3613e4aef97aa804f23ccb39802b0032009c8dc86d701d500aeb39808913c2297c4fc89d50d96006401580210aaa29744f889e72876029c12c807b035629840cb8f1a93e31ae44cf8977124e119c2348a351496288426183e30a36137c53a49e381ce5dea479d6732746022453688f310e2286a479c9e311e627c45508a7b0bca03d40dc8a070406508c56f48f394f6009c01088f302464e8c50d82551542) (ReplayFast.packedGroup 6 0x155ea5385570cce19b45c74ebfaaa206b275ec6af2b2d3aee42c91509d6f52bc008953c96b3225c31e93d4966f2cdc66d8b5898431f5c4e14865832a219249ac4e7052224d245fc209117e3082755c46714a13a362338af88a8315047ae4e6788ce34b2727c19d032a2dda71bc01328b5352e0e58d4b08c1385ebee8fa48fdf19fc56a87ef103537e60f890b086c75f3c1b1484f8bc2213a644c5e529252eee0cc8bf097531eec56ac71d0e364d92569c3cf079115be274856f2579287e968894c93474514161917092cb0054054494d8d72267a499c0f30e5923a615184608a83150490548b7a7de07fa434c26f05f64682384c7410aa51bce0ca94168c2f0e1c1c7920e8c170d9473c80c08bd7485c060458f920e24722b7c8e91219150616591908a27186c82d45098bde166ca3d9400895f1414a4b44798e265ff43c743558476057412a427d87625f2213ac38307d108663ba93c883df1aa430a88890af216c20d7c3790add06ae1aa80c0810b4f1cb014049819a54e2000c6a9035616cc0008e8d0092021417482848357000474680850e4a06bc1b0937c82ab1aa42d8404980023a3404286a900920bac1429700809337e40248eb71d8e0b340aa8e1703560c8c7648707035e3b0c2b2979f126626444c293490ea906be0008e8d0d521854bc2888883573b1c0aa80011d1a4cfc35485b282ab012475b8df9059a00047468085009a0d84ab282852a4e0a34933933f05a6393c3828ecf1d863aac384872f01af5d3c3aa40858c36186435586ad010a055425740859d7a012475b86190c36108c75d80851d7e144c23c80d703de37e40008e8d009a0eec76382752aca363206bc61b00023a3430a97331c2e3af430c861b08463aec0428ebf08f2393c10c842917a1021630c861b08463aec75e80491d6e000474680850882035c70b833f08ae3aac0d5804700a237e472782c1043210a45dd827f175106ae70b80491d6e000474697cf07760ba47638df9027600c40d540d783de37e40008e8d1d92013422080491d6e0eec22b8ec71d560b34383956500ba1cbcad893f0810b186430d84231d763af40008e8d0c2a021470b804d04fa10a421580d71c9e06bc767427d810a385c0f780011d1a013475e80491d6e0eec28c827c87770bac06d427d9bf23b1cab28d3f04eb1944323858f0b5616420f7c0011d1a1aac90d8834810b01240008e8d019a02146fc804705d25f3a042c0cd0c32186c2118ebb1d7a01240008e8d010a3aac0f782d304ea0da4b91427580923adc75e833f019a393c10c8369177507be0008e8d05a6035a042c03100923adc09d8ebd019a186430d84231d7600047468615010a10a421580d71c9e3b3c02881af835e11a4a7b408580923adc16080011d1a09d40f78ec70e5e012475b82c100ba3b0c2b2808510c6399c9aa850884eb000474686150e3e09d417595df2d663b0c64495ad1d9d09d602480011d1a07be1b4933e8357012475b82c100ba0004746861527e2230c43380850aaa15944448ec28093000474682e300910556210844f095901260008e8d00920d74354970081af000474684290856393c8be8ece8093000474682e326360124ac18e1680931aa401ec0cd0b65000600081ab1c9d000673380d7007a17ac763870d000207dc0aa82ef02da02b42aa80491d560afc39795372a310126000816d03ee0bbc05685eb10d21ab432886550c8e5124024858907e6182caf7825708ae091a0aac00103ee035c71b803d0bd63b1c434826d1d6e0d9c164804302c25464457935502aa3aac16e961082ab1cbcbe040d7807a17ac763800110d209b40aa80d71cce07dc13a8eb70592546445c896506ce010c0f7948304ce15542ff8eaa84eb00040fb826d10d2055403085eb1d8e0c8c32382ef2b0a02b4ab385551c2e09d41d683a51d9a3aac15f95a684eb4c3c09240d78002035c7678061007a1854024949f0aaa268c2f58ec70e1a000475b82c92a3222e42a089651d563ab416e960c82ab055c0a6836681af00041dd80d702aa399a06bc3bb10d20c8c01e85eb1d8e1c3421c827d116e24cc00080d70c2e3b0c13a855f1d8a05bc7334617800221a435686a90c2e186c02485411d56099c03280dd2669035e1dd80d700010eee4348323007a17ac763870d087209f445c896507763b0c4a68a1f1d5515062f58ec70e5e0afc000804911722594457935510d209b430a8eb72f8238dc37985410aaa17fa379c6f303de0d9a50fc5eb1d8e1cbc15f8276929b000402482dd00ca56cc05245ff8e1a0afc50f43bb90d20c8c01e85eb1d8e1c341dd45eb800221a419186152b2a3b0c02087190356393caef8ecf077710e4bf6827c8357000402281aa81af05b473340018d52035c1dd80010e3a16b2000c0d71bf217ac15e8eab0e7a099c0008eb70f6606822f5c94d07763b146fc85eb1c6e04dc02d86510d52175c0008eb701ae0bc42ff80352a322b5456b88b70bc25b2a4a6c86900020ffc75b45eb9bf2035c0008eb709963aac15e80352a3222e49ab886906461ecc76492f51d990eee0008eb70f6e035e0008eb71bf200d4763870d0596546445b88b910ce25941dd80d72aca01ec70b94891c6e56ec394872f129a3aaa06bcec71bf200d416595191172259438680d71d8a17acb1640d7877637e401a82cb2a3222e44b2870d0002)))) (q (q (ReplayFast.packedGroup 6 0x4a1a2a7c07b286e052a11cc06d0ca21ad42e88f3e80e301c45af41778f524862055c0ab0472043c2fe81770bf6153c0b383f907fe1ecc17385d90192282a2a7c5fd0f7e1f0408785fd02f226ac3d687a50a9e244c06049ab809a036a3e0c16d02c20bb453a45fb880208e42fd87c104ca09a41938365146228b4421847c92270c8c19380c91f0617623e0c1770ed2043c8dd876103b608e4419454f87fe043c8dd85fd06da0d94b35816104d24e342a787c08baf5cfc5ae42e59c9e2eec5944177815608e42fe974b0f721f0c1ff8401233e030443c8912815708e408785fd2cae02ac4d583ff233e4e3c4d582e5009a05da055d6570f5a08e408791bb0bfa576c055865f03a6175c35786b10486382428540ab8bfa043c8dd95db04d20994b2b87ad293608e411f82450d624e1ca869273015605f4b12c3ff271d543623a840102fa100417a94a2a93708e40878249038e553411f4239821e46ec2fe96590472576c4d583ff2cca071c08782390bfa46ecb2c95db13560ffcb3281d3056e11aa4d5c17d008605ea15bd1bb080254fc0be4239821e17f41248239271a176cb3882b68bb714143d685da8f83043c0bc80e301ba526cb61454fabf6068c4d542b784720924b2c810f237617f42a781612a9600b402685fd2a96043c9c6950d08de1db417b82b70f81552e2cd9524aa1b043c9c6846a8a9f08e4087938d049259648dd85fd02f254fc2354239acb2043c8dd85fd099e0ffc11c954b0bb6038c3d692c502f2011c1b34239899e0ffcb2c810f0bfa08e4b2d854f06c254340bc454f8f5a142c96284cf07fe46ec1b3816101ba153c22b8072ac0b5924b1255e1abc221144218d2aabc334a44208d268e731ce4b0295e11a89596e1ff85fd0f7d596608796590492596cb33938d2cd259c6200846aacd3599c1348265099a081c060566784d2099426783ff06cd596e124826504ce17ec0b381612cce0bdc3b696692cde596c551566f90862114553566995122a0441f8a84accf043c235938d2cbf039c2675659821e17f4b2c817702fa0d7cb2f9664acb3043c2fe965902f60ffc200966503a6071c23556659ece133ab2cc10f2cb2597e32f8ce0acb3058cb2b87ad021e17f42fd823f1ece091435886b30a164e1c055965915122a9c4228aa2acb35964540965b90822a7a055c017003e119423380aaacb320fc421882f0f8620545425657821e17f42ec89ab0d625eb2aedc10f005a526caed952499475cec6515649908a21046585633a27e4454192914ea38b1f2440451b1864e563a7f4cfe923620d0c8e2487b8dde21eab16c77127c61c6ca945629883e208c4175627809a58469338836ab63054c3e15513806a540e02e872f2a2546ee29295b0a33b54641e245d58a4614942ea80269cf30304193ce792a0646741938341235546768dd83352339540e73c9503068e5a22199c3330181583605f92151065582e37b875d0fe5581e05f831ea72b4e545f555e59956305c5da8a2f1685573633c971aab775edc41955b38f7e1cdc3e1483190461fa441855b18a46175c01355af8f9a1182a8cc7ad004e592a619d5192d4230cc2778c72ab371d840ed550d82de0bb43e1500982f228543df433f8d5e566c0ed43338666402419f83292a190cfe8049235067e404a804c34106860cac804547ba8f6429aad6c37b23d9569e0d6973d2a79565e3d78737294555ce37b88072d15175e2fe85d6aacf1daca515565802e00a40d8553d83b6500aa9bc01d002206c2a91c19d0d7659bca105519ad42314aa6ec11325bd48f63408f18a35f48f48d74fcf800a44ec7e7914ca277001489d4fcf864a4442529cfcf14a6444419d8fdc9f9f440cb968fcea37f010c54191be840f541c10354a786325f2499fc0c7047d3c6699f8f18a89306740ca8b8ca00b4014194833721b140167df832b1f8d3c6678c93649d1713c420a4207840e40141a48e8aa00b3f9c1989004a35f51248da4ff79fee0ca48d7547ba52e0cac8574085816a0214498545ba9fa1dc2011c023002a03aa507ca0f2039512693283312441505e0099572a7ab01140d453c98eba23aa669c20b19a6336a9e3c7e50fd61db4bd9523da78e4764192923ca78f0caca9153358e464df2968c83f17954aee30a86b4a5530cc486c5297a192430419e90a4a3ab013c06c512f8f5a53027f6c0d32b193aee0ca86792575283e81c833d1fd9216616d95f088f7283c42c8ebb08f644ba7d0c70f1f4117de34585f690a35f648ea4207aa0e46ec913832f204501de10d821f03ca00c4103820500f201dc428524192762a3a8d1d1a3098612d45f451a397ae12e469d5121a242312c2698c5486370c74064831b042a1ad2680c20327fd3116ba296fc89db43fc88484432209139e6228d0109da139c2798c4e89db13b4623500ba482402c8d183371fd9402e1a483312015490681c91d9065e48f2858c1d30a0e525a82dc3b900c2173c0ac8f0c80771c4401d852a9e1b030c0924d1d9a3a04e40a08f0c9a3b3cc409b904e98d31ecc3da8590985f31a427184e5185d31a668e84e118d13e9619780c09d9f1c341659296860f1dec1c4830682ab198c0af815102a93b360a8953c9d93345c6198cfb1a42340cb2a8bca9d8f00147ee913b065e4442762c67f0cc53b0e920903f065e47821f4c32b026a0dd452c94dd07d1) (q (ReplayFast.packedGroup 6 0x596626280c0971b21045c655bb908237a29e4c8411b09087610e8d80a38f09348e345a18b421e229aec04526ba02a29cdc5490f5d4d9ead987ae98a3080c1048c50a6131abc35884aaa3ab537c6ac4fa391364eac0d94d258be24b1c7ac833e995b460c3cd80f71f45306e3cb89f08b17162c6ef4a9d8f8616b48ea85b094ff086c60d814a91e30364aed44e78b1e5a4206cc0d9153a23c20bfc60907fe039c124817f03e6139a4bbc30f29650c56a8f81130489036618a88f112ee0362273c60907fe2894124936709cd25de984884312ee030410e84d30972508c10486b908ee4e6c54d850b1382221c1f0924092ef0874984884308ee543453f9659110e32b469283f312ee25344b8974c92ef2a6c26984b9284625ac4bb8907124e4af428d881d07c659944174cad880e221ca86884309a612e41ed851b123a4f94223829108d232b2984d30908fa103c53e9423043a1ae423b8dc72736142c4e088871776225c48394632cb14c2610e950d08ee29fc6e39659110e264ca318797121a51849ad894d2e99036618a80d911e1139e273930881b32a7406c840f08ee0874286939ba73611dcb2c84cf080e20dcbe1927081b32a7406c44e782fe05ecaca8a150f79036636580d9110e0954273539b89d6134c6e344e788ee143410e82090d725434b2c84bd080e4e6c44b896b04422534066974d0c021dac2d887c30d5e0fcc41784e72f86454a9cdd2fd120e336ca318c6e81b311dc06c4a7f81ce0ffc304972527b61efcad98a7f268316743d740d9944a039c1ff86092a1a4b343e1972502f21dac06c8a7f1d714c264448366a59b182451295950f85467eadd9130a31f241c95e4bbb84124b32478c8f1062a4c2410486b908ee1b2ca8681ad2cb212f4aba92c3032a087453f888704b221942f290931776133c42183f3225e377a53fd423293629fc357859d106620bc26793c901ce599a53fd49b0ed632f2478c8f114fe0c526b3c8411a4929fe53f950c983f182451280e707fe528caca817e94ff29fc68a88431a4929fe9848a7f09aa13bc6e34a7f8d725964a0488e5123e225c48392c30bbe12f41048a7f110e21945488bbb88ca327a53fd659283229fc6e3938b195929fe42188212d26122423e82f9144a039c1ff96e491e30c5410e93092aea596210ec21d1ae10c5618a95da8d3b092478b43158d3a59fa081c0df0b3e085408183148d3b23c453f8c1f2a1a1b2c41394230dae20bc3f587e50d3a2eec1088fcd1fb61414b3c8887212e03b408f964b28c2210c0608ddf1ba60f8406985e52fa225325ddc84318dd1a76413882f0fca1fac36b94230d721b2c53e8c5d08fa350cb2582111f9a3f6c282946122fe59e44438db31b7603b44a685e712d625b449f88e514521a745dd4c1f953a307ca864cd7899a4e6a60fcd67183e1b5c2348827105e221c35c8403102a1f0ca9885df0be2210c6928cad1ba6377c07b8cd69acf307c36b8609283200344138609283257443048827105e2054a5187b9108631bc10881c70492308c741919f1d8d307e413868d1ae2345462e86c91b8e1b5c23e8c1f08d2345444383d508fa350c64f84032ba20a441378e91033e463a60fc7fd09ea11a49df8c9f01da043c14883d11b761e6c1cc88dd11b2236c42f93b7139226ec34dc83d0c821a6c2e44a7f91e229fc54eca9d08ce359a54ec467268129fe4788c1f14fe307c6b3978d104e080c42186d71b0a2a7454d8d5d105e0304261856b079e0f74b32d3c7195929fe6b89341104e1b5c6a1847d098e29fc53e82030d72371ca2088a511ca2eec1108887019a0fe49c3c609270d307e60f8d672cc9330626284c3198159969a08c1f88ce307a65ec60927b632f42d6565b944a4d4c9d14c1f9ec213342598c1f018159666a188431ab9307e101965908d2307ab2ccdc71b0a3494bc69658983f210c6b88d15193e1ff460f565987a615aa2eec5dd004d595e08b802c91e323c4aedcbf11086302a478d67f11e254369a08d679086359a9a0cdc5107e371a478d30911e2200c3658827268221c60e988711e2e4e34281971f286f09649c7c15b02ba053c9c353418ce61ae4232938f1b8e31bc6ae81b9040606542619340a71f4e3ca1b88270d723d8441784b3102a526c44388431a86317464f820310c9526e1fc94a2a71f4e3ca24c4b31ec150de4218d14a71f1ae44218d4318ba13e4bd84add8c022b729c3d3db0f8620bc2ce93c8a6132e344218b76a43306e427094baa05f04349e68e0581be3812678cd25109a33c279fcd23109a33ba727d3a90cc523c64788e4f0d9609643048b6d1acd393e36588f104b2210c41f8be51b893826991859891e323c42374d679b8e21146f548f191e236a436b8f61018212cc5c68d851816357433994d728922f94446888711ca34de069821a91e323c4421883f1b2229f453f8dc50dae209c7b080c1105e06b46a182e5213a391423580051ef61234064952d073e4f1a478c8f11b0a31bc6058d5d1b8e512460e4be58c122db6a0c846a91e3210c5b68f6116ee2fc46b88c5d1a8612cc35c88f096db359c5f28c5116da34dc35c82030ce61ff427b93092f612eee06984c7044128c612496568bb316842ec4a2d87b61cb2489c8cb2b9d1f0606981428bf703dc2e145d18ba217ec8e7834b1fe117ee1a38349205d174682091e5068a) (ReplayFast.packedGroup 6 0x2d14a0c8ab0999b209c6668871900621c2666cccd0966130c8b18d32999b4f246ee8827286e34cc41786d70fae5e04a1385df12ae4cb466680d316da2bf2a1bc82726994f264138aa3154a4f24a19d38d286e3c5a9eec815106d4f266c4934da82a507296cc4e309b2342a225c827283a4b643eb94868617043c9df42978986065c27187fd26c606ec185418589c61ff49b1941d037603ec445888d2756260c9f28f9d0eb61c54bdc844b052e061299fc0d313c14cf627084db189930a626f954718514c6626f851a8bdf030431f93690d7617bc6c28c43033a37ac44d88f9105e1f5c98c843e8bdf177c626948d0bde35fa98cc26f08d2306296cc19726c64c8c6f548f5897223d2953cd331ada082463b5261898613146614117904e04749c8802d022e4f7290cc4b9098634f240fc81f1721436635d8b211ac20674261921921b236b46b081c7265609240868d89047e1acca0a887ea4333f6c86cc4671e7d28be517851504061aec10f889b27564d32837caf515fa59545674f3f9ac231ccb2a8d8895ef315c9578d6c908f137c26c8af6903f31ccb1c8dac813305d496c80992a7e5044bef46458a0e074c12045338b6a16c429986448827198c16d8846830b1f1c33686c10d76184c37487df103e268441e88950ef2104c0c2895e9bd7596469b80c09bbf047ca564ddd833a29ea239c50708e5374e6d68b911bae51bc6584dd1923a247c9f2875b2c113576101866d09863572094c7fd0d8251040e081289b77084428284708abb101c10484c30ab936a63b796dc9b4f20cc0bf84ce9b0b080c95788bb151d360e95784dd115535ae1e98cf299c333846b584db1a19359e6c384d31b5535767e5932318ed356e61a84d518a9348e26d96f69a0b0ff436e49838d7650a44c1944e99e31aec63b821f19df065c5b04ce189aa134c6824c6fa58a285499f4c6d81ee41ba314c6bb2b9218a40ce8c3e98a3169c35a4bc186ca26ac1b44b8d803a0714a5c4b8b86ca5afc1b44b5b840e54e25acc0052139276607c89d901112a6e6298c1728de319254cc3dd0a3524ee101893a9457480c305493b98ee2d647b94903959a2bc4b2a8afa91eb0824269858a91e34c644d34483888e0dc424148818d5a08fa43fc407254e538447a863d0c762f02436d7cd1a5d1f0625c84c31a711bce25c84c316b5162e49d8c768a9f043c67041e38372080c0cb86bb10da087a0a2c93b2cb9046ea5e811b0059050e2a78b8b03c60514691814318da13842c596688a9f078c5c681e3028605142a746dd8ed21f0a2a7cd670a9e210463786d72432138448980c08a9f314437988410a9e31ba0a1c1e3028a1f0443f8b8b1a4623c46f593d30dae4f7c4438cef07aa374426280d30cee01ec36e8d83271a03b40a18d5a90ff078c5c6814503c61f04b3893d30dae4f7c44380c1098a034c1f08d671082374c03d887f1b0a4e340768d5d0287050c0ca947c90ff136cae7943314551f060f181450f822e2c6d388f11a464f4c44393df1ba201ec1ed84d50972146c49093ab03ca06546ad47c1828a078c5c68d670f822114add47c1a7a6221c9ef94d100f60f6c37986e70966146c49093ab03ca06544208d5c8de713542718da883c705146e281e316ee31740dc8d151b8e13e4a8588a72756350c172955683c7591c0a28d151b8a2ddc0f1821127be4f4c41386d71b66221c03d86f311024eac6a182e503c91bce23e86f3267a03dc2ef8dbb0da2191ca0346f388fa0f543e041e39b8e34546c893d3110e078c25e8d4283c74f7c6d98b7700f61fdc5bb86051a860b940f2888b111a3e744729183043636ec0a5c0cd280105160a296730296078c5c58c6d1bd613942c5c6d30cca5c6c6ad41e3828a2e340a581e304a2221c0a2967327be53a44208c6f0b16374a0f1c145171a0fe40a5814503c631bc101887f1b52209c36b80c1098a06b46ae81950de63aecbae8517105e223486c87d711ee0d2421f487f98de080c26b854f8de635720f1c8410289052e0a2967306de052c5c58deb27be4f4c6e888870cee01ec0f18da71e7e131406983e10dba360cacf8ddd1ab6178c0ca854e8dbb06ec26f890283c74f4c4438b8b27be374403d8677153213640f18d8303a6141c36e83e12d0d1b764438b8b1ba201ec30291171bba178c9308f9307ee02b20f1c82109b212e410487fd0376078c44593ab27ca241c7ce89212f72122441e851b051e0be43cb83cf078e0f1411d8698829705145c681452ce64f4c44393df06de21046e9807b0dba33c426280d307c2052c43f88e5043606546ae414b8286052c07685df0bc6176c6ef46ddace605144208a9b27a6221cb3f86dd03a6141cad746dd9b524f7c6e994f3279228ac269888b27ca3f7c6ae41459b8a2ddcb398dc70fee051462e94671b221b5c23e8d43098e3aec0698887104e2ddc33c882f2936350c3eb874b05ca1b74407546798ba20845a484f1115a273441e87970c0a519c36a4145ace64f7c6d98b7727a6221c23796852b3e4e344268dbb01da11f46a180d305ca131ca3e8144ad0b141c0e9967314fa5a14b43c0c12b5f0fcc9ef860527ae2a74ad987c30f7e1934357962d0ed220bc15195af2a315a16191967f899e1b9ab39d6472cd259c6420950d1bd159a66f388431bd523c64788de6accf0f842b5566581ee587aa56c1c72959))) (q (ReplayFast.packedGroup 6 0x20bc20187d7102a5e2c3e14621816e11a4299849d0876119c0968d3319fa136c8ff88151ec21b5c2598403288616ea299c43b0cce08444138469016e1aec282884d295a377c84b9753001a03b406992e70bca332c6ab443b88d2119c05b863f0876217c5ab85330c420674261851b123e239410d80d30dae0032436c2911ba118862998b570d7634bc6458cfb10da47fc3eb83990c4251249364621923a247c9f2875b288a309c310439999f6354c07b839890bf209c31f86bb109a52b46ef9753001a03b426280d311b2067410d889b11ca23e448f9319192209bc42f48d981a613146978d530ffa137c28d9241123a248c34f8f9d110620f40a387970bc651846a6443b904e18fc21d8d61196221340ce84c3001a034c137821b113623e442fd415087d0a5614a8d6d09aa341a423cc9710fa32423eecd3d09a634ca2e9cd611b1236b465883e311e914ce27184df1a0512761f183db190510ee6948d611b120f6c26d819d0986146c48f88e5267e086a14ac4db09a6343a138c4df09b235a205bc63f13ea14cc2e9846708d2210c42386c10d76184ca7589db15f6277c57887c116022b5c4c993e9033a518c1048821037a070c43f890b121a1f743ec88f9276e227c4ae843b088e088c3bc80b704e20a5424e469baa321494a6380268ba714cc0e3868d0d92092423484670ba6142c9ce82450d5a1acc6ee800d098a43622e9c1c704921874086823f0d66369a299c9f50c7e35e423384690a66210c36b800d104e2ba457d8af115ae138c0ce8291098a1aec7e9453388d2119c10888270c7e1a347e68505109a52b40f8800d10862bec5788ad709be06741ee826f21a242b41cf9361263a223c25880152f5105560138211104e1b24304882f0fca204440a94a30f723a0c0aa85d30e821ebc37f8532873334bc6a98cfb07321ff43cd886d11ba236446d885f276e272434d844c8733354c67d879b10da0e624facccd13ea486486c8aed160a2bd426a855d08ce2bf286cc1c70d1a1b24124846908ce142c9ce82452a3e1ab435995f5083a33fc6eec3ff1bba20ba67fc4cf233e458488e8cff22a127d66668d7915ea119c261819d15da209c35d8afd13ea11a456c90ab85223f4e93694151ba135e60e3824908d24f3c36b8d789bbb204440a96dd1ba7198c2e987ba9af335e40064d7d86923f4a6bcc211104e3d8424695d11f9e3a0c7634ccd8c7e43643338ccd243235e45828af50412067463b889711364f9447c846715fa134c47a8407088e10ec15d846915b135e60e38249021a46ec11f82010d6635e4267954c9af320bc3eb87eb0fca20547b98a472f69333631f90d9104e08442828fdb212e2bd4665c19d170f20bc3eb87eb0fca2054a4995190bbe1ee25bfc3fd01812da63a5978896af0f8c1ed8c8093eb2bf426d8aec830b28940604071a74206144fa884300e12d4e1e794d296871acc411823f2582298e3278661103501c64fa8a6316de136425c807116be2d0c3eb819d1042082435d8f732cba18ec5bf8897169751847ce979296872d7c0ce8b6f0d7620bc23286b3168611cc5a98a7387ae051625c814480e32d9c43e807093eb298c5b9820909722e4433389f3105e1d3435984d509a62d5c2398b6893e71f5c6ee88ee8e9b27d44f986bb0c3a20bc3578823258229bc1e794a32a622a743dd8ab11706177c2f88797133e55fc5c3896b02621d32537c6bb26e216ec066978e94c7298c4218a6e93db20bc41b86af096627b2537c07714c5260e267800d10f209bc85540779306065c35d861d035a48645a584cf0646332c3eb94271386524c4ab82090bbe21844508a7314de086c0f28077027a3264a0c8b0499974864401866d0d7620bc23291f30d5e332c44c862311ca149c4b694750b59332e0cb86bb1932367403f81e5111a4eac472875b12de086ca27899f019a149cb7d8b04930719b435d9219130635b469986232586562429385df14cf1f5ca944a6390e21f0430e81ad13de065c35d8b4b099e0c8c66587d7284e270c4ab820910c222845318a6700ee119464b4ccb86462d2c0e98803032e1aec41791f30d5e1acc665889b134a509ca2785270e2a28942d9825906c20d7c074909d047e422484794830f2a3c6c4c682c7262e56aa665c82f0d5e200c8f993450436366406693db08ca096458080ad00f63c6a5a5c197106620dc84986af0fae0964a1393db1477255c066932c93df19b43e0898313de34bc6b484cf278a56224f7c7c10cda065c35d89831a5e35a4341965d10421364a0986230c86225c44e85950a4e3e7444192c70b665d8c512883d1afa03346bc8a3b15f5260e0cb941d03764d8c3eb8983111a20bc29388e50d5e27b6ba085b290e336b410484b901f6270c6c487d7100647cc2328dd2830b33340c28843104e27bc4f694330dae2d2c413882f0fae2d9c26f87fd16be130c0ce861d035a1aec4388b5307a6573c2c5891d123e1a7c7ce875b107a18943cb946116fd21c6413882f0a0a425412c8815293506166668843104e21c46668ccb098613145208a3d1a5e0614661884d19f5332e0cb88270d7620bc36b87d7283a509c6978ccb12ae51e449388fd114206d421f821b1b760cec68184e30a3533366668b4f97222d8c2618ddd0cce209c35d882f0dae1f5c5a786252926255c2ef88fd114210fc10d826f01a6) (q (ReplayFast.packedGroup 6 0x4e3412c815d0202056c0a786d706de003467b943107a6401486040898ba6003435d8d5f1bda067426184e3052e31c41018c77112e226c97e89a5011252ec6f0863d184e18ca14bc6d70ba6003414b861d1abe06742618ded09c63c5c281938d0b161a7458f8cf301a6086c472891f2b9d162e0d6825921ca056c2668d6b21a10a5e0068d8713c200342e98ded1abe0a5c5c787fd09c6130c0ce83d32b9e162c48e891f0d3e3e74472883d04361e6c0698de106162c7a2e9c00d0ba6130c39c45d38ba6210c2e9800d0d76357c693819d0c5231c41018d5d09ca232463b8b8f1276361c47287d7123e335c6798a990de7118c6574629801a357c0ce8a9f15421aec36482110a0a209c4268cf30c523f6c6ef94ad163e378407683e101a6086c44b889b113a239449f89a51106247c0a385df105e1f5c40c86b50c4a165431c85c90bef20ec28d45d3801a37b46b18d2b0cce130c41385f718ea080c2e945f7801a37b46b184c3033a199c35d8211109a33dc2fb86cf0c523f6c6ef977f164518a600685fb88e611ba2fbc505001a25b44b788e52756086c0698b23279e41cc5c993631b1517be2f285fa8bb3137c2728c4a8b8b138c2728c348abb13642728c5488ff080c1048c548877080c54f8aa113f202240768de10bfa05dc38187a50bb10a4e0068209171e11cc4e186b3282909c69638de4840b077c23940779b0a01c636b8cf6801f0924046810d07f2177c9bc936b2afd00369d08077001a01c41028843001e139410186bb0c3a1f04138819d2caa31dc44b846725fa241c7ce850d1ad252ec4fc88210c8603b4244883d05f20e3c3cb8ec915a60512138c00f0c3a119c69c88210f8213942868d2f255e07044f88cd3114e4bf43cb82f9276e24742348c8b24da146cbdc8ec9079e09c2102c07700e200344218827001e139410284c3282a24ea102c467001e13941018d2f255e070445288a725fa23949db891d289234bc35d861d044203342348c8b153226ec28d8cc31d920f3c4ea400f88ce003c4218c3f18a621f4624400f88ce10ec35d8843187e284405b8c49033a130c8ff87d7102a11fc3348c650aba240c1f1851b0b16247c6e8820511ca23dc3ad8293043610fc3148273001d157630e860f1f020f3c1fc851b10da3b2224ec0a10c1e460223fc7fd0986067435d86251ee6253c4ab869f1f3a249c41e8b53263110ee23495b484e30a3c1e2424f8c120ffc9d18a250f7a1dac4444077801a01c423393a1049e01dc21d82031e7e199c23489ff0a1a4864346827120de182423f876b28c202842c894a3293617dc2a483cf0f5e167453742718d7656dc24e8271033a051224ec3cf07c612748978ca888ff187430485330fae2054be195892946526c3dc8d33191a33f41ff95fb2aee1714267847e8a67182441788370d5e133c1ff8a9c80ef3cfc12789ff0d76315c6218c4d033a59742ae8897186e241c03b881d257910ee6b696551a79093e413846708763cfc12786d720de59642f7443b88d2119c21d94490406199c41386bb0a66174ea0a8f728a67080c6998c8d09ba4abc0e088a525fa239448e82210a3649b454c80cd19ba33f4663977b15e910ee2348467104e1aec6218c4d183206742618077186e4cf48554077833a28745c3400d80e2003403b85d328aa14cc272843b08ca210c379861d035a515412986bb16de2d7caf2819d130605141f18c1f1559174e038800d00ee19b47b794550ba6200c232884318a630fc54d958906031f5c8f9407780ee2dcc59f82090972135ca2a881f0cce27cc3a64077a8aa01dc438400d80e251541298301001a14cc10184e50fba1194421861d035a2d7c0ce84c318ee425484988e50a02133448f96c90a351f76a2a843a8c434abc4658a988a675154299400d80e20c047b7819700e20c04a2a8253104e18743108465035a210c60b800d187d1886038830128aa209c421934d18910c06a2a8b4f104e0c040cb945504a6209c30e862108ca06b46218c19001b130c84984cd001a09bcae890888c43209ca0a82948ba7210c4f7453390862cea21dc84316be59545b34301a82a4ff214acb3f283a31320e1c197145d03462718c28816f137c2728c4880e301c405b846708d210ec06888432432070c14a849d0a3616ec48e891f0bbe179448388e5254e09c40ce91ef0436052c6d14271a43216ec2f28d3d1aae08242cd8a6e83871aec0e1819d04e20f8c88b82ff060217940a28da28603445c17f85e51b46134c6bf42ff8cce1aec3679493274e25b43eb852711ca27b2138c19d0d76324c64c8a2709a659745c38897044b20748c741c3a43232343ee83e3222e16ec2f28d5681a310ec2348467016e18fc0e386bb0f82174c13882250a162d5c28d891d123e24949f289071f3a2394068819d108e31dc0a282011ad2342c9ce8247052207c4afa90b881a31b0435d86131a5e322c67d8a3d148234e43fe89bb230608244108489037a070c4ae80d105fe0c02112c2710f8204b435d8533033a211c1f1851b028a247448f89211ad23e7447288a30ffa086c9fc8225107a0fcc3cb91170f7e51843dd8d9f0bbe36643a586692f1114ce36087c10d76184c6458d3907c60824410851b24824dc448e800d019a241c48d83f30912165417c96e50b6510ee21d8843087611a405b812d0a6618840ce88270dae) (ReplayFast.packedGroup 6 0x137c0078a97152a2e246d284690492082425c88211956356495e899327d2101c48593e70f2e18f449a88a3276e247c5188d21088e146c6ed810d011a0fe416182c1288e177ca1f8dce82ab210c00791d51b49003e06c8a97152a209c0078d811e2e4e3c9c6400f8422112c007868d038e092418593bf1cd60552225c44105ff07645f242fb800e32dc00687ed105e20dc13886af2cbe4f6a149c82528ae1fb433f86152aa25cf40c381db275253f440d4271904e54020e8c4691955040e6d68d2905f633d207dc10d020614141fc91bb28d24ad40e880fb005a4b8481740fb84ce09a41e1400f81b22e22006c0d91bd1001e007939901f6003c00386050da9001e003800d05262dc4007860d170219a407d8b3d040609c425c861d11de1f5c2994293801e18340068007170219a407d8b3d04061b5cb2c8827105e09c4a1c4007801e1834096800d01f6001c14985c50d961aec30e81970cda070c633861105fe11fc2878c550972188c29481ad139612a487542ff800e03ec00681c3186a0a4c33681970b8a1aec36b88272cb203041e9882f0fae146cb708624852703ec0068c7503862e4a07dc00f01f60bfc2ab863f001a001c007861d27be1b9c259850905262abc5b88b5517022e1410480f70f36587c4a088e519e10a4e00793d70cca4f7c3028007001a112c5818d0d1b3636841ed82928a131b9c9eb864b27be1814963859b25da5004284853f153a0d7ca57444b8d76112a2abc00f0c7e03ec0068b23000e34ac1ed82ff1b5e135425c965117250bfe07d8007001e003435d93d70c7e199417f86d7104e20bc06082710fae18944ab8927114237ac57584e32b9d0bfe0078007001a18745c98b231a560f6c17f84b30dcd0bfe0cb93df1bb2181435d82931bca4b1c2cd8527289e28ec2d8429380f6065c2a285e310de29fc29380cd0b6903ee9e9800e800f003c9cc861d0526067407d8007001e003435d860527ae4f7c33286e7099e0fcc54e86af105e1f5cac4862516062dc46cd895700f65352149c0070526003c006860527ae19945b086bb05fe112e311941300e3149c03842ff801a34ea149c0fb001a2e4c5918007001a36bc00793df089503ee07d84c3001a003c9e9800705fe1574149893b0fae18749ef85328527187407d81ad033a001c00793d305fe184400686bb167a31549ef946d0cda188ca098c670aca15842ca8cbd21e503ee003800f27a603ec0068292836f16544c740fb85fe003450c8a17167a315407d941309b2208410484b91132225c48384890efa270c24387c7113626947ce86bb0cda188c38a86c10fbe1ba44d087fb112a20f4bf58733036e24f2225d40d1bb10bfe0068daf172658e463a4007801e4e64007844b000e094434c40078a0a0844225800f0dae03049ef882705fe130c0ce8007001a1aec88b93d7105e193c332950f0fae51a42ca862501da253c4ab893f124e23f44508deb04362c4c58b8545087e172419d85f68897003c8e386d30cca193c32683f90c224f7c41382ff0986003430e949b105e56cc3eb871b2c5a3dcc3f982030f9a2cf4a1794ef0a0223a217fc00f001a0bfc34388b327b21b5c36880c10bbe17e45798c4111e6355217fc00f001a1b5c9ef965901820bfc5798b6104e2353c97c844b07c2034c0e18a7f1a6231042f1959f1aa90bfe007800d238e3104149c1c316c1001e0079399001e00345c98197038631d48e38b230a0a2e4c302911727ae4f7c6f2864f1bb251a403d85e30232001c056945d07ee43ac28b90d484e306746774089ae8611ba038c5950b59003e0078843001e1b04006807123461aec3098d5f1b560674104882109b202246389345112e4bf44838f9d123608bca5d848901da190c41e85bf071e3784a2c95e08113003c038800d1b5613646af819d23461aec9a288e5123e022458f82711522349a138c00d01122c7c03891a3001e357c6d5887d1b0e0a4c0068071001e357c6d584d90d76067443e8d87028a08161f186f281130034038800f1abe36ac41086bb033a4d1444b890709b218740448d27116a03040bf8071001a36ac00784d9104208248d18d5f033a1aec9a28897120e12247ce861d0aae2e3c341864317860512044c071001a36ac00784d9104208248d18d5f033a1aec9a28897120e122417c887d1b0e043499585072e2d003e00680710d7618746f68aa9154e358c6d78667033a56249a287d7113623944d2896d0c661b3c29380891646003c63a8d5d040902262f28270801f00340388daf1ac6003c6958ded0d7606749a286671136269431985272b121f5c5538aa9234618740448205840a2e4a14bd7df01550816299882f01425dc2044c4d50cce1aec0ce934511362694319852711ca25b43678209001a55bc0a2856107ae3764a828cb2801f00346f680711b5e1aec6b1819d268a23944b686670d9e003c59185e5222e3792007c00d1bda01c46d78d630cce56243eb8209154e2aa48d1800f1726081407d8d8a80e3022442180710112199c2e9800d1ac631d40ce84c3040613842cc8f7311ca1f5c48f8cd72b9e33da038c08910860844044800d15522a9c6b1819d052e01c46c5869d16460bfc2f385e51bb251c46f24071801a01c40068d630112174c26d8827033a573c48f875b2ed220ba14bc00d1ac606742e9861d172606b4a1b8d8b1e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c02585b28217141c0868611021611d2308c3f92ad220bc3f4964b2f6a1efc9e583cb0e7a281a2fdc2110bf51836304882f1d7a56cca55410b8a0e0fe408693cb02161e9c18f45f78de21c0434d45dd87fe133a2e4c4cd0181149629185250bb9168e26b8d5a8aaf071c12492a287f70fecb98400da7420032223d2e319721c0a05bc4dd0ad5003600684470cfe1fb4a2b959d278647f429080b71006119c2ab40b7a8ae064c05b86b90b4617dc421860d183a295c2e4460da8ae064c6998a47119212cc4a345f78b4602dc35c959d0a42515c0c9867f0fda47f49e182532e7a554c4a384b32806569c2cc88270e4a225c28689ff25fa210c2e28cb5166e2bda2d1c0b70b46162c2e4884314391726ace87ed08d24d4c290867f23fa4f0ca2b81f12806273c35786b3104e448c28689ff0b89168e05b959d0a4219fc3f691fd2786515c129973d2aa6500cad388270e4a14344ff85c50b17210c62140b7a8ae56743f6858b08d24d4c05b96cd0b4609c4286934703e217168bb9109085e454a2d1d59d0a4219fc3f691fd278628fca0192d303b502de2c587ed28ae19fc6248c3f18e602dc0f881f323fe063428689b918a5162eace85210cfe1fb48fe93c328ae094c2c5973d2aa65b344a3846b2806569c40e88270e4a143426791772212454c1fe842f22f6358460d8d2e8b175674290867f0fda47f49e18c4914262ceca018c3f18e6209ca6f8c52888f001c00684468a6738249c2444781b214cc6ac8c6b1bd2139422382030986065431384af0cee0f3c4b88dce8a6703646ac8c6b1b02130c10184dd255e15ac45288a725fa0f3c47293ab123a37a40c08da50b1611a4655853324da33b47648cd7099a0c345c5458b879e35645c4819503ca11ac10d813b0eda528c4434533898a31ac6c08cab09ba1882294d141229e10bc88144af915624e2068c0d1267a30da24ec0270d8e2a4a1ccc67f10350bfe3b5849c843b069cba8400da74200320e8c3b30f5d003ebec92b4801b003c003800d05fe210c9f581d1073208743f694572b3a12bc96c84671a5e142c234935303e244240cd842f22ed12bea2b87ed1d560bec0f88b43105d08761cc81d108ce08721ccc1d1095e4fac36482590732185433f87ed28ae554471b973d003a08340c3951f047e14a428581251006198c2a682390fde076a294c5070a510e663e08da51ab208745c481ad09b2065484a850708ca32ac5ab80792df1074625787c127d6110426f81d128ae56740c980530a66071c0d2858b0b92142c23485c516ae168c1cc81f102364b7a2e4d45703261fb4234882f0b8a0bec0f88b428b8b28fc51183e30b45162e0e394570fda110453281f1105e1acc5a182410a7f0bec2854533a8ae567402987ed0cfe110412c858a8a530f041d4917b08d507463e08da51ab2537ca318b8927ce247c98c83e303a112be3e093eb110e2c0457884af0a52119c57d4529a8ae064c3f6867f13ba264c2d18797079e2ea48fe93c32a7912be5788b010d922ab4a6f852915f50bfe006800f000e09c425782ff1086119c6c044af84e2210c2998a95152e08442578ddb104e20bca3892c70be25284a0044af910e0bfc2578d2107b6137c28d891d11ae0a4c0e844af904e0844282884d1bbe52b484b80ed1086330426f8ced1bb60f84069851b1246220c0a385e31b9e20bca3087eb0fca546217fc27105fe096478b88431b010bfe1388259110e210c17f8d21095e14ce2618d58895f0f6c5c484df0a36247c47281ad1ab20654849821b099a034c67642ff89be3c5c282884d19da0f848a283f708d50a4e3cd8c6c844b08442829097095d003600780070a66003433f87ed05260bfc112846715fa14fc6b642258d72515c0c987ed044a17149a284d3112e2394483896d133e172495e85d3903a20ba2e4c7ed0cfe47f49e1959d0a42291c6a8862f2a79089635c959d0a42515c0c987ed0cfe2c144f28af5268a134c9e191fd112e0894a0145c5ab3a14843f6867f14e247f496994aa85ff0034149921928ae064c6d68b211ac2119c6c482ff0b47134c28d8145123a1a4c8c7458baaa25ebc0c3951f047e11ac28583c1075245ea2abc7ef2b4d0a4eace85210fda1b249698293105d14fe35c938326ee064c6bd8a1f268914ce003827100190fc6971885485ff0f8c2348cb085f706940d3811283ab20049d492e303a9003e65b82fb000e003c17f88430a66515cace80530a421fb4138853f038e11a412481a526a6308c233841d1a5e2944a738a8d27de00b4267850b020e0fc4bbe85ab02e914fe29994572b3a14843f6867f0c2a1b24aa8973d16ce00740c388031dca1fbca8085fd067d14ce421945704e211049a387ed0cfe185436487c10a66071c23482490a7e142cb558cff048a09043598ddc8a7f09240ef8e6a8a6711045b78b5f13261e5c235876d08021eea17fc00705f60764007867f0d924cdc17f852990061fbc14995008a131db4254c4012945112e2d180aa811b247448f8f9d11ca4fe441e400f811a08740078843088f119c5c4400f90860764007808d043a369426c8d59035a06542238d211ab2369425c8609283232ac4c183d707fe307c07390d1259a08ec0bc44479ab206540ec81ad1b4a12e454a8a9708e611943598cab130620bc3f587e5102a5ed20aac6430c7650d2046c84302aa) (q (ReplayFast.packedGroup 6 0x66e00680572346003402b85a308fe023caf0884318ea2c8c055c0f31459023e257808d0906071c124809718461a04006863b00ae023c6708557034a02ac013850b1466066c5358a55080e2912241c057001a10ec0068057234611fc31d808f19c21ce4af088431b1631d495284070ad6229445393e7276e120a047c00701b2003402b843b011a1a04047824908c618ec00691f90e7259bcaf08843151a1354659844f0d0e064c082c937015d023e02b800d0876003431d80570b46023423f85d9108634ac6b18aa9154e18a46f285fd0d06064c0d381a5020a1a1c6598401013e023c06f81788d0f1ae453946838c2a1a040e586210bfa1b1c9c196c508c61fa438187a518f6516c3dc463b811a0034257884315522a9c03b45d9801a210c63a443b908636ba085c057011a00340038de71b562c7c10484b90216349c26a843b0bb231c46f6863b123a118c9c58cae8c77208426a92fd120e3e744e88c7d0912190c1c7883c8c73182499745d9839636ac6938681153e09242318d5f195e084c26780c11e32529c434443b80ae00346d58d87087631c46af81811bd910ee0468007001a379c54f8aa100ae09242858a8c84270ffc304941f144a039cad987c30a765c0c3b8410b801a2c7c54f8aa1000e379c046807787f21824a0f949b0c1a5c74ad9962d0ed21fa4b254057811a0034085868100ae01dc39c84c3104e1b5c0608213025a034c1f082550c7231c42ec82030876140449995e08c7301dc109812d0216003436b80c101a61ce426186b9108631d4101822111ca25b44a693151bb1176663884e51bd910eeaee95491fa9084e085800d00ee02342ec95e10876210cb378c751646080c1098629a83e376433789d88877042c00680570dae03042ec95e1104e55a43ea8077163e31c4b63891308751766085800d00ae209cab487d50bb2210cb378b232a32188e1fc971c8bb3042c006805700ee023458f8c711bda13942ec421382160034a118aa704263792310c6c7100e5d22109c5fd28025b4c072954b2721045e3d696d30426045a2fdc3f3061a335c2668463171517663ea83f9153e2a8428081cb0d02278c78c8cf3235e132424883171e0e1c0c3f8853b109501de046805702161a0430a800d0d92084434e850300ee209c36b86b51e320304aa485d92bc20324271900a8bb3023402b800d00ee210c0858a9f028d15762e68662828f377c013938d04221a0417d967b2ea242c203bc057271a140c046869d04221b240e5810b0d021854006855d1646209c36b86b50b2a051c11c80c90cc611542584057801a015c03b85fb0bb2210c39c86d71b0e2c7c63884c30182080cb3345fb80ee015c046810b0d02185400686c90422210c39c8d87163e130c41384df0dae0304aa480d307c2146c48e893f0bf6578431094071bc118860068b1f0f3603dcb0f93151ba917ee2829757203901de02b810b001a01dc2ec882710861ce436b8aa1153e361c6388cf30986080c2b583cf07a6349c30485fa80ef02340858681001a1b240e382110492308c2ab96bb2fba025c0d2802d2cde2a7a02bc00d0c42015c6f68c751b162c8c35c807680af1884046810b0c2a0034364821115522a9c6f68d631b162c8c26188270d6a16540a38d2b09b60f6c28d892526b625346ec80570837167c25285310c02069420d41478d72003442694ad1bbe33dc0768de501a60f842f292e7028e18e43714621811a042c340800d0aba1ae43108aa9154e31d46b18d8b0406130c60e84dd032615ac41395690dae4e0c1e780c11e321fa431186092ef1188e2628203255e229497e88e5123a088406686090b620324a83851a8c431a0436481c70422092461185572d765f7404b8aa7280915760068dec895f001c06c410b801a001c06c8de6815f071c1248c23116d0236006963b0216210c006808d0c42042c2ae91a308fe357c6388dab095e02bcb8d8821079e22b431d8677139a20f46ea86012ab51886085884302160234003800d02862a8454f8d5f18e2130c0ca820309ca20342578677079e209c36b8dd5262a20bca51860122521fa42ce976c821702340068ded18ea358c26181950a650236006963b000e00340a187390986065404686b9108647e4b37810b1b5e4b0c9a285df11ca247c31095e109aa146c1e783d707b632cc5918da90dba56cc3df8dd903b6500c2f087a51bc9188639c8daf2586177caba8d8b23f211cc35992c907e617eead987bf0f4e500a085c00d011a59bc8fc88430ce61ce40ca84c3000e050c36486150422209c36b86b50182042caf080c90bf609645918f1701a6362c10d932312a517ee1e98211000e00340a186150d92209c35a85fb0a3624849d586090b3a53d4a018d8b2b663c5c0ad938c8bf7136c6c58f17271a05740a7815b0f86081c1758474821700342fd408d801a1ce40ca84c3000e050c6f6810b2bc2138c0468dab0c422c7c1ed851b123e248447293ab04360794066807b1baa14c47bc4621801a37b4271882102aa33cc1ff80e70c125004273d3db0f7e56cc9a041558412139cae7408d801a37b408595e109c61ce40ca84c304221b5c06095cf02aa00346f684e3153e2a8400381432b9e02343cd96d31bc1042e0068ded153e2a8439c8195000e050c2fd8dab29be13646c381d30a0e11cc35886b3041e042c12c8315212a) (ReplayFast.packedGroup 6 0x2246b08b2101a619ac6f486810c2a084c1088d2907a6131419186c91b12136c28d891f11ca235410d88271e32552435a80c9040e209c0c981c720be0b5c419900b0476122c803842d069a3f8c1c38fac84270034109869d08d9084e0448007098a32c46b0826f2afa37a43408d2907a60c8c3648b210806034c4138f192a923f9a04fc6d30336027c4f0808919ea34a46d685d9041212e40448aa3000e00346b093ff1bd2174c59082490425174e1ed92cf0112082425c800727fe37a43408615154a2a8c0e386c9043a106c6eb85d31bc618842cd95990be25004a2983f501c20834b5886628ba724844518089000e506c2b5c4631961027e0cd856b01820924006846d013e023a2b5c9e1011234a45908dad0bb20f6c25c851b123a241c044800d1b5a12e42ec8d891ac215ac95e97c30ba519ae00384c32b1917e630487bc8bb717f42ed419b800e21040448007108a2e42047c3ff01ce550a044c00710825564006808f03364f640a1808903862d8a2bdc5f90da9066e2bd808f8336023c9e9866a811f4e64047808915e9023e0479559001a050c35d808927be354469e921916c629ec1048ae0811f4e64047466b8112310a047c08f0dae4f7c0448b6315ea29ec6a88deb00f62542047d559001a023a243c5e311e50a561af80c084a334140604089aab2003404486e3011d02260cd93990112001caac800d02861f6c33584872b12315c9e98b048113209c0039559001a050ca108957124e19ac35d819d0fb6130ca7084052afa06b424393ff2b1a080436b80c1067609bc1a4851b09a212c484e808904a23a14326864f2a1e032414a88e9183102260039559001a050ca108957098655f4ac680c127be06741a48861035a022458a8ab12aae0794302864321ea159c42e4487800e21049cc80072ab200340a1866b033a1f6ca10958912ae21844508deb0dae4f7c2438b7284630f4c11847a3a9c612b23cfc6150fd21fc4bda919d29fa0c3ca9e477d801a11ba2b8c07b00fa2d122a3c5470ae11a1e97286868e9b0d0c91446298e6a24a201fc03f0c5118e606f86388e6710046d447158dd6582a2edc11f0bb5021619880848bd300dc2f445f78caa347a291c5230bed1c061248e6a8de700d476746f1829a2a0a374c6bb289d1b8eb6b8006843b1a0410e46dd8bea31ea369c845000d0036405800c8d3700c4bd240ff89d203fa343d2b70639020e16280828c77196c65d46298e2a1f8a2ecd2d90f45168e13388d08b1f01d48ad44afa9b63ad409a8efa890f523c6ce4481a5c6592cb7143f58cba2014a3942a98b7a0e543cf42058aa62c620cdc841000d06060c9965c82270a8c1fa82f682175044112408d8d6642c202bc1a52cf5001e02b800d000e0234047d39902850236aac8057801a001c0468057011e042c54f8aa11bce36ac30a86810972357c6f684d9104212040898d870336264c9f4818127ce1e5c0da8c71123e1b2428d83cf07c21eec5d48cf329fa076c08ec9772805044e2408057001a023c6d58ded104213640038de7011a082425c8681021604b45508a9f039612bcb6293830fd2592c2529751022631c412a81ff08c632bc05483e3023a1cb407a8de082272a8454f964b039636ac08993e7123e081428d41138a0e122424382f9080a24dc08989bf05520f32257c481011e00346f680071bce023402b8dab15422a7c0858193034e069420d8dd5090631c42578de10f5a516408e96568aaf0fcc4bd44afadde03d42f18545114a22a44728945268a1a442e14483834e072c28381f10629120602b800d011e36ac6f688211abe12e40858d2707b612046c3819b0b1e4c62240c00d011e349c240808d0396023c08583db00ae00346d58ded09b2001c6f3820909721a0430a96c527061fa42528dd528ca20845508a9f120e24fc244843b05f237842f88621067e1c0c3d294b289030234003800d011e379c0d3819302160f6c02b8dab1bda136425c8aa1153e106c6ea848304360334baa8de1090210ea241cdd515422a7c44b893f087637842f892c72b320cfc242882e88771e6cb32419b80ae00340478dab1b0e359c95e408f800e036402b800d0876120c0cd808d0d02015c00684b90412210c04784af2d8a4e0c31887e92f86149c6c585570ad7134c39c84070a16578493883db099e11b41fe924a895f023c421808d0906066c0e386c90d021ae40068193034e4d14472896d133e5aecb37856a811f210c047800d1645120e02b800d0876066c04681c7011e00348fc966f10862c8c241968f0b46064c2318cb307c612bc26884d5062a57822d1c08d0336071c241968f001a023c4218b232cde47e435c934511ca25b44cf856b88363762241c00d0336023c4218b2304120234340848309aa57840f896c5270618c43f485270aaf155c421800d2cde47e435c866f133e179c4b6896f11ca228c54780c1222e5ed46f2874b2dd5120e006808f10862c8c0468483095e0f8c2318cb2895f003442184af0aaf12946ec44af801a023c4218b2300ae468c35c8e3b133d120e0f8808c8837180420d91288337003402b843b00ae00340cd9121011a468c04782550d021ae428687391086362c63a84071192454c0c997c48337003402b843b001a015c8d188430336003402b847f011e023463a8b2309ae118c65983e30e5a03b407a94591bc9))) (q (ReplayFast.packedGroup 6 0x54d4498415982b202a206ac70701a912b655a8b2500f62ec2243cc592e0a36e2238c66d1f95028e05195050ede54ea1fad6cd1b9613dc6b9434d869a58045f584df17b50d365f18bf709d62f7219fc33f09aa138c5f5433f978e13645e743158f0a5f4a11acaab16ea01f45a040f9846a344c07980f9161108d65658c5b01ee30b2119c23317c613c45fb423389ca135c5f5421386ca59ac100c9b72701070e1a1908e836b51ec94b8325255101c630986e900e21a820aad1671afa441a05ec0eb017e02f4256414b8be6166cb879406828b11a420140fb8316334206ed4571a8502ae1ff80e72de5026604c8ad100fe2c1a04cc07b00f2326a044d2e30f4501de9d594d6801b17d41fa9698800f0264b2c86d301f6089c04480072d820372003c07703b2003407d81c30286022400388411546026406080ab044e209c3ea95690e72037475d96c701a654643118b2081f71b4c04c80c1000e21040a2814b00ee0764044800d0e7231cc07d84cf1b5a0d346c4954d08e503ee03b819503b20224003800d1b76193c0da9557111a23943ad821b2842034c0a180fb164105160448007108234a4100809901820f4c003884100ee022400687390bb236b40ca81450d260552100c00710820224694809901820f4c41380071082052c03b867903b20224006873918e606541008d89271a3c5c12c815b020205740a79431040e1f0c17595d08403348ca7a415589aa05520a5c099011249820a3d169071244c204cc6d30132022400388410296037426b8c7281bb001c03b86790112003442087392e3631ca04cc6d3011202ac03b81d9013211cc35982010a0e0c8c003800d0426210439c8aa3154a03749ff810d0c22050a06ec07703b2003419180990426022405584730402001c6b093ff02862a9455186b10a0e074c12c83150a7a5b9a04cc6d3001a022403b81d90156051c0e986c9000e17643e088410e7257846d68aa3154a08249ff81430c2a08cc11a8b2107fe308c23a971d18de026408781072b2e4b7410680dd2da200b204cc1d318460ffc11f86b1041a553404c953f056e0d8406e87b1054f0a9c17b423580ee0654003808907b64b3c0a2891d123e2484348893f11ca4eac10d955703ca03340978641027a5d542e18de2846701dc0ec800d011202ac0a387c10e72001c4208dad04124ffc0a186150d9209641ff82352e3a0cfc119815d021e4b749b3433f8156074c123811d8d62047211ac08900ee076412c83ff001a02ac0a387c10e72001c4208dad04124ffc0a18615154a2a8caf085d90d9208ec11a84710a360f5cb24971d25ba565c2fe81771a0a0cfca01447192424eac48f88e501121f0403b8d61032a079410d8075019a4f320a3c4cd104e140c108938d1e2e5c4c25584ad04b2106420b897d07fe051c0a7810706da00b413f8474869b134c03b81bb000e19e4435419b839a0834238414b8112001c42288410dae36b2055c07703b21df203bc6d3000e210403b408d8396209c30a86810faa4eec310870280ef01dc26180891ac101de046819b015613142318089164232c40a58089069a0224552800d154601da0a5c08916422a9455182031a525b1c1eb872d0a3603e448f8de311ca052c1a6cde90dc635820a5c5fd001a1a0c0c9814b04350a0614080c0811b003400380890336023426280ab164236246c1834d154a2a8c79f80771bd10d36af083d319ea1b5c482411782ce058c0ff40ab822e066c1a684c5015602243e096c1090e0f8c2b544878406022439680ed01ea51646f140ab811a02242628203022e1f0461980ab1a510d3608b8089000e24142624117869a0234044812d04aa066c25c84c5039602246b086e31bd25a3c5528aa30bf6045c20d8cf51bc6121c6eb44c58112023463944b9811a02246398d61098602246c48d8307c227821a6d449011a02241a683db1a510d36044800d18e65784b63820312650bee1f987ba811b001c420808c8427022410987c0828f009c08791ba823b039c9ed409f9eea04bc83c408d8da6066c04f811d011202345908089154a2a8c4e0408d81a604b40448aa5154613141918d610cd637a434082fb1e32051c267808d1fd6118c1378cb0811b1b2401195492a8202320a3c0891546051a17dc08901a635843358de90d020f842628323001a36242368f1905f6133c6d6840710620fdc20f924885f70224069866b1bd21a041f0812d154a2a8c26283230d9252b441382fb2a920fdc80d8fe71f7e10b4103849120310476369809f03360d34060811d01120fcc6d6820909722a945518507038e1b24003800d1ac24ffc6f484830d025b149c186310fd21e7cbda951905460aac3df85790ee1047600680891b5a001c6c48d612a2e37a434083f3154a2a8c236811d0f5a1eec2e9876128060c3c2d0411d801a02246d683f3000e36246b095171bd21a042368615154a2a8c0e386c9023a1abc3598823043a29242e987ab2a3220245c696c5292e1acc0e383c103e208fa2e9c7bb1752566a08ec82f2ad21fa4bda95190ec204721a6c84d0181084e04484c3109a330a04fc6d3013d040e14e97270f39025e04b944c813f027c0cd83230112084c08185d91b5a34a40e395cf02aa247c34988e517762c8412494a72275084e10980891a520f4c262834d04924f3c2009143091a279a1a6c21308c6) (q (ReplayFast.packedGroup 6 0x28aa1edd61507b657822fbc2eb0c15174e30587831455165e2cb8ba707b60f5c55a45c3862250422cbcbc9175e0f6455e456d95862b144208abc8ac75784aff43dfaea60f541ef8c7e8a571a2429580550d125f6c023852a8a735d6c62d452f8d9258ba295d6a323f913fe1ab8f8289fb504412344fb8e7e1eba1bac37520ea0dc4836437586ea56b2040c08120a507463c1874303a11326a35875288bf0d5cb0640418082117c3dd41038e6a040a261c8890b651286a61864b2b0d117e1758445906e20ccb5186af07d7013402a85b2875f206c401846a80d3048c034937481ff070407f4383a56202921bec0c30a710cce90d883685c345f4a7b8cd908e909d613a8f0302623c4a154c369066509f69a88f0284eb04d409d8fb284bb5a8c41b41af8eea0aa2034c069024503c62b294b681df57cc1be9342810304d479a404181020ae402080ef04ba06bc8fa891124ae1efc2c280f1015909760778041037b09f453a41af81de019453a80430082020415c80a501e307dc8a140ef808229d40788081008246cc0de832324b6182c7ba82bd23ea0b2c92b81af24a620ec15c8ed50e7a17dc7698a75017e1efc07780ea837b010492d860b236602047ba82bd23ea0b2c92b81af24a620ec01a92590eea1c4c53a80c10f1e039c4c687bf264e16ac92a852b00fa2b12078d14302d21efa077c0112c1e117c2b98ac500fa2ffa020c04109425c7402086830c1602041098275035e132441d83df158901060408a75008203bc3df87bb018229d407382b90b0a02b4261844481df0b843dd4041818229d407380810572182c1098275081601048e98f4b20ca04d40d791c910762b12020c2b908161d2c12e82c71f1a3e3c6ff8f130eea1c4c3c783af070606bc4c4898d13224d5c2ef85ab1f0a245c4b1932711ce3e1c41d85172372147402087a10f3a0fac29580f101de03d4398866910ae13fc0de856c89a7058488342e185c21efa261c1f721b90ebe15c840b058e3c4c7c48383027216f40d78f851076145c3d083af07d509d613a8f4b059a473a13ac2c9058e3e2a109d139058e0aec7ae40818102084c7ba827509431efc1918a7514d2182a13ec161228509d63df8a750426496492d877523661c4c2d5878f15c64952109c2130f7d08665309204842729d42d582132516474c34192830e2609e49ac88b8842729d4040860b04260c8c10c8a691e9508661918a750c160cf45348f8c842729d42d385ab0102182c05f80c101ce086474c8e9723a23d2c8e587750e221e3c4c4935726aa239c53091c9093e084c83295c723220b843dd4213876a084cb5a4219810229d42d584a10f76180417084c304ea09f438992f50432262413c93552b8e41fa261c2f5011512867c68f8715c64bd2222c1f7220d0ebe4b388e684fb421494095c7272e09e213acf5d0b0a447417a81f71db506be1d78828817b481c2e1920481031efc0408a750b4e496c8d992590eea4bbc05e90790e2606bc8fa84c32b8d06be0408a750c46182c53a80812366496492d877525de0c8c38980bf00464bdc86781af118e22e20d7d7352fd210b492e924908a24eba05ec32324b21dd47698ed50c1629d405f815304fa47d433592e52c7a1ad424f80bd04225a32040ca750b4e16ac04081af018211143418275239e472c269906484eb0cf4308928709a64a020d7ca750b4e16ac19180e704ea4a248e992830aca19d2040ca750b4e16ac0d780c10d06111404091d1239641943ba8711026a12848c895f3098722f44b4878a894318242fd4081818229d42d58035067a1844940805b026a1c64250920d2be638f445e88c3125a219c29780810c3a07640cc81ad21cd128653a80c1067a18a409a85fa888b030434196430bbe182c53a80bf02a6111474b91d104fa1dd48c8866b098616dc75b444581821a0cb21860b14ea02fc01a833d1dda3bbc77592810e3209f490695f3098622f42db892d0a5615642b18eb72be6230448c837d01da030453a80bf076a19ac26487730b2e1e6428b831f145211dc4a184fd09f60704222885a84fb09f4994853904224e020d7ca750b4e16ac30580bf0646039c13a928b23a61c4c51a88af117222c49aa935711c24d243c78773035e483c25085d30bf70b7c55a41af9de63bd402e829d035e0dbc93f849f06411286348860a84eb0c8c3058a75017e128474c8e9723a2472c3ba87110f1e26249ab935511ce57cc13a8a612322419436991c889430c8c3058a75017e00d425088af117222c49aa935711c257cc13a8a610bf64bd47768ef1241a49f4369c5390762127c109c23d0425134e2b284d28a730ec429c469185be102a341d28b067a474a335c73506de0ed476087cf0991190613492e32429130e060860b0c824a2caf9837d098623143b98967063a1e841da883b0991190619e91d30eea130a2ffc5ff232118a60b491668c4705a48a14611a0f20cf484245ffa3ea0cf490645d3806a128445c93570bf604d492a92590ba6496a2fdd07f210e42142e9c7192779170e13c92b314c115de02181630aed10363bb8337081916861d087830af1035e06b91548af30d4ca5a415980c20562262c77706e230e49fa42e180ca0b84262456b925e455229ec1f704b1134e01b870b2a9e544475644c580860594b0b44c3abe65c9c3144275826a09d225cc2bf0bfe) (ReplayFast.packedGroup 6 0x1e2c01d81bd0576134c53a41bd866606f201dc78b003e19ac3e387e305860b047c588372d46013413e803a8fc73dd416292572cb6223a3c5c4450f1500ee38f8f031f1a20dc9a98f870e221e544c693270076262c2aa861d0e2a1dc23e3c7c705860b049ee8f8a8f8f3dd416293dd24ad1e8601081468f17007c3c591f52322084c29e90dc8f17007c335878b0cd614f4883478b857614f48a1466b842619ac8d9473f963209622ded35f263a1bb4a78401f8b7a007c1a78878803f007c41b87d7071a1bc63f6838b8c52001c6508c9f0cce321c7b095891929007e2de801f07160fe41ff80c927b50e2e00f86e30f6e0e2a371d37b10651b4e0e382468bab2c3c588883f161916f600f844506d515f605f8577a5ca20ca2a3cdcb0f3636f200fc01f017e0d4c179c8331ec2485200fc01f011758dc41b401f8b7a007a033c6f1295e15043d1804f0dc5007e17980670116100c3da87b3106e1fac07080e910661b4ca1186ab0d5e209434483910a8e1cfca1e87af003e1f3c78743918d124604703939a8717150429e839081170bcc03387b50f660e342b188372a9a15042bb804310663d8435586af0f9616b429e838b01165f8cb54943b0a8e15f43d48ce9273a53fc404438b871608fc28742f380ce1ed41f987ab0f5a00940138147a87a20cc7ac952e80cf16f403340839a2e001c5e54067828e0bcc20185d50f6e0c8c71f8601106e1fac3f694a10106010c05480ad284620cc00f806300ce1a3435588251c9d17560a393dd0f7116f60b39624828f0bcc0a3856285e70fcc1fc802506de03042de87b705e617543ae876528791b4e41988370fda1abca5085ac8b7b1ee430085ab05aa44dc3d042f387e603043db878b07f215b41c68833000e1abc2d6804f12f603aca2c86d305e61f1c3d185bd026e2c223efc68901591f760b180432d291f3e0f6881119d11f1e90791d3057a3e3a035c06b1e191cfe37d873f260e018cb5b80a48dc71ef437182d50e1a035e397856501ad1f068e98331246d1e163ac928921060e5c93d47578eea20ec02f81028e3326244c69333262e1a4438c91a124660b2c13c47198e321bcc8e9875720c91c66944875721051a463488f8e81e301ac76640838a8203c4041928125064bfc7c340838a8209e438c88b926ae1e143e092870aca020a3e0c623257248da3d0c7bd0dc61e8404185651f191e863e2879f8f423d2a16ac2d525010e2e1c5879e859f1d0c3c183a10f6a0ae4afd82b3059e114400d92c5261256a43d7470d8e0e1c348e847bd8daa4a1a3ccc6e30da645b43cc83870e1a3dac09b85672a250e46883911d057e45921c5c38b20da0e1483a438b87220e2c8f647a39e963e343d0c3311ed51e7e83e9205070e48b23ccd1a123220e1c832478b81aa4a123c2cf8d1f1e266c7c540f1a3a2474c8e78f4b01e2472a3becc7f1906210c64047738d4a1aac66f95ef2be2019405481cb0b065b523b7d22d23920cc493e438dac0a328a0a3c45f071a297c0a347598eb20b2c7c78f13072e3e123acd1d320ca0e5c8e446838e5e1c343a995352b49150634185408e6342147d9834920c9185e8e4927d069240aa27fc4ff0c2e0d24945839521091cb652f81548dc7010490646d5a39e0cc491946838d060afc1628f4a81074a2c94391d1246a3e34906870d01051b4e84286d1a0ca0cc483a46c58e1a0b2cb2286f28d233dac3ab8f128d07473c7c582bd241519d630a8ec4828f051c88e438d8cea0e349078385246d19d6916927f07124812323c08b0bea5f8a1c6c393071a47b2311c7750f1a266c38991ce8c2f474c1ca90648bef3ffc1a4919089ff40cc1ca8fb286d70dac50544c3a39a0d24816405b89961cf4af890851f1a016c2de81372939117e22f920f23da0e3c836445f88be185c1c4908688bf48dc1ca907485ab472c198922e81ab48c419891cc8083464419891ec80330064323804100324f7c41986af0f624ed454e40198ada036c02080190f561eb43d38027284900662b6801924b201042fb88370cea495c3e185d305aa18a431196bf2d464d4c261901b008e495406a907885ab010400c856d0bee174c92c867524ae20dc3f687eb10160b5422f82a885ab0ae438384ff26fa487c19192b9131a4e4c3ac87530aaa1cbca5091f524aa0b542b28f748ceb1cdc3b686110c4503567ba80b3025e0352335c2bd1ee9027e04f901a8cd35afc41b45d39ec2174a261c3bf20b647d41628f748033130c00c86478c0a1f0a314d5d9175d188e31188368987036c41b856d0fd601043f29519003217dc2fd94a301b620dc3f587e52a321f0c31487430e7e1d0422f860b05520dd402680bb27ee20cca088817260d117e06d88370fd61f94a8c87ed2a623d842e989b708be130a314c0db106e1faca1e45fb979607e65e78843179107a60fc81e90cc5006600c94ed01b60104a8c8823106515b6b0a856d108a210c608456d981a0f6e4208c0e81b70994134860a8033010439b87b107b615b49b485fb0e6e26ac06d82a9003218422fdc0410c1618442fbc9f713f915b6a7687370ee24f7c2fd856d07ae58521edc5f705d601041ed8a7501ce3e0a311c60b171621e2308c2690f0650922fdcbcd25a22f3a2b6cbb72bce2ee21edc0410f62165c3b68041106e55342b683db0d8a1b449da864710664b74413882329ee)))) (q (q (ReplayFast.packedGroup 6 0x40e04583ff006a0d4c01c81bd06460024992839b028257c4081414181160ffc01a8039037a1ee41918009264a0e6c37a87470e8a0ab40a08219002600bc0228321271a095488391690eea11e42289508843302a4052858303964c1c419414181160ffc01a8353007206f41918009264a040e7818f4b1c063e3c7008f8b0282040c45c4141806a0024992839b1262115c0cf8759028106f600480350736068cafa95ef055e0ac47018f8f1c023c4c03787452d5605041cb8f850e7e49ca045c009006a0e6c06d801b011603f630487b881b71d0c43994c48117002401a839b0805006e01a8009073657b400d857680b75a8c02a82e0806b002401a836b05a2111201ac0fd0de2002416b80fd011648d41ae91d1064600241f9805b0f661d0c01987b5077e4a1c1598f8d250a421402c86f3006a0b2c2b381372c39016e1f9835d23a20c8c7768ef100124a2c02d92870f721cac06a8f8d19be1f74af895ef0396160c16d40d585961b14405838c80b71edc02d9284811702f4004808b0e860e9c15982d10379022e07e80db0012022c06a41bd81fa036c00480d5074e06f206ad28701821ee494585ab0c020b5406a81bd85ae100a06ad2350ef60dbc1fb83a30fba1dbc06a8f8c81b70024133873d0f6e036a045c2d1011503f600482d701fa1ed400483a70e86099c3d082b281fb002416b80410f72002407e83a50be203c20a0c563102e20da07ec0410f7205ac00480fd06ba0fcc0a080430ee620ca0a0c7b9064605042d58601037a0864944923725061c1c3bb87190f1d08663ba8275071e420c10c906484eb4684919821985964bba0dec6cd0efa17ec03e80071a21051e366877d0bf6158c03c800708ce2d420a0c6911f1e234c081d3570c4503f602087b902d6002406085ab080618041b783a30fba022c36a87c105aa1dbc3d1877501ab10448aa40bd802244f2020c0090e7a099c13e40398012132c3db873d04ce14940a340318f86416c3dd401f8662185a004c03910160024906803123ea0064003801f057202f41548fff0686010490580d50e9a57a41f7920920da04ec7ae911d20b60d5410c920e81ab1c1c07e40bd81aa02f207ec8e311c24e4c4b493490ea500e6018801f007203f41748a7481fb00e406ac031003e01043e1816505d2035201cc009006247d400c8f5d007202f47ff813b0f86182408140bd8062007c01c82f70012483490587071eba47d43e180bd23da0cac3bb85ab0ad6481a05ec0bf06ae0bca01cc031003e00e40048f5d006247d400c8007003e0ae41759191037a17fc09a814120da447490483550f6216ac05e920e813f1e4436d8794810309d404f4067817e0d5ca644009801200c407e94a2801300c40048a75003e0ba40188009055203f43dd87c30bbe006400f829d08d2119412c82272286020403395a2853b0aa43dd8019053a0bc4081806704e90bc6ad1827502050a7615487bb14ea006415c8f7520360a74081812f00ce41e214ec0190182034c1c980552c21089e0038b0d15de2aac57c86b90ce64bcca6b4103800e175207ec0310012007c01cc2eb14e9002600480e72c4e00e206dd675028d00e60188038801300c400f82b90082035406d832306ae0ba43e18019000e00242d580fd02060dbc1bc83710665040e02e83e711c62384429896904be0a749a4928681fb496490f925724aa1c1c3bb856a81b70104b1380d580621eec3e1801f0572182c17b8a690a7a17c401383230032001c06d85d310660dbc3d581db0e0a450c8b383e726da1e52004cf751f1a3dac1b883e711c6237c4708853266625a4b01800926920a72033c6d71429010600f80312846036caaa40398082182a018c031241a007c1fe80c100720b8c2fb4039803e0ff401c8041817e0bca01cc01f07fa0304018920d05c60102018c01f080203f400f83fd00ce0354018928700723d84671403985c6421481883fd01820fdc15c91d10e1a00e41778f8d025e1b34a8184ff0ace1ed49424031803e0ff406a806700620b8cad180c10572532c17781028063019c00f80fd05c60ff406083f70572174438682ef06ea089c3da84c309a6159ca81803500623faa113c73100be1c3427f822681ab019c00f82e306d5019e00f83fd07ee15f400f83fd018203f406a913500cd035600f83f701fa0ae406a9235210a017c1c386cd05e21ed4942813705de3e32178d2870f7216ac940870b044d035600f80fd05e21ed417183fd01820fdc15c86d101aa0bbc3cf8799026e1b32178c01f07fa03041fb80fd05720b8c22f87bd0da21c1c02f8227af96202c2b140fd85e2007a059c12f0166096412a81d9044e03f4a4446f182ce459a07ec0fd10ea218a366cae7000e2ada30bd16f115e28d2269c4d3205a04bc84044d3827a04dc7d9410386ea0174081872d0c2d0dd67a583491e05018e03192d68587011cb51401f803e134c161433386ea44c4199922c8cd71ddc9b744d3906e1f5c3784393a4b23dd492b92550e0e159401b95028667558471c41bda3ea48342ff81bd23210b0e00f838c84fb53b4109d4232879040e3ba883b0726040a0dec0350d9900ee19180ea803f007c3c5803b037a084c3e1816f2239084e0de801f00761e2c1768a752322058486e41bd803e00ec8fa878b0426007c3348fff23ea48341a1965b018100ee01d8333003e) (q (ReplayFast.packedGroup 6 0x178e25a887e8837087420d45d5a84634922e9c61b1719174616295028b8720ac65c45b789822a62149c4f5052508e632b82388b0f0ffc96645238a4627022c1d0171fed15f615e894a8aef51642f892c728ee50022b5c4ef072d156630986090d7a4f6c9bd96fb0b2a20bc293895f0fae2694ae44537a58e17b465f97548a4b370441f8dbe89ff182431c882f0d664dec41180e52582504474194a283bb184c0cb86e912b215640ee44d98b3617ccb7895251c09134e6b9800717bd132e5d2800718c5038e069827c81370ffc071809a87270d0c1c942f389b20bca04dc60f013512ae19184aa8987317c0038ba08957529c00244a191ca590223cc6672bc5117e2748cd288b3080c9f64449942a0d9a222cd4115de03dc67c443d91563322209c4d72671086610c84ad00fa2caa208c8bb28810fbe44d89a5284d0efe27b8414849b064ca2b97148467064ca2b82e48433076403c84ac81d74e6407541e184162f8a075c0eb1d0a1a140f082191662001c5bd421983c203ac742868527e6093430393b5096608640038143167234045ae421983c2086459442298d5e4dec65e974a83c303ac74286850cca4fcc1268607276a12cc0f083ef0452001c35d819726623182114ce850d0a4fcc1268bd717ea2e8c1148be9104e30442729415136507860758e850d0a4fcc1268607276a12cc0d681e1000e050c11984cf01ce4dec41787d719ce270c1048c4e84673a1433293f3049a12cc36b80c103c6065c35d8007187a56343ed957d06760d24a70826d04de101460a8401144107860758e850d0a4fcc1268607276a07841df81bd0c2608ca1dfc84117d6302c5d2822917b107860758607276a3a1434286650c9e19349f9824d27be1b5c06083bf037a2f4c5cd8bed03321f6c36181b903c21fdc5fb43bf89660efc20888411815104620887db10822f62208c1b90d8621045ff8bd92e2a0784b958fcb0d7e1344270888d179e23dcb4f843d1772101447443bf90822e92119d3f3049a2e6c0dc86c327be2fb45f18e850cca08cc5fb96210fee208445388ad10b627342a2883d077e2fba1f7c14318110efe3cb84a0853b27fc14e43a3977a20eca0540eba74203aa08ad2d30fda19d408a882e83d31f5c3f69589110d04560ed873b103503ae9ef93d70c0a1a64325867b140207a42cd92c72eaa4bb454e804f022a0d7c07541e98c0a4f5c33d93df096607a40de83a3077e0fbc5bd8b6b04124ffc5ae43ef832e0f9c4ab88a11cb6086c10480cd1b1a363c2da852715fe151403d85e310dd0f9e37494270a4e299a1dfc1bd0dae209c23e81ad105e1f5c1df8aab16f63fb45ae43bf832e509c4ab88611142086c0698355161e2c4457787f703ca55f442e8567069243d21d1cbed157a2fbc2f183a2874f1fdc65643a3957a2ca45f6807b035a2f4c17283a283d34f7c00381e917fa2b0c60185e3000e2b0c59893df17fa01ec9eb867b181218140d68bd703320e8e79383a308e907a600381e90433210459941e983d24f7c10c884100f6001c9eb867b0c0a4f7c60285e3035a5c5479380ad0747161ca404219800e08621cbc82109110e4e1a491b4871731740038b9e87072bfc0038aba86fb2b2c0038ab286eb31640038b9c86ab2c1c0038abe866712cc35d807081b7080c62740d581aa036a179c4f109de30b2178cb2722be10e488242e99dc22c7471642e19e62452c165910285ab45147ea813b1e6d0b4660a95d519290a7614e8eb31aed0a7695f829c859f2dac2788b388567547ca6e429dab26311a13ec1972b0250a2038c07118f109d600384e509be2e6212ec45908dd08664208bfe83d3001c4208ac4801b14dc0064071913622844d2807083a313945cb41bd82862fc20a3cefd1e160cc477f4141800a3cf2081cea31a3103f62b88ca681ab0354198832f2085036e9239015069246b206ad1e9066e3fd2059c0b3201e04dc7d740b3825e04f483b408d9b7220fc6db4045808a280a045c14d2fc50206234825280df09a496f92730b86142a035c3f518bd019647591f280b319fc3f3881a808b001c5404041839a5f7a01cc015083900d62ea8021800e15b200dc04507050066003862880170efc0bc85fd03a1002600580410f86002400d80390032002c00482d30c150066004801b077e002c02087c30e860064003803505520ecc0e895f1056617f404080210c22175201ac00b00821f0c004801b006a00e62f881d0806b002c305804d00160974305403389de372a00dc00b00821eea005c00b05ae0022005c06b001200d41cd800b0b420b3c3a1803303a20efc3da80db20620acc7c685b7210a56a41ff805900de022c35880b3047d002e00580fd00160ffc00d400b80d64a2c0048035264a47447768ef10736100c1918039250e1ee439580d51f1a06f403295f100161d1c3a2808b03a6086420980130b060c8405681e91e2d022e12a916680d7002401a839b00d60b3c3a1838d05660084308406b81160ffc01a8009073601ac046810306fa4c8422480c30dea1d1c3a283210a063c5c10882591632114435584aa820701d4046803507fe00e400493250736099c0a38103071a251c41b87d70715040e22b8784811b00d4004839b0dae2672035c03501160ffc004839b04ce06f4081837d264201ac37586f50dee1be4be98f1704b2119c41b808d0fe5) (ReplayFast.packedGroup 6 0x18cc66785270bbe162208dc4670ed61a3423b81c71a8628e46a48d2d0cce20843fe84eb05f6350444894d90a1602740fb82452a3e046a17dc5e50d9e2d2c4b54293807a04b41048293097a036414bc00708f21ae40ce8c77113623944d2896d0c66333c29392c7036d0a4e01e8293000e11e436582770412019435c86bd1a8634fc6a48d2d0c26179c4a688210ffa13ac4b5896f123624fc7ce88a30b2a20f43cb82971a8217542f8975506be2a7214bc43b19f211a417d8b69190d0a4e233806482ff1ccc236403d8d9609dc23b8065007a05fc01a403d8d9609dc0328007007a119c1118b1115de2be4bca899284470ffcab3403d8d9609dc23b820900ca1ae435e800708f203744438b1115de184c41084bd033a119c57c9463121624344d2889f12ba18cc11185950a4e00f206ec68d038e1b2412483ff052e119c013814f01ba1ab4359820d03e620bc66888151022374c0ba427788ee133c207800884c3179407b83d925cd089e149940f062507a642495cb048906debb2976681bb092406e80ae829f09247eb41158d9257d444096aa81bb071c364820d126e08fc20f810f0dee1f442e9407790024b6a032c07708de037408a80770d96019400382590d723c5c01a961b0c1a082496184bd10ca179c1c6808d07fa54ca08ac077000e181a03bc0dd00ca04540a78077036e09c44138195000e1b5c41780d908fa1f5c1f7821a836f19cc365800715f2089ca6b82710a9d01de33986cb0d7201dc30685df036e255c1f3867f0fda515c99b846b278647f4b9e876d1a0a25ca0dbc00710c22284a6b94091ac9053e08a80dd00ca001c35c8aab16fa2d941198ce516d61b5c0a7847d12ae228410d411581ba1b2c032825903a63c5c401811503d2098433f849d0fde1fb40db945684c3001c1198803035a3914130827715be25bc9d584650366325213bc5e70bca36348c28d8e84c31ae4a0492c31136177c18441e98ce6200c003838303d211948f9809908b9045600382330d722aac5b5965d113623944d2896d129a2dd48f987d70fda53ec5bb40dd800e2d740328aef0d96096439c80dd022a08444138271035a350c722882f280e1f5c6448d40822b001c36587391472045433f87ed28ae4b4c0dbd1fd2786569a08ac0071a9204545ae86cb0e720374339806515de34d41048d2d09d6208412c86c9035a350c7228e43212a0c5428581b7222e35042f289bd0aee4e9a08ac0070d961ce451b8a390d92074c40182610cfe0452130c0071a922d74365873901ba019457782591e2e34d4104882103a628dc36486bd035a350c722909d062a11cc67c84ab013e26349c9836925ba09842ea85f10665098667c8d490d961ce46a087af0bca0984394875d292609dc84d41b784121ae435e844b036e1ad21b4d09f28c21e6c69f8d410bce17c484c43158d66553441784b318410c264d283e6849f0c544db97d325765482114c77726060c2210dc4c71a6d05de26389e080e31ea43d2942480cb1ae4003806502ee19cc038819504520844413824f0c16535c44693ab11ca25bc9e085df09ce1b5c23e84c7043603341b485b50a4a14c42f0808c89cf1ae433984e68a9f177c446875b07cd139ea6b888d27561d6c4b793c10bbe0f9e1f380d8849f01945f242298d96001c114860b2aea586a114c0770bbe2db203bc673000e2b7c961807680e305dc03286b90d96001c39c8d491a5a03740388d3504e2350c51b8a39122a13fa038c0071a5a06ec06e8a370ce61ae4104882100e2598c4a34071800e28dc51c8d4304121ae435e86090b0e103c0384177800e181c3088827000e2d7411989eb13d218247b0814f105e161ca0c84b312ae1f5c23e88fd2e6e10fa0a7c827000e09c4119882f2ed22dda03bc96f00ee3592032c6cb03a601946dd938d1e2e0574087814f02b6139a032c6170d721b2c00380650e72586c30694092586226c4d281772e4a14920bbc5df000e17840468a2507ce14c40a140658d96185c032824f0c1a0ffcab3854f02ee08a414b460d800e11f42678559898e00222a7c54f01b218241f3454f8d72001c4ab875b114225b4a0493c10bc23632127d4572e7a153a114c5fd2e4a08a496441778d96001c0138d8f14f21832032c8030c2e001c6a48a371a6a0824410854f1a8601946a0817723e61f5cb3084b3049e103a0bbc0071a86185c06e8a37147234fc2f0949909fd01960038d43146e28e440186b9021e0a5c0bb80650c46059c2ac454f928e153c26746238b3632f4a5140658dba019230bc00713d227ac3038611271a3c5c413938e8c23001c3658b5d0c0e27ac4f48b6b0c1b12f400484cf0b0f0ffc30480e726f64e1a2a7c3ff0fda17ca225c2090d720374a25821e852f17f414b865f039a112a14bc10f18460a5a06ec0070326065c06e43698a9e1944a0343138ffa13d4a16430d81ce1b8a127c3ff049e039c304858706d24f34ad99009061a0c4c08787ae8c1735dc41f8d748c0f2dec41f8b7c8c0b57ecb1587ba8bff253444292ca84c31e6c13045778a4e0334a424111822215da160c2bf0d0503be16080ee82cb059432340a38802028a20dd423083517562ea88328bf70ffcb8e401f857a007a1efc32307bd0cfe003833e807f10c401f42d985b21f72078c3a501e101663ff80588bef03ac37341d58ca607522f9d4230c19))) (q (ReplayFast.packedGroup 6 0x5acc1b6424b9c7e087430a868103965b5440386630aa21d0416d94fd0fda188437d86f90dea0b841b68365017e00b402b81a52406039c23180a9166a261c18483cb00d2092c1c6430b975e12d45d64309889e55340c842fb897a3252170c46304010b362c78f9f263e3d3a013c56d004e1ce2164ce192c610b1e5e48bf709f22e6a14bce611c1a0d24740429385260d1c1a28fdc85273f241a591108387070c7db425b8186032497286b4849f485c36f832681fb03f456c421b965e303c5fd81b90cee01fc4bf4215842a0c449c441b78d561a94a7e81da815702ac0db42018d024d4caae96a310950756100832082ff06940c840ab82fe2b1c27a80aa836f2bf456784f315d901de3448076832f065c7d1948a82ff13dc05541578d56076c3a0852e807300e48a340ff90421ff407f414d8fee203a08dd5590bed04565cc8291172d028617080a11e5a0b3488740dd8dde1082055cae509f22b22050c2e105920b1c79d409bae2637da047c6150a6a0fc2032c0e70c1228942fd80ab2e064d4c224403d803a2592013c009098e0302012c0dd0422026c012800715162a2401396d31b81009e013800701ba026c41382110d924aec2ca802501423734338806515121ae42f286cf12d624fc08a841b1b71009e04d80a1004a00f4032800701ba023c013811a8137037404d812d014200940038dcd1b8e35240ce87db2926179c2f286d71b7214dc6e0409b800e019401280a1013637343388dc71a922c44a10819d0fb6092434e89570eb635dc47e89af0d2e1d2c6e387db1ec2307ca5184b308fa1004b4f8ca4813700f403286cb013504562a295a10bde03b408a411b9512093a08ad4ad1a3502860128065000e028409680dd104e09c46a48dc7033a055c4178bbf1b710286032868d004a071c01e800701ba2a2c5448b11011e092434e8fdb08d204546bb8d1b029a3294148811b014236e208dcca51a9237042f086d70c1211f4b91826f23290376012803d000e365a012c065000e20fc01280dd02362a1420d414584de0e3208dc0252f2203760038065007a20fc01280dd0d0218540e386c90d721b2c08d8d95011a47e454287390422209cab486d7133e1ad423e896b12da165449f88e50436064c9c186310fd207541f885a50a4a53f42e087b881bb037408dc27114b6046a06ec6cb1b2a00d48fc8a85012d009601280dd025a20fc01e86cb000e03640a28d95104e1b5c41785370e721f5c292819d1911051606c802501ba04b401e80650d9605140abc76b0dae54c42348403041a52b20a2c4670ed6001c69a8d6528c254c4306819d07e60ff4684850b192a57ec27a8291217207c488f4103894209da012c103000e11e406e86b90d960364012808d133e1b5c4b6847d0e72239413b402580ca209c108812d0d72001ca1186d7105e11f43eb87e50fd6034c01294ad0a0a377c0769097036e1204a8c92e70eba5b62012c00708fa034c096815704ca09a401295072eaa05120abc0d30422019423483df028a166c2f896e927a1051609686b9000e06dca4992e7033a1112081c0dd007a0194365800714b62974b0d8d911b1a1a342f38d350c1a0674a4993a70fae149c0ab40dd80ca00f4365809b01ba01943658103006a1a740bf4103904e0194003876b0142275ca3086d7105e54c43f287eb2a320512050c2110d923f6c05082ff0ca2096a06ec00708f21b2c032803d0136209c41f86b901b2037401a808d277e3f6c185882f01da040c29287d70e7217842a2819d20ae171a06ec0d90d96019401e809b104e08440e38007284620bc06e86fb002e00a437f89d7293e089418586092df61ebc74187be81bb1b2c032803d0136209c41787d71ec212cc00386d708fa11e435c80dd15de11a40ce8ad10c4a09bcabd409b800e296c04d4277833a086a106d4610ed60eb4a9841d58c2a166c7bd4157a3fa20bc41b81db290a0d843b2872681bb019401e86cb01ba026a0a7ccd701810376003830b004e05347ed93bf04225f7434686c90c1213fc3f5848502ae16d40ea8ecd2b66174a04dc00714ba586c1c1868d0492119c0a78d35041a183405781b10136037212dc76b0c06518496e839082af096c66880532df5053634681c7049211a49df93cf020a02bc0ff848b093600540ab814d06c5096e0e382491c2d093e58880978422071c1248c230d3a5f743478096811f365c1858b10807b00f4003808f150a060641f8a88811f0194003803d2f2e1b2c51b840704ee0c8c10486b915122084a3189931216243448789a5113e023c0c09456811f001c51b89d304b6099c13586b90d7a29f4ab28613033a53ec35090b721c21f643bc87351f4100f6032803d0d021b2c23b800702361ce40478035049e106c046424f897a1b2c13b82090d72001c33785e7129a25ac4b6896f127e2394451965d0442064c06686312eaa149c292854b0a8a04bc03e85692c3e0e343a5879707fa1eea047c6cb00ca00f423b827702360ffc12486c9023a023c07380ab0a4617cc90d824f06cd046e0e394570fda5674233882f0a421acc0f8939d0a7e08fa01ec03d025a1b2c10486b902361ce4a8684bd0cce56240ce8c77052e1f5c44d882f134a1abc31985272ec5046e01e80650d72001c34682930236036425e876b04121ae43339589033a31dc3eb889b11ca47cc4d2896d0cba) (q (ReplayFast.packedGroup 6 0x100e191840286330c8c18c43f387e6030218fc323063d0c76191831c85070a0c06044cf8646133a073c0e70181151e97b9527253d10f6260851a872b136c21e4393941e0e4c1ca453f82c650aa29dc3790f8914de5f3840717bd14d655c84071575104698d9583082114be137840f800a44421c8d619081d099e21683910692099a296d0ad2152110c85145278f0610ea0dbd423036d042ea11810a80af508c02b4157a846055a082d4230209023ea11808e8a47508c2964521a846558a04bd423012d01c6a11807089b3508c26c4519a846161a159d42305650036a11800c80df508c0374503a84619020a5d42302951406a11852e89fb508c27e4089a84602221f8d42307e1111ea118446815f508c05743fba8460fea241d42309051206a118480844b508c11244ffa8463812273d42328491336a1195a6898f508c9c344bba8464f1a25ad423275112aea1194108943508c31d449da8465ed2249d4232805121ea11976c890b508ca5441cfa846073a23ed4232c9d112ea1192de83b7508c0ed4449a8464b02222d42311d510eea118702805b508c016432d88764794196924488770d1c19a91a882d716cc0b585ac88235214ae8440fac1e1eea1ffc2f32e0e318a1fecc2f090d0a4ea8f848b126d0556149815487df123400243e786560cdc78043dfa49e40a4194922a87b340148644395a3b2283c19d926487233fa4927833b20510db6a8a8c3a86cf429485783371f710d967478ea706563a4a135ce91163a383a133c33d203106a68f583431ff1060691f900c82ef160c81291bc818b200c285401786da0d9400b83831419005e1b689fb06da0e5452681c1018a296c1c88a3706ca12f400b822d033a29f2062c36d072a293451b8365002e29f454489fb033a009450681c109ee05dc1164017802e0db44fd8365004a28341ca8a4d03022a1451b826504d61fb406284111511005e1b689fb06ca00945068395149a06045428a370d9600a400b826704d606a4119825306ce4244221908a872b0db40c08a85146e0d9436582650052005c135846713d219cc4fd81a90466009435c8a0d04a654242599330872313c45444383804a27ea0c0c36d03020d92062d3e10326166425980c486db0d94421800714110da61628f4486cf27a451b89fb06ce5734542436793f628dc0148017035227a473b945714f90d9608d804486c712d4209435f889e24da199cbc5000e33e2193c8272f6d0c566a2800717a90c2e12a8ec685f7157c7ca42ad8a320022155d22123ee0e1c83d424b8a1a0a748a24215842a30ac68784e51a11085610a84e12bf1085662b84e3189d0806307977482ff06eca5f40cb84b20912062cdf929cd026e642830b000e0bea039c7f115aa14ec39340699b2a001c5f4405784d2538a013c0270df6106a013c6f700e6118c0658027018a108c01e937f02360952013c02700d2201c37c821d03961a0430a86c90cc615440bf882700ae140c04d417f804e072c30a868100e6032c12586210dee05fc211402780d21bec4a38026818b3d84034c0cb08c60804039824b0d0218540e586210df2087410a8403055a1bec37b86eb2a320aac0758807099e09544138501092612441e6855700d239a47308fa51c1901a630a92bb018a01a2156c21d0396133c41380570449085607580cb08c601cc12586810c2a072c31086f7099a108c01e937f04aa05fe22783f3001d032e231807304961a0430a81cb0c42201c37d86f9043a08546a584610d921a8c35382ab055a049c0bf8403005a0c541af835101950c560e58807042a185434086211c7e352a10ac24b08c601cc10a84030a02133c10a8467004f046c01342158496085426683f30a1e1a0430a81cb0c42118c100846708ae03ac36494fd100e198c3a08073043a1544054838d0ada00842b18f63004a151a10ac24b07e6201c37d86f9043a072c34086151c7e198c2a882152722517c2874215843a072c30a8681100e38fc331855108ce1bec37c817f005a0854287863f00120c4639c856d004212f4b0d41739e2e108a039c46300e505c626384bb09822f8a039d3d908ce01cc12583ff004d057e0af918d071e41820afc3950712418a039c1cb0df61be412586810c2a08740af94fd0e761cf435183ff099e015c1ff863927b600b49f7897b00e5057e23380eb0402072c12588070d0218540af87430e82198c1c6817302e237d20b9c6a3071a16c40b18df482bf201c0e586810c2a057c0b986630e920c443538451032105ce0af824b02e61ee2189c0df265d057e37d86f90c2a08740d283110cae1544016815f105a18b494f94b082bf06940e5824b100e0874340815e8623201c37d86f9043a1d24156863900590c2660a8007172905ce0b881731669057e37d86f90c2a198c2a8802d1c0a167c41785b10d66209c0af80cb06a2133a125c1cb0c2a1a04403824b0cc61d04a7e87ba8497118c1008467049603ac37d86f90dee1bd410e868106120c4439b838d1d6256ccbb681f303ee0564318971d0b5600d47068e6d026238ca188c0eb2bd60e32184c7430e7a1eea16dc3592969092e71f824b247a17ac125923d05b6209cb068e7885b7087412586150d02072c40386630aa248f437d86f90dea4a7c0168057063e39e2125c8070df61be437581cb0d02092c9f08835034a4c1c2a8852d08c6) (ReplayFast.packedGroup 6 0x133c2468497017e168441380eb017a008c06683cf08ca075c1fb946122fe5abc307857901921bd4a878553119e02ac1fe80d1016e551c1fa82c70bfe2df2068c4cb01a220ec07c905c82a30a540a883f7049a17ec312804f258d054614a8151049b133c1f7952c841703ac1294111822246a41a4901082230cc419b8ff081ff095c62240b7822202dc07f820b09ae001c07588430042119c5998673049a189a10dc13b1f8102de17f80b701d6134c233821b01fe0e5407580b709a60bfc00381b9165e0d8c1eb83be843703ac05b84d305fe001c10d83bf88ca2ed210dc0eb05fe02dc2698467000e2cbc07f84b30826086c1f188ff15810bfe17f800701d60f6a1cac0eb01050bfe00380eb18190a2622b83c681ff0c5407f8467022302dc07584d3000e210c5f040ff81d603fc14480ff000e210c5f540ff81fe03ac138802081ff044407f822109ca001c0dc80eb0b922cbc603802108e24eac49084650b6e2ed2088c0071086302c0dc8415166503fe05b80eb09a502de00380ff10860c5405b8bb9022211a4599411181fe0c544218111000e17241269394816f03fc4218007016e0bfc56240b7896603fc42184dd000e0f8c28d80b7072a24744928695179e4bf4bc3935b133e5c8460292eb17fd0bfe18a81110463005c28c40ff822206e400380eb0966303c07f85c917cd04461e984b30222210c267831505fe13740038271077e0f7c5e7823109b230121efc007096623fc2348bff17725a6c1ee85ba87a706e408884cf07be0f4c20ad4cd23bd0f7e0888843000e2cca1e9c3bf062a0f2e13884ce877f044400395da862b03ac01042ff8222210c0038ac5022213740dc82ff087a247497e972101da24949ad84b3016e1a544219787133e0c540038c04862b001c2f68bfe85ff04441f0800710862b12147ce9b1d3a5aac8c941118222088600380eb181d077617f850d079504463fe81c109ba001c07581dd099e0084041822125fa4f947ce92a52e42113434f80ed051e20f43cb82ff07f22b0407a811118010bfe1e3848d0795088600380eb099e09c460381b9123a222c2db8471176a11a459741dd8ffa070426e84b307a64c6405b891d0d3e4bf49f28f9d29ca5c820dcc0eb062a03ac39c85f907be16bc10186b9096a06e45778551096617240698221112e239497e896d129a34fc3448d49288234b413884670ed6200c6a18b5d1cbe206a0dcc55109fe09c425a8d430cce184c6a485af004a0f7c10184b3037234b40e084f7077e04a4a678b5d0a860bfc69f85e109b235020dcc4b51a9216bc6a18667004a0f7c10186bd0966200c2338b5d0372116420a89c3112e226c41c87d7275626940ee858a8b3700945e94551896a15446a3883f1a91154625a859b1a86191c2a88d4909e212cc5e986b928ae064c65a8a870d09166e3238551096a352400b861d0cce1adc267851915de4c146a085f10b365d5414a8f8115391a167338b5c8ceb17942f08aef044634fa323c3df0bf300942d7c4b517a5162e8f98d3e8aa312d469a44ff81d61ce225ac00710862f621efc0eb187e162c61e431f97a2001c69a43138e0e1cbc1628754856f1e0c18f428d9b260a260038be682f349948fd8385244d043e2e1831a821b1c4495c40af8d1a02ba083d21d07be0cdc80c41018aa2043206fc6090202037c52780e702f25d7c06f8106821b12d433a40df81be09ecb7d40df84f61824080810d021e099418984ab01be092408d92c70b5a54bc2ce864b106a133c1468dbb0dd61c7c3d785f8821b182420085870b6a54bcb1b82851069037e304810104ca037c11f85872099037e304817b01be0432087c04d008e05e2086c041056d04060868101020f4d4c0c24101821a040400a86090b0e0a242da871f02a21f0a080c101020e1824132802d09fe4d2a086c4010c121efc30484012b6618242d7810f021a1eba2d7c101020e1e043bf86c919aa099401684ff00aa16ba2e8c70b0aca174226cc0170b36191c9ed84cf09b20394413861b0295151e036802c86470c8c2a3453f864614fa208c3232c0d0c9e191841084b70c8c19340c18646096a02bc0570181093e191824e8a47148c060406580ca0302111c223018104461918110861b0c34060411d823a030228cc51901811a0e191942a8b7b0c8c2de40bd864602f2037c06f0181028e19180a28cf70c8c91e467786464bda281c3230a05197e19195488113022406043fb87f6030232bcbc10181194e5c580c08c9f0c8cb08464b86464cd218dc3230635191eb9280c08c830c8c78c40238646008a31dc323237d18ce191963c8c4b0c8c75b46238646290a1eac32307a9185e1918a4a8c230c8c534460f86461a1a306c3232e45180e191888e8bf70c8c4bd45f786464a722bfc3230afd0b9e19182e68be70c8c9b045ef864648522f5c3232f6d127624e80c081930c8c06445d38646499a2e3d51d018117061918f828b630c8cabc45a58646568a2cfd5910181163e19194ae8b130c8c9fd43e586460f922c3c3232635160e19193128aef0c8c986456986464cea2afc32325c909fe13f80c0851b0c8c146435b86b603021b0c36101810d5e1ab80c086b30d64060435d86ba0302074c0e90181153e1918948869f0d3c060435386a60302187c30f01810d461a880c081c30384060454b86464d7a144c3230511))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0e88bce81ff138427184ca81af00945d740b19aee02dc62640a397ea00946e4402f8be60bac16980ff01460ae42e98047005e004c3258589105a08140c0814323f602c4950848d249e499422183da81631c8c2c4864b0ba6004c01780470be60ae405180ff05a60bac41682050302050c075826501ae1f342b480b108ca05e48ce85628287050c32585890ba6004c01780470be60ae405180ff05a60bac416820503020c4c13d80eb066e060c06b922523d6488c2b484650ba2034c2b641838286162432585d3002600bc02385f30572028c07f82d305d620b4102818104f64a8424681a903060bf40dc41a99ca2394c86990b521ae170c3e2836f0639060e2e983eb0be603ac13280c9097600820a1c5890c96174c009802f008e17cc15c80a301fe0b4c175882d040a06040dc80eb04ca3df41f38f2303063da43c380c909761eec3d5856d092606740a1418184f606e413281812542123412f8263068606a477c8f050a2e1e1c1b880c884c73e5c18d8f2884bf09ec0c0848d0372099413182b70276149c194837907aa097c9aa88df0a2e0fb21eac1b9063643e2194c1b9217a0c6e28b82fd85ca08cc320815108dd0ade81c903d2006410438585650e5e0de479742638686098c15b85c306360dbc17e903720021f1481a42fd86860f5419482fd1f850f5617e8fc486e30b943dd87ab09250ca61b783430f8a3eec17ec7bb0f56145c24982e4856f0d0c7148e251c2614ec71042638686388c70a8e270a7638aa102c5f305d6174c009857701ae0adc3dd41a99bde37c435a41839bfa37ec35a41079dba3b7c35a40d78be60bac16982b90ba6011c017827b0c9606041898107247e060c19b81a90e22489406b8f68830709ec3258313247e147413185f305d60b4c2e98047005e06e42c483d9244e3df48fd926f030602d42b2805d0e5e1c2c1ed88570d36102412f82fd12c106060c083430652168409d8f70830306048098f0b207a400c82083710aca1c2c3978f2e83030cac0d4818120223bfc3e283d50ba10546326976e81ff17cc39184690cf65d8407f85f308d2028c2e9801104f6192c391882d0cf61fcc37b87c91ef216cca0386a3040903fe2f982eb0146174c023864b0b121f5cb41882d0cf6011c13d81b90b6a501c2ef87bb2df603fc25788871f4e0df40a880b72926067455e40ff80260044091812507824e72051c64b0146075c07584cf04a6125c62240a381fe19ec2f9864b2a42153c17587bb0ba61c8c3f987c90b5e1a9c356801105a6028c3e185fd0e122c6462245af83ae03ac12a8c448b430ca491f924523e217447b843db8be60ae42e9804704f6192c1898f7d24d647ec937805d27e21c2c2b2869a81ff174c00a80110c9617cc40a82d308d21194408881703ae03ac3dd87c30b4203fa0ebc211099d03fe35386ad03ae03fc33183db01461c222d0c6b30d4e1ab424b85b08a4f3e5c94892950ba2484a25fc7370a4d081e3f587e5105a0c4c10388151c36387400b87bb0f06546418d431384f6407c81187110ba6011c78085891f7e00bc2f982b903720bac16990211ff6159402e83131302261449688672f4d12de0b8831f097e12dc5e9458b9ae62f7462395b911362694a7d8d708aa335cc0128bdc8a87095488a453f961a009455e4537893217ba27fc71b28b51396233868d01021f5c3f287ed0fd6205428684e509fe0a744058537294603ac12a81af1346447a29bc0eb149e0d6c14a82551faa447c88482c122e113fe07584ff055e0724a9b81ff04aa293c30244ff802e1272272c4670a1a0a740fb81f301020b0c23397c3037213768a99109085a425226cc007037212ccac480db1ee506be0dc83ef035e001c64a8cc5193d0e160b681612a7102062328b7f01d611a404081b9070a17243f287ed05e6143c20f81ad212a454c1198007016e14dc26bc84309950e1600b84ba810b0e14042408181d6020226ad4951cf51216484881a88e311b423781f305ed116615c898703e611aa226c2dd033d0ffe09c81331e0102f605e904a878f0f1c88643bf84aa0bc2179c21507fe0bcc26a80b7186d0d8e1df8362882b0ffc10a41738162547c0b9842087eb114c3e6818f01620902178c2f107e9104e0dc8461049a067a1fad65321410fbe5ca80b7175d0f7e9e093b102fd036606c8dc287b71b1c2e543d781d6584a1e2c451089e0f121e4c48b0a190a2614483c887a746dc926842d21a90f1e84c842d22ad0efe1df91db086247021dfc439085a49e21b1d0df215a10bc8774113822611d2098d1491fb204c482c42ff816e2fca0d7c0eb182e02dc65040bda08a10b482840ab83720a540d78005017a02ac14284cf092e1244068824d07f2170c2bc41af852a001405e80bf0b4202ac14281b908060e7c1cd84cf007614fc24b84990922013c068824d0d6a169c1b1826f05fe10b4845909f208a06bc84c4363a226442c8258f2d0bd2443217fc26f000a100c1cd839f06de454c828915d0eae446a12bc513049b3974722842d1cdd05460758acd016e2c32068ce611c9210b473840bd891a2652055c40102a2005c14a84cf0046001403380bf092e1234248853f015611a4b418485017a0fdc16d40bd8372170ca908e49164e39c2055c2d7052a133c248848d092e02fc055846f07ee183c2bc84610caa196c2e140ab852a) (q (ReplayFast.packedGroup 6 0x107407583f904ee09541f983f90f6e044411080eb07ee103c1cd910f073e160c1c6883f0e9e412c63180f52d9d09de1508111037203ac2598dc32afa2fca081c3f303720fdc1fc8111083a0a84081827704de02ae07583f907e60954055836884ef327c11080eb19421adc0dc87b90ed6326c4cf896d11ca09dc5d74103854210741fc8111044206e407583f307ee177c3db84cf04aa0e6c1378ca1193e040c1f7439b86de444c8879111081e1cac3ba839d073e0e6c2489109209643fc276849f08490a861f983cb054112ee87485e71b610a861f982a1063347fc26742a187ee11d4236801707e6133c01387f10fd21202110c3d9162104461f98319083a06e4137822102221ecc3db82a106d33b1c7e49111222644341cf839b209624ac87f411187e60fe418c841d022206e4137822101d609541b78ec72222443c1d0839d222644243ba8425132e562a150c3f9022212d2110c111083a0fcc0dc831904de0fe4055c0eb099e09544138e61064602ac8884111883a06e418c83f304de03ac1fc836f03ae133c4138505140a0e7c1d283ad096204442fb8557027a12fc002821d9ec606e413787b9068a0a846f982c51d1104f641786e5102a1f3438d821d0fe504461f983f901d60c640dc826f044210742678505140a0e7c1d2811f0222075c1fb813d09c24e740fb84be827b001c07587b71d8e3fcc8f0825903ee210c7a9813d15890446003800504b207dc08887b7087a210c56285e518090cde25f81118976044419b8369231910761fb832707e5088607580b70442130a0d9c19903650636346818d083a107cbe1803d0ffe47ca110c3f9044203ac1ec8b2084430fcc1fb822103b2075c07584e188e611aa110c3f3099e209c28281d707f203ac502839f09620e940038b2f1f9a088418c83f70a7a00840dc826f000e03ac2338bdf01ba137c8c98f4d058a01f48eb876b17f50c6600380eb07ee2ed400383f72bad0a8615c8319037209bc25f8ea1232e3d448eb87750222017439a883b01761e7433b899910a60a84220844308da11ac8e1868d068a52940ff845309090d1607584cf04aa169c7bd4087930e0fe41f983a1075a0eac3da82cd010e0c640dc826f20ce13847a84087868a0b2c15f826f0372021a1a2c4e3058a0d147a580eb1e5a59e426744e39e864184270c137098b0f645888007158912fe8cc91e5058a3d4a25dcff11fc60b140a344b581d6095224fc05f10ed10f68d383371fdd108e211912118c213a46ba4423a24236521ffc3ff0813102472a84331d29102621484271c950ffe7748e97085a395a1f5c3d915890f9e1ec8ab087c3018401643d982360f64003884315810f661f0888707b22bbc08d8b0d006a14fc55e837d033a0f9c57f882708ce2be427b944b150d0f9e08d853f06fa2af41ec8aef006a20842b78e8c87c30f64577811b006a09c42338aff15f214fc55e97d506f90f6608d8b0d006a2aac1ec827128ae2bfc0c9855b07c10f665558aef110e046c58683d90fae477c1f0c53f15950f664438aab023620dc259853f157a078c1be425f8f061eea0f7c0250ad9041e13d835a80ab0f649a982d30c2a0f6430c93530e4a1aac02a84690fe620ba02ac05507b60f6413d81ab00020d840f786a9119a4d4c15c80eb04b239f47318e7f0e0e1cbc12f40558c3618541ed83d900aa09ec0d886190b92108c0d5800106c207bc1ad93530372155435686ab0d52394476881071dc210c438387771dce1e4ca7b82d3131a202c75793930e5e1d421edc6ab10650f6630086a90b590f565bb80071659019e03383d90372549c267824d09220f521ecc33500cf019c1eac0051cfd0de617881b8866b39fc72e83471ce5021e7b28f5d066a3d5a01bc56522aa00dc04343459e8a0cd47a94333800a461a196ceed1c5a0d14752420d8192127c1064319865a1ef2106c0c90bd64a6c18c40f386722f4a06ec4a30a96005406e402b8672046c6a2820d066600ac09681b9002e2f4c0128c3d04aa03cc7b08d490baa143c27c831f824e4152106c33917a6046c6a28025187a00ac18f8d4101ea1794096825506f234fc3009059041a1ce21bcc33917a6046c6a28025187a00ac18f8d410bca1ae44cf896b0746352218fc1b90253005c2ea402b867200ac61e837927a6166c6a2402b86722f4c0dc811b00120ce46a28379002e0f646a481291a7e23fc19985d51a8200ac33a8f61096d04a619c8017037204a42ea8d4082530ce408d8d450cde005c1ec81b9128e350c3098d490d7215142f081290d9e34b44b5846725fa2d745a483d5063d0f6608d873887ab06e47b0437986722bba109c6f504250dc6a8c87ba86831ea43d284448673001c25a811b17a9003636e86150cfa5a643108805001a121c98743298a624ddcbb1862f0fd2167421d42c781fe0b1a186c60906190c6e3b1852a862704dc1ff417f8cda05fa17ec2850cd10ade00b81da84c709a425f425f8656131211ac8170f9d0226b89808884330fdc25d420587c210f20e8c3311f5906a615f8f5e830704b404c8007043106066db800717f905e6049947f0059026604c8234827f04fc7488ea506823a5a09fc13f06720d1c770413f9dda0cf47694139aa36000477683311d2d04c609881391f5604fc827413982725fd209acd1d2292416409a8f388287293c3e140ff800e) (ReplayFast.packedGroup 6 0x39c21bbc5650c3e2fe206cc007033a0362168c2d1016e574c60941498c0205220c1c1db105d052633e83290a621d7cbc1400d81d6133c012828d076208240dc80eb07e6065401280a30cf220b400b84b30fae372c1be88210fee05340e9885d135a26d40de89071f3a220c3f495690212158c2b584ef230620f46de879706ee0e3c2cf800d0f761ee401a8b7f0bbe060c0a443b181d60094146820903720fcc0ca80a30cf2133c416801709661f5c23a86e51b961d843fb814d10ba26b44d781bd120e239424980a7019a2d6c17c83b087e72ca40128b7887d3094c7e743e78c2a5d821e6c77725dd07866688189280e214206dc1e10412036a0f0c1e1173505ee3df8a1502f50ee60dc84b327fd0ec62b5830f0ac50eb60518c608753181c5bc43a580da15cc2e68552874745cc88f910922ea3cdc387857c818f4a7c0639538839b07340e38ebe874306746e1439f81d6001c05b8ba3108a130a1ced2b504a90a465ee82911791045600380b702290e6e49b84fd0a8e1402198c32b234d042e49b810a862f0bac30141379d8604dc1a4843c83a30cc47de41379fde40fc198900e8167177c09b8ec714be02cc0e88fb48337030c05d8b5a818f031c78841878fe21fa4013843a81430c5c003818701f603ac00b87d70326133cb0d814506e20e6c6e4839d0986141c0e980a108c60a8c0d6819b2ae61fc43f484cd061e4672050c193002e03ec0c38317073603ac26780072c361f5c1b88dc9073a130c6e587f7028a11d48be93b9071a07cc24180a12bee370c1d886bb1e8e2b6a1cec00701d6372c4108209105a06e425980172d8257345bc846322fa028417c830f0912242c4d294211b86009c24940a1828a02821cdc0eb028a001cb0d84b3004a1ae41cd883f104231842788599045a225c472863d0c863e744b6883d0d9e1e5ca28439b804a051400384b30fae132c6e694910ce213642ef950d0f7e1fc43f4951886e303ac003961b09660df4012860b06e20a7441f8a8709950df600381b901d612cc6b98dcb28c6101cb6f890a86e300940038c611aea108c5434317830e0c5a050c0a12a710c5e075856c830f005c0c342a5837203ac1aa8bab175e2eb45d986b70bc5061e3f287eb102a04260a2837081f70424a0b818703e203ec2e48589054a19dc0a280a12e3a18241dc817c854b0df42e44109830e07c42e4858906fa1fb41cd846d002e1fc40c381a7034a1fa40f380fb0b92028405f8317005a19dc21d82a502125cba1cdc0170fe21fa40c385c90b12009c21d8317014205145ad41878b9216240758017035a18543f687f10fd211bc23a97bb0546061c9d9839b03ae11ca1cdc3d706fb051452941878312061c0c584611e0e196422340fb905a005c0f993d5035a061c0c587ed0fe21fa407d846f062e3c1c21d436982ea12bc125c221016e0df20eec1cf08c103ee0c481a52f7612c2050c017028a20b405087bb102a03ec1258475002e092c236802703b9092e0a287bb0ec20776a59849281f7051405087bb0e3620543df882d2a4e06b4a0b953719a21c540c480fb22fe314430086c90ee2048c23182df03b903ee380815305122c6c0ee40a1905a005c3eb81450f561eb43d38445092606b4a0b953719a207cc0f381f503e2062407d85c906c2092c236864500ca03ac09181af01421ec409a803484971eb43d581450572118c8e28369049614341e08fa684974e7414e81232266092c79b917307d241521b4c7ad0e021ccc14e850d0e12233a07dccd10312505c07d8145099e19dc2588609078205f21aacca1000e2ed2166c1450805096e319825b021f12342488497021d0b2e1018e64857b521441942b7800e08cc2eb42b5a4723db42b2923a82ab099413491b0823f055408f42779e2e11ba10ec5e70bca2fb49878bee8133060c04c83e706aa001c03f84ac81fb03f410e8b1500f22e0a11bc7cb056e009c3f94225904e17ba10ec0fd0ae201fc1f341a98a2a00220b8c4bb0a7d05560aa9211057a3e520aac2cb0351047e08f91d6828b02ac1f9813d8056046c0048f6102e1047e8c982c51e99046612a8154822309640aa41038922133a06ec0d704a902ae1fb80eb022202ac06b83f3099e209c28281d707f228141cf84b1023e0eb41d280dd0d92088400b836f027a14f412c81fb0232040c25d81450ed61d7c3b3846d083212020a2c1b904de16442c686510afe0cda08cc1b904de1edc10e833682070fdc05583f303ae133c09e83f901d609640fd8505140a08dc29e81b90222035c137811f02320e9406e86c91d3e0b34081846d102a204c772413d8c8a3f3423540d781ae3282081c0ab01d60fcc0eb84cf104e14141fc8a05073e12c420b81d3027a089206ec3f3099e0fcc05581d707ee0fe408882e70be6040c0a2839f075203740e9860d0b0e09b40dc80eb096636ec31a8467048f0a8405140dd83ae03742678827096105162a586eb094600440eb80eb25f60ad40a2839d140a188a0a2c3cd0a0a133a081c3f7075a0eac97d824708da198424240ab87e606e41fb811107f2088405587970f5a040c13783a101d60954193840e820703ac6508c15193a08ac5d740ab837203ac1f983f70206051420e827701550a86b23957d0ad909de08182a107f2044411080eb0bbe09dc6e68c611b923714667896b0be20e8c6df42778206))) (q (ReplayFast.packedGroup 6 0x962023c6c90cfe000413894570fda3afc40d91fd039a547c02080470189016607583cb0002094c040867f23fa11943b68059002e06e4a2b827125564a6414e850d050217120d0c10f16b1050678b828c80a301441dd413384be0aa2097c2e30599045e3ba9242814b095c0dc4039800211ac00fc001003e00e40528f17149e051413881ad022e04cc002812e8267209c0dc8491092e0324068824d0d6904be00081ad0372444484e826f056e0fba08bc001035a05149a992ad05ce16f44d48201066600145ac8141231645e415b8376814b177400f4039803e0004075815b04a64e342ee401f800200e405281d3003e113c1fa81df0481007e01180a5098a074c36480010072133c1ad805306a20a5440181b91016093417886e5102e20b40a28663033e104c16080dd047a02f400f8287078e04cc7e48fd1085a3eda00fc0bd025e007c87f910f22023f2479682c50e5e103200fc42d1e36423400f908a81bb08e411f40a5800200e401184cf06b6014c05284cf06b606e40a2850f05e61372052c001004600e4267835b00a6515c06e87d7035e1b94228844f2616007400a80a5028a0bcc08f40dd899e0d6c02981b905e2113c2118067828a0bca029c8030002005c0dc81ad1c6e185433f959d0fda014c40d955306fa20bc56a81cf29fa076a01cc0eb04b1008e16685c88003119c0338001007211a434681b92f8630949d797770922122c00e8015038a5a8c3f680230b92037440a811720160b2410d96bd2c9a09bc19b816d081d03760dc80eb235e06d410d80d9034101b6a9c8c510f85019e0338001007209241fa406788d200e4000806708ce008ebe193af0b921244166802316b5019eb51801508ce4eba000c03908d2005c0758467102a0374000828526a61c8c2a592ad2d4606ac008801300ce01b43f687e5007e04ec3dd8391093a0d042cb850b024a0aac20e406d8506019e01c80010e4611a42a585c88003019c0008039102a005c03681452a721eec18787ab088904567dd8fe3085a3ff2036c00101ba00e440a846708d21a3407585c9050600fc28581c7022a57d4036824103ee047c00c406d8002172414181c70d92037401c881510221a3400b86ad041e198c03681250682105c3dc4115838e1b2407586d3048a1ab40fb8019033e047a033c00100ce17241414067800217240008067052a00e440a87bb038e037423380390d1a005c3f6882d0fd61f941a095190a164e740f482450d5a07840ff406780020a5406e8039102a119c23481f70fd61f940758017093a1814103400181ba00e440a8469002e0b343f587e500ce045412d87bb02121704000425b868a1f0a08ac06701ba03ac12a803908d20374166811500ce07dc0f588151022119c34680eb0d92198c0d18207930e0062033c46901ba0b34529806700721f943f5846901ba0b3440a80171f9e58d4084825a80cf11a406e82cd0072019c08ac26b05d20d2419e820680030004ab84105949e56c45ad40dd8072205423387d708d21a3400b87ed0fd61f940848105052204540c9917d03e2133c1418a4f0b46116406e41158d1a005c1528105802e00e43f287eb102a04243f684670fae11a434685c90be60b5408282cb037209bc1958115000e06746e38c5d04e6224c6b841158a220b1c08a828e865714440dc80eb0966392c726843f215a067c47d821b034201ac296889f0b32311a16ac03908d217242f980170fca1fac40a81090fda119c3eb81b90966064c0f981e72a6e0abc165826f08b210fc47d889f12aa0b5410893cf1d06123419b42d581d612cc288811f04360684035859929f60e2a165c0390fda119c23481b901d612cc1aa8629000e00946528c9f191e0b2c60a42a5820a0a0a148c0170a161434050810481bb03ac1aa8025054900065ad81b90002549c0da842d0655006600c80dc850700e426784e484eb06e407583be843702dc13a84ca83432fdc5ee84f7173500e618c8038831b02dc26b4115822a0a4201cc68d23fa11a423380eb0b92273c0c681c703be00e42858047047e07c40fb9457027618a40d0814508d2005c32e87ff1026107c3dd849d03220ef41db967d010e0a14141976b0059068600b868d23fa206c3b28182827706e40758007004a15446e5828d10fa370a023c145002e0ed41e087bb20d61efc40981a1074a198a01cc0eb08ce17240c6803f03be4e740f88038807f0d3400380250aa2372c275828c807311a423385c9046213140c68039037258a41b14039838e076400b81b9050a4d4c01c835b05aa24dc01f81f7008e21241f0844a807f086c212803f02760ec201fcf911f3600fc7bf4425a07610c4813421b9e4a086c86842d583e207cc16a418d88d208c426285c908ce06e40758255053a14340c691770b8a454c142835b08620b540f990948847100c884441da4ca407492f89b124410bee17d8f93251a159494942fb85f63e442b3928e85f7158417d44198fd21fc421d44178d8e1572203d0ff223610bc895437d86fa3982201d095087245da17fc0eb05fe130a1fcc0b718d509ce61880b71a2902d61398229016a3edc21c8fe0845344fc21c908c816b02d411442c1a30e3f7488882c1224d0cde137833687ef210c26d8bce876349a4218924a86573a941958e908067176468b80331b2504be7e88f33025e41421bece87085e) (q (ReplayFast.packedGroup 6 0x6e4075825300fe38dc0d697d70c2a00e41cf847508de0ae422080c506de0c3c05082a3105e208cb5684070a520a6c39486d90dc21cbc266936f0ed2461a062c50f09aa075203fc039018a03243e6803b0b92031c227839f08ea03ac1298351037215b41d4961b00fe06542ef909525865b0426140c98076172406280c7089e0e7c23a82b908a21104075825303560d440dc84230ada0bcc1d4836f032a4284845908f213a422438b95c10535031e01c846e818b00ec07582530b9206ac052835103720344178882d018e1f5c00b84b3018a1e0c9628039073e15b41d4961b0f56598424981bc818b00ec075825306a206e401c839f08ea15b41d487bb032a0bd416f908b1e36423c077909e810f1b24287405f9f5a3ea42168fb08077133c062803b0156133c24c84970192017c2e9872300260c7437e80390fe6543c320405f8192133c24c8497091a124401d8017037200e4a87805f0af21bb437a86fd2a420f9c223954125d205ac0b3862d01a1017e26780390192126424b81b901d6021c95d810f2a420c74a0b80d900bd021e06480eb0d920a5c9ed825480bf382c72c83491c9500ee267805f005e00ec04382e904d60d2419e8e1a810f017c2468499010e0394071803900be00bc01d808701d602842b183811d5238c41a48ef681cb039402f8039091a021c988802f01f6196cadf80a108c256f423840fb80be1264071808681cb017c24c80870cb2038e07d810e810f0394043810300be00bc01d81b901d6038c1358617099e042400fc01f01b303642b641098072126402f801701d655a43f4810f0ada5464069971d09890396267803b00be00bc043810301ca3f9c7dc8e0f0372005c075848d092e12641c98517021e170c01c856d033a0654b2383a90fe21fa420c818702121d8423640e58206017c017803b0372038e133836c810f017c017803b010e384470e833d1c5d021e043834906763b8a043c05f005e3a4c1a18ea6807700ec02fc0c5099d00ee01d805f035a0004a9080a105b5017e01d802f01d600e4a9082db00be1c6c3dd87c307ca184404382f70719017e017803b099e124424680392a420b6c1b787d7017e14dc06680170fe60f9c3e480e3025a18243df85a507ca039408581dd007206e407580210ada591c0ce858b0a5a017c85a90d10886433202fc26f067a0fb487090ed209242f4471844300be0a62071c4cf092e02fc29b84c50d06038c1a2963518a1038e267848d01d61efc2d28a0504aa04d201dc0bf0a6e005c30a87f10fd2133c248848d092e00ecaa086492a1e111c2d395b2807702fc01d971d04c6528a062c499105d01fe3e187bf04a2098a029c1f708dd011e00083ae8073005c00f87ed105e208c01c880308920e6201cc001003e011c235401f81d60004029801f07e6031401284b30372038c6e186bb027600e40a0807f0aa206ec00b827d104e0334263407f81d6035c01c81b900020b940d68f1720e6345c2e483d100fd050600b84cf0a3104ee06b802507e60964110886508d608240a040e3803e03ac02980c5004a370c00084b307e6142411084650aa204ec0dd80e30b910316062876d095203ac062876d00b2007c5f986b70002014c1f9866d03720b94110815d17da179c1ef846517b905760758bf30d6e19b40dc868908ca2f740bf83df111a2d1c10e40c581d6007c5f9805903720004172805307e606b406b80c504b208840d9807908d6223478d88030eb602b418094fa818b03ac029801f01ae01645f986b7002e031428c80eb17e600041f984cf07a22f2483985db11fe2f745f7884f17d9031600080eb0372014c00f80d7007206b4172846b002e423c28c807f8372133c13780c4803f03ac00081ad00a606e400380590102066403f8629003e00e40ae800100fe11aa00fc007000203ac12c83eb07c611ac00f908e82bb08c4267826f07ba3c5c062d38d214e057418b87c280ff03ac000807f0103001c5978843166501fe075800700b219b40dc84650eda001c259807f0d6e210c5f0817f07be4eac2ef89210f860f3c0a283f70a3501fe0dc84650eda001c07584b3181e2f7c26f817f0ffa222c9d593e512423f7c98c828d079e172410294a315810166aed8c0680a701fc0758053010200040d682530372016441385c904de031417f818d05ca42242f9882e818b00040d682b7211211ac142801f0386427203fc0530102000407584b306aa0c241f7818d193e078c5a0405980a6020400081b901d612cc02c835506120fbc16886b9031a5ec45a0405980a6000407584b3018a001c15b8059051a2dac2998c4e80b3000402980c5000e03ac25980591b962de42618e8b1b8501660008053035a03ac129808100b2007c84784cf213a391c72180c5000e036c25986b9043e225c47292fd120e25b403f83d516fa2ce41678ccf104227e41cb891b01721ddc52c85b90a3d01fe35c8007037212cc339886508ba4cc4110807f04463162062c1b905fe06341728b2917ee2e6c2ad8be280a7011ca2b80eb0002094cace846b26a6014a040c08105fe00040d680eb04a606e4232818d04660164413800105fe576c0c68b291736505431b408181d600041298047035a005c15b84651c8a392402c88270102172410c81a0810347fc02cc29d0a1a4252023c0590eda011c07583cb0eda2dfc3e180010c12) (ReplayFast.packedGroup 6 0x1b43588217003a01d40548463053a143426e4075894a54c4aca976280db00e4023806703da002c5ad80e1105a005c0c88c5100da05e4ad982f52c45019e075856d0042002c5ad80cd00ea06e425994f90751011e02381b901d612cc06c8039006a019c17780ab08ea008c2b193e1004215b4b0d96470d7606743ed88bf0759019e03380bb03720bc42678495105d019e075803901b202ec03a800b037212cc03385c916b6273c010856d04ea0334289808529f2108c1d4829d05e607f422a8451078a1eb403195c30785036618c80cb8016031652781348177002c05a80c502da2d6a023c00b01d6011c0fb80b501760e1412c40bb82ee0bbc0b682cc816b058406240478016011c05a806702ee075c26780171e2e0a4c03280bb05ea032a033c5c900162d6c033806505ea077c06c80cb848608fc53180ca81b3002c5ad8017017624dc0b987d30275019e00b81d303be019c120835f017502d602381b905de01940e981df02820902033c1df047d011e033804701630a5417780b0808f002cb1981b905e2019c04280e7008d021622783c8808f011c03282dd00720212023c451010a000423280ad0ed6011a042c00b037203ac01085430452100c8a7912b23160dcc15d87130cd5019e1bc800b029a54e417780d900ca113c00595390372108c88a912b227e462c7f08085016a11dc033414d8016445489f832f1fc1050622782f0827724dcbe1882e826b039c5ad41318372002c0da9571085a478419883d28247002c0dc842d06924322089c00b03723f942168fbc821f4eb466c410b83ea07cc3008590821343241978fc6820703ac6e587f703721a043458db52c8e1d3c42e40fb904e005c62895b307e103d607280ef880214bc1c640e580160c8c0028e8081c707ec40b847481b30b5c22880648197071c12e40c9837203ac0038025074102ee02180bb07c1031e0f6801707ea24dc31d8522818b03ac29e40b182c60b3203fc6c908c2198c283823d01b901ee1c489b080cb11ac000846c808f00043ef8046807700ec03280eb099e096413b4065807603ac01a8017037217243dd856d0042028c12c961b0f2e00941f982091b9601243fb8821132606f426981d300ca20f4268803304821eac3d386b3092501960dc819501d6271c9d581e500f654c46da403b81d61b24005801703720c5401d85c90f761f0c2b680a32c361e5c01282091b96264c2698463071a0124b2386150d020b84a9c8065033e261c0f985ab19b101963d380648093002c0dc84b32afa548c136804880cb120c063403b862a00ec07580350d92002c2b684cf01a6209c01f96470d02197c5ad403f81d6028c2b681b90966563201dc31501d606e4259826d0cf6091a005c017037203ac259803b0b9201fc000856d0042586c104800b038e00940518dcb007e03143cb87830192264c26993ff2c8e061c0f893e0807f03ac03f80010042002c051856d004a372c3fb803f002e06e43a5885d08da591c340802700632b541948770801701fc01d85c906a2002c0fb8065006200fc03f8001001600ec1a880b10f7e161443d81ed03fa07cc0fb85c9035606e401e80a512f209d406884fe816300c4005807f03ee03ac01d80010b920d641a88a150f6205ec0988034806300ec1a8803100fe172400581f700c900c601d835101d61f0c2ef80c50f06002c018807f03da07f40f981f7007e000423680210ada032c2e481ab002e06e401a80a5016257ac06c83b70f5a1eac2ba866308aa02f413a84dd0fae061c29c964701ea0674a4984c281b3002c03f81f7000200ec2e4835101d6143c179856320aa447c1bd9144816356fc1d98858801700fc065803b0b9206ac1ac835101d602c40628987142a002c061c25506d102c601d807f0b920d641a8801701b20da40618a150f7e038c05885c70bea1d9c3af8123024e076ca9b830f092502c603f8001007606ac07181f50b920d441ac80d906d22854058803f08da072c220874b01d615b4010961b041206e4259887b2d025ab4be983b5014211843fa880727c64d94b23885d1b9a31840c084f1074659b2071c0eb00760d442e4835901b20da450a87bf016200fc03f8001035611b4010961b0ada06e4259939f0cca1a042c096472d021aec0ce97d3076a05442028b4d29c2373463087d709e2108a06cc03b01d617241ac835104aa182480440c7830e4f82058c03b01d600fc1ac835108160da49e68254807f01fc00080eb004202c4075803b00fe000405181c70b920d4417c8017037212cc2b6961b004a08246e580c7007e15441cb93e92a2e264c485863d2c8e1e5c4ad8681018a2ea40db874b105e1f5c0a640b180fe000401d85c905f206e407584b301b2586c05884c31b92240423184d2816303ac06c803b0b9201fc000961b05f206e425980e3107e132c48084630161038e07580d90076172403f80012c360be42598dcd18c2208422f84631ae9036603f8001073d032e075807f00020e32064ca15048a0edc63740c788c601fe03f803b0b9206ac1a881b901d600e4063856d004200941f9961b1b96537c269847303a6141c0ef800d0e9603143e18a152bee032c0b78112818f00ec2e4803900fe0d6417c80eb096615b40108563004a028cb0d8dcb04121fdc2b593e7138a460cbaa8dbc818b00ec1a887ba80ff00ec2e481ab06a2)))) (q (q (ReplayFast.packedGroup 6 0x11d41d482b9032a2d64018c005004e002c846908900463c6c1e6909c801b03ac01c80210ada009c002800b002e0094051803108ea11bc78b84cf051a2dfc1048b5b0092591c006882f0c6a16ac41187c30f7e094423e400d81d600e40188475004e11bc78b84cf16fe00842b680050046002c00b83f5001a24dc3a5803b054e04141fd4031807203ac01080a30ada00940138005004606e425981c703fe199434081030192591c1c686bb0fb655f423194e106e2172401f832f0245009e00b81b901d612cc0138047007215b401080a32b1a591c02f803108360192018c0eb007200842598047037215b401380a32b1a591c002805f19b2009401885c9051a372c0058b7f08c62d6c26985ab2ab6264a032c0eb00720084013856d004a36d402f81c70966011c0dc80a32b1a591c00281fb2d8a092401a861500621b2401180d728b601f43a7803b052a3c2202fc0eb0062002c0628258808f009c018800b019a2d6c0238005037203ac25980390ada008405580250146372c2e48563051a0824baa93ff1b7a591c1d39708808f293c2624031800a002c023805f0062009c36480eb019a059c01c856d0042133c12c8025104e00fc0fd865f1b85017e1b3810906920742023c027000a03ac00f945703de03ac01880ab000a007ca2b8563008e009c00581b900ca09242b68021099e131416680d31b960b5c2318d7309ea402c245823b200e045402f8387022501960758031000a007ca2b847508020962018c00b0062011c5ad4063800a06e4075856d0042007c0ca93e10751011e01381d70d9200140dc80eb007215b401084cf003e06544138615021e0ea2018c005001606d2013c0eb0062009c5278254804f00c40238027000a06e4075803904a609540fd8401071a09bc0318631003d018e002800b06cd011e013800b008e2d6a00fc1b901d6007a023c0eb04a6011c25a8319149d011e075800103f6009c39083e704aa03ac05585630046002c0dc8a4f02b61004164838d033e09bc19b815f0f660352018c02700162d6a013c01701d6082c00081eb03f615b401082552c7e05a4ad9974b0f7e009c38e81db105e577c0238493006204740758001002e56cc0ed882f0f7e577c2498031031e1a9c3d287a70fd20084002800b099e04c4247808f235e0ff4a2d846300d617842924047800a002c0dc80eb2c8e039c0ce81b4806303ac00587a725ba158c03185c9292a143c1bf8ed8804f082c0fd80050c6203acb1f825504160004010856d000a002c0dc9647033a06d40c240058326008c00b81b901d612cc01c856d004200142e4961b0412011c01a80430062012c9ff964700ca1a4c35c84c32d8257343fc81490752134c6da81f508c6009c039838d0ee201f48c4406581d600e401081b90ada1724b0d820909664ffcb23800b2cba225c47292fd1f3a25b403284c31b965b0445f8cdb0fee208441e822f072a134c3cb80ed028a0a22032c017107e25340a48db88097082401180eb096637246e68c610d7213c42cc88bf045a225c47285630c7a4bf44b681450d9e08bc0768d1c806303ac0238031008707c412c403181d600e4002804b16fe0e3414a80210b92586c2b680251b96208405187f70d8208240c981b90062591c30986bb284255ac4a7874f123636d42ca9784806300e4002804b16fe11d40fa8065002e009c018807303b500c601c800501d6012c5bf84750c2a010c03280ab03ea067c2b680250b9200cc011838d004e00c408f845b11da079c14a8047105e037431686b10b6500c600b8030809700e407580470ada00142e48193002e00ec025806506e21d843b487d70305012e07580390ada00142e4800b16b6012c0668193002e01d403389c511ca029a03ac5070565019e07580390042586c2b680251b96208405187f70ac600cc8c1883d1b7a1e5ca604047800a032a021c0050b921b244e783d70142021c26a400581d600e400584cf104e010c23a80050d920b24031963f08020392002c4cf0072010c23780eb035a1f5441395690c2a11d4005800508022d6c1f481d701f500160758039099e209c2b6800b006a096419180d3000a3f72021c0eb099e209c005804300ce011c191830a808f03ac02381f10072002c07781b880cf03ac01c804703e2133c413800b037203d41644047808607c426788270046002c5ad80e5008e18240be406392ea0d9419e83251d95011e267882700162d6c41780a12a4e012c00b819b02a6052cb8e95b302561ebc00e859d274a16b2021c1f1099e03ac01c80210016005c0eb8fa700862d6c066804b0b1e00fc04b96468087133c0f88f1700ca03ac01c80210ada00946e58fcd0106075c9ce8fa70d92209c011800b002e100401a832301a600fc0a396470166069c0d281370a421ed46de879b01a9008e01181f300725efc0334023808602c402380eb00725d54031856d00420bbc01180350156158c23a81fd03da07dc41680650372029403686c907ea00940f488591b7a116c07b807f017901b628782f301f20c7a031c04300720bbc23a81f70162002c7638a4e8087002c5ad80b51f9e011c01c800b16b6010c2e480e700ce01d40fe80b503720294068806d018e00ecab6809119d6018a03ac7cd26165f0c00e84630152129456e87f280db002c01c8b5b016a1724052806701c2039c02181b901a2) (q (ReplayFast.packedGroup 6 0x3143b2875d00ce00d405f8073006a140c0074073828a01cc04540c5828a031203bc14500ee03163dd8017018d01de0628145002e1db43ae807700e70c3c03940c78f561e9c039407580ea01dc40d40c5802e001410c8326818702f42138433057e4564612909a817b43fc21384332236309484540379efe49d493b8037240101860e581c5084101760b38060806f017401b40bba4c63ddc2b2925e8173001c5fd4001800204ca05bc00107b502d600081a8816700040aa40b180020ffa055c0010a8102a6000813e814f000415e40a580020442051c001023102860008334813f000409c40978002084a048c0010c9d023e0008a6c81170004ac7408980020ab2043c001049d0216000855880e30004038408380020c3203fc001011101de000865680eb000432940738002139a036c001055101ae000954c80d300044a34067800229d2032c0011ec1018e0008e1e80c3000473a405f800238fa02dc0012c85012e000950880930004a73404180020daa01cc001220d00d600091b0806700048494023800245aa00ecdb5004a2fb200cc007004a36f2001c001027a000a007c0011065002619f84148007046c00088331046209435588372a9a000c4f0801d06d603a407080e7236205145bf80170baa0024007930b0031002600091b1028a002412a802322e642548848039226500660a284ab09fa0904078808b04b200640fd839b1022158c2b68021006a0094051961b1b9636f401983a7023e121c6da40038236000c00081288007000441988250d4a1aac41b89e106d603a407080e7019a46c400183ab09f61ebc287850b0dd61bec0e98b7f0f6a055ca97862b294201dc345856d004259cc01a838d2c360fcc1048196800700048d8814513c2143c0018083004a07e2001c00113c2142c287836b0082007407391b10092012c1c7838900122dfc300845700b6000c82384a720e1000e00087b70012059452f805f0132119c010838d089e44940018f5a80bf3d942538f1e80b7057c52f90fe809716ac0748b7f0c021edc02591dd23ce47a4086877713122634999932722aa3d540ac82d920d20c0c8cd404b8002002402d804b21f9016e4d3898d262e1f8487d90f10de609e479582bf05b242fa024c001003a002402490cb235a491c3f088b926ae027a024c00100120dac2d5801d01d246c45bf86010f6e01248d491a523561c1c3ba8793131a4c9c8aa8f4502b20b640af404980924324025c4330051012638987750f26129c4c690c721864c5c13c86f3057e3c8416c90b2808300044198823104a20dc4f0801d06d6039c8d8952f008205143dc850f009215b4010802502e20114243404180023d6441b91b106d605145bf87b90a165714220804123c6469c8ca83890ac60126a2b876b294101060008009008243d4219802a80831c4c0208989131a4d5499993170fc2431485d90f7060a0c1c39a8b0a8083269c08b87928077313c25e8b9a807323c43f0401d80020dac00e803b0002005c29180e903621fb401c8834807700041b591b1003a03a40d893b30d0201cc5bf800508da08dc4194039904a1a940d893b30d0201cc0e4810103b500de1628036803b046c00e402981e60ce40128d44803b00040c4818b271200741b580e101ce00e401d8029024a010c0204029800200a42ea40478002175201dc00104aa0484287847b042a44cc884917320aa1ddc05c9300807300040a291b08063000404580611e1a0daa017c0612b0a0492013c00127b9008e00081a90829007e000832d068e0d2c707400d80020022005c00126e5001641b8001807200040058005001a0bb40174001807203ac00084c3016e002c002800d05da1f0c6e48023004e17c400f402385fe03ac26182030771007e002800d05da011a000c00b000a003417687c30be2008c00f8001073e03ac2e480db0ada002c002800d05da1eec3cb81b90966011c01d85252c8e13149ff822b18c1007e0058005001a0bb43e185df004606e40758039073e15b41d485c92586586a006c0390016007c3dd87c3000a008c1b080eb001a00c402385fd0b9e030a023c031004603ac2e4802100161eec0028361002e00ec12a806d0f561e9c24986af03b61c942d9403b8016528a018c00b000a00be06f803a801b008c006401f8046007c006c02f0019007e00f800505d61fa402d8004803f008c0238031001b0e7c0028361001603ac259856d003e591c00685c90c261aec63080691b9a372423f86c30b322084278822d112e239432181bf25fa241c7ce891b12da08bc244883d0b7e333c189949c808f00c4017403f8ec2076a018c0050e3e005caaf828b0ec2060a017c0eb00420034051402781d60fe46e14023801600140178318801b001413681b901d612cc150400b800a002c2008107050a5bea005c005025e0d6a002c039007e0014013802300624e7c340801f001a002c05580470b920bcc2879094801703ac01c8021007e0014013802300624e7c3409647003e00342b6800b16b606d42e4961b01b6012402580e7049500c600582b900ca2dfc5ad8031007e00e401380050046005c00f80630d0220b402f81fe80cb00fc00680eb004e0014011800b002e133c4138047003e1a040ff805f16b61004185405f8d0255042504047804e00140058b58807f03ac01c80210ada009c002800b0372) (ReplayFast.packedGroup 6 0x3c0068827096d004603283110019002e527800b0c1254bc0074003801a00ac26080110042001c1ae80028023008400c8011004e0054039800d00561304003860505fa0072008c011001a00ac260876d08d2096400381690285006600a8011001a00ac260805303ee001c0b08258802b0084008800d005602d4044801700e6119c232809b002a006400d801f00d206b200fc01f24d2436c2279250803f10ac21b90d1089e433200dc46501c62054b5f89872bfa115c76b819e8033058429e4015801a00ac26080068023003401584c1016a022400c80210022007c0034011801a00ac2608019004202d4008802306ba001a008c00d0056130452780210032119404d8467016a006c00880151e6e113c799842708563cb48be8f408023003401584c1004200642328467002245f4003800386a6000a00dc0210032119423380ad00361fb400840238096113c88484332129007e2209145089e115c8a091190852109c215908f2206453c02883572436452c896914d1e621ddc383934f053d00660108089001a00ac260801f16fe0064169911904fe0eec8a5872f0572202c0038357225a45343bb870709921e3200fc019001a00ac26080b50112007c8a2846b08da1a3403985110a16071c7b38007009a0d5c4d5828b0dda01cc03a87bb2ac213ea00fc019001a00ac260835d000e11b200cc00d0056130405a808900522dfc527814508da008c235809b003e0064024814f268d007e00f88150186443c72e9109058a14442858f2d038e08440f9823f00964ebc01e82352fb100a688184350866109c8a7908f184a4502011c46d034611ac039868d055e57d415881c924e62004467401f817a43fc21a912a803b261c17b809a801701ac13d801d001601040338401028a018c08d800d003e029405180c1041a1b4a00ec00b0b0e007430482cd00cd0076007937b0017007401186390052161c00582250069002e0a281670abe002a014c023003a100401486ed0e4a209c03b4029804600742d584010f8602cc01f4023803a008c132872503b616ac01195b305c6161a011c04f010e013c9748002803b16a42d5804f2a1e0074328861b0c2a00a4054809f004609a405f8005059a00b4a5080952a89008e00e80230053185402a8888804702a40b380a0803b16a408d94070d6a09ec02d805d04f6016c0a2802b0d92049c00684c101f239041a38e34803300640118039087200ca00cc019222a10dc8444019886a10cc8504015803a03f403e83d880231a243b583ae800f001c00287ed00e600ac02f81ad0106004408d8259002a3edc84e8e4500323c6c05682c30aaa1a243b59089089a426c25c908a8033391404d80990d121dac84d82c5033e422a00ac2e5056e02040cc8058802300143f68b7f00ce25c401440078022005c00c84690d1a00143f587e500e6021400a80071022009c233802f26a60c6cbba81db088a000404687b50f1100be9ef809b00560014035805f011e0104018802f0b26067c0858409001900be01780570a9231a43a44015802e0064234809b000a01cc01582c3008200543b593df008e119c049809d1e1a57bc29e81ed00de49cc00680ff0186442200ac0050fd601cc00b90e313c2025c1904007803a11a434681d9000a1fac039802b00be009c233801900864d4c14580b7002a067c9d789e1000e165c04d833f0a160bec05d80370f6a023429a82b500fa3e647cb8f051f2201ec7af404388ce11a4039804113c22674233802708d201cc04d801913c200ba018d29900c100be19f850b023d004623480050fd601cc00b805f0021006623480050fd601cc00b805f003200461118a4f00e2019c8be828b0586004400a80af1d7205d400280b71022009c58c87090f750066234809b00e6088400c92f127be18fc2bd89e1003a143c07c8127001201f40fb8f1480330884234809b0d1a00143f587e500e600ac035805f005e010400c801d00fa00c40218811004e119c03080b12d560112030d7c309360184210977700fe07fc331854d2fb20e72022c0ab2cee3d242148f1c808711a401780190062026c110801d00fa00143f687e500e600aca9b802708ce010c94c82af015659dc7964031800a1fb401e935d00560014233853d275e012a00cc22101360014039802b002e01ac3b5804708ce0114af7803103e6006429e800d01f2030c8254045802e011c110809b08ce1fb4039802b008a3094a9b8851055e02acb3b81e7008608fc07c904a808b1a3400c825503fe114c025402f88d2088400287eb22fa0a2c1618027005e4d4ca95801904aa286a017c0050fda00a644480a680330114039808b0052011c00c812d01ee02e4232846701360fcc12c823300f241140178f1a81730114023801900e6022c05c8551018a11a404d8227103a003a062c12d04b2154405c802900e608cc04584f5212a019428540458706011205ccbf7004a372a046c2cd069d0216357800e803300645f7401d8236031408d80b9011a2fb40638d6f003a0dd40398d1101725d1c45293e711ca13cc0e08a7700d236cc23c8d3f23de02140678d8d0fae053a063c07317da00741ba8a7707fa01a46d9846716ea39dc69f40718bfa293c03887be818b02e4421800717fd02e605c8db48137046c00680650135022e68b8025179101de0338411006901ce0a2801700ee))) (q (ReplayFast.packedGroup 2 0xc5f986670d6e004403980090116003c00287d7000e03340158017098a011c5f785e504c25e0404d8469165100260328015001e00143eb8011000e033400180730056005c262800d001200ec00c8bf32b6e011c5f74019897a067414694fb25aa56e200ac011002e01a4001802b001a016425e8d90801f) (q (ReplayFast.packedGroup 1 0x1462003c6330c9600d2000c00300160044003800500da019c03985f301221db400980010639000e015800d00ca002400184bd004a0a32001c065002a) (ReplayFast.packedGroup 0 0x11b00ca004400080030016001403980070166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40883 : (runProg 6 (evenMask 217) (s40883,get4 s40883 0) p40883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h92 h96 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u102 Z2774 102) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3033 107),Z6951,(R u1 Z3 1)⟩,⟨Z618,(R Z4168 u78 78),Z7514,Z618⟩,⟨(R u120 Z1246 120),(R Z5173 u78 78),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 (R u102 Z2087 102) 120),Z5994,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩⟩,⟨⟨Z162,Z3394,Z7139,Z162⟩,⟨Z922,(R Z4570 u96 96),(R Z7778 u118 118),Z922⟩,⟨Z1477,Z5335,Z1477,Z1477⟩,⟨(R u107 Z2272 107),(R (R Z6280 u16 16) u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z328,Z3574,(R Z7294 u16 16),Z328⟩,⟨Z1057,Z4854,Z1057,Z1057⟩,⟨Z1609,(R Z5522 u96 96),Z1609,Z1609⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z406,Z3794,(R (R Z7384 u16 16) u118 118),Z406⟩,⟨Z1157,Z5026,Z1157,Z1157⟩,⟨Z1880,Z5693,Z1880,Z1880⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 Z3121 45),Z6977,(R u65 Z27 65)⟩,⟨(R Z695 u16 16),Z4272,Z7570,(R Z695 u16 16)⟩,⟨(R Z1304 u90 90),Z5216,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,Z6070,Z2176,Z2176⟩⟩,⟨⟨Z185,Z3458,(R Z7186 u16 16),Z185⟩,⟨Z962,Z4700,Z962,Z962⟩,⟨Z1507,(R Z5377 u96 96),Z1507,Z1507⟩,⟨(R u45 Z2312 45),Z6330,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z347,Z3616,(R Z7313 u16 16),Z347⟩,⟨Z1094,(R Z4897 u127 127),Z1094,Z1094⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5572,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z6751,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z483,Z3842,Z7414,Z483⟩,⟨Z1178,(R Z5068 u78 78),Z1178,Z1178⟩,⟨(R u109 Z1930 109),Z5735,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2811 u56 56),(R Z6870 u118 118),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3271 64),(R Z7027 u118 118),(R u1 Z45 1)⟩,⟨Z773,(R Z4451 u90 90),(R Z7619 u118 118),Z773⟩,⟨Z1360,(R Z5244 u90 90),Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z6156 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3503,Z7215,(R u65 Z227 65)⟩,⟨Z995,(R Z4763 u78 78),Z995,Z995⟩,⟨Z1530,(R Z5437 u90 90),Z1530,Z1530⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6420,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z372,Z3682,(R Z7332 u16 16),Z372⟩,⟨Z1110,(R Z4942 u96 96),Z1110,Z1110⟩,⟨Z1781,(R (R Z5610 u90 90) u96 96),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z6777 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3880,Z7436,(R u43 Z531 43)⟩,⟨Z1194,(R Z5099 u78 78),Z1194,Z1194⟩,⟨Z2017,(R (R Z5773 u96 96) u127 127),Z2017,Z2017⟩,⟨(R (R u120 Z2891 120) u128 128),Z6909,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3339,Z7068,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4532,Z7661,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1412,(R Z5274 u96 96),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R Z6236 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u102 Z283 102),Z3546,(R Z7244 u118 118),(R u102 Z283 102)⟩,⟨Z1025,Z4810,Z1025,Z1025⟩,⟨Z1580,(R (R Z5472 u96 96) u127 127),Z1580,Z1580⟩,⟨(R u49 Z2495 49),(R Z6478 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z390,Z3733,(R Z7362 u16 16),Z390⟩,⟨Z1138,(R Z4988 u90 90),Z1138,Z1138⟩,⟨Z1850,(R (R Z5646 u90 90) u127 127),Z1850,Z1850⟩,⟨(R u120 Z2661 120),Z6800,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z589 u28 28),Z4032,(R Z7475 u118 118),(R Z589 u28 28)⟩,⟨Z1215,(R (R Z5137 u78 78) u127 127),Z1215,Z1215⟩,⟨Z2054,Z5844,Z2054,Z2054⟩,⟨Z2970,(R Z6930 u16 16),Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3047 u127 127),Z6962,(R u1 Z8 1)⟩,⟨(R u45 Z628 45),(R (R Z4186 u78 78) u127 127),Z7533,(R u45 Z628 45)⟩,⟨Z1258,(R Z5180 u78 78),Z1258,Z1258⟩,⟨(R u120 (R u102 Z2091 102) 120),Z6012,(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩⟩,⟨⟨Z166,Z3418,(R Z7173 u16 16),Z166⟩,⟨Z932,(R (R Z4586 u96 96) u127 127),Z7788,Z932⟩,⟨Z1490,(R Z5346 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2276 107),Z6294,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z332,Z3591,(R Z7299 u16 16),Z332⟩,⟨Z1067,(R Z4861 u96 96),Z1067,Z1067⟩,⟨(R Z1619 u96 96),(R Z5532 u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2524 49),Z6726,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R (R Z7392 u16 16) u118 118),(R u65 Z437 65)⟩,⟨Z1161,Z5042,Z1161,Z1161⟩,⟨Z1884,(R Z5701 u127 127),Z1884,Z1884⟩,⟨(R Z2731 u118 118),Z6850,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3150 109),(R Z6988 u118 118),(R u65 Z31 65)⟩,⟨Z741,(R Z4330 u96 96),Z7576,Z741⟩,⟨Z1313,Z5223,Z1313,Z1313⟩,⟨Z2180,Z6082,Z2180,Z2180⟩⟩,⟨⟨Z190,Z3464,Z7191,Z190⟩,⟨Z979,(R Z4728 u127 127),Z979,Z979⟩,⟨Z1514,(R Z5402 u127 127),Z1514,Z1514⟩,⟨(R u109 Z2322 109),Z6340,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z351,Z3620,(R Z7317 u16 16),Z351⟩,⟨Z1098,(R (R Z4911 u78 78) u96 96),Z1098,Z1098⟩,⟨Z1745,(R Z5580 u127 127),Z1745,Z1745⟩,⟨Z2575,(R Z6760 u118 118),Z2575,Z2575⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3849,Z7418,(R (R Z506 u78 78) u90 90)⟩,⟨Z1182,(R (R Z5075 u78 78) u90 90),Z1182,Z1182⟩,⟨(R u102 Z1976 102),(R Z5742 u127 127),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2819 120),Z6884,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R Z3289 u56 56) 64),(R Z7049 u118 118),(R u65 Z65 65)⟩,⟨Z808,(R (R Z4468 u90 90) u127 127),Z7634,Z808⟩,⟨(R Z1382 u28 28),Z5253,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2227 107),(R Z6172 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,(R Z7223 u118 118),(R u65 Z239 65)⟩,⟨Z1002,Z4772,Z1002,Z1002⟩,⟨(R Z1541 u62 62),(R Z5444 u96 96),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6434 u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3690,(R Z7337 u16 16),(R Z378 u16 16)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨(R u107 Z1818 107),(R (R (R Z5616 u90 90) u96 96) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6782,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z547 107),Z3884,Z7453,(R u107 Z547 107)⟩,⟨Z1198,(R (R Z5105 u78 78) u96 96),Z1198,Z1198⟩,⟨Z2022,(R Z5780 u96 96),Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R Z6917 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,Z7079,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4536,Z7665,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1459 92),(R Z5284 u127 127),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u43 Z2244 43),(R Z6244 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u102 Z292 102),Z3553,Z7263,(R u102 Z292 102)⟩,⟨(R u92 Z1029 92),Z4821,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1584,Z5489,Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z6498,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z394,Z3756,(R Z7367 u16 16),Z394⟩,⟨(R Z1145 u118 118),(R Z5001 u127 127),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1858,Z5658,Z1858,Z1858⟩,⟨(R u120 Z2667 120),Z6806,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z596,(R Z4082 u96 96),(R Z7483 u118 118),Z596⟩,⟨(R Z1224 u56 56),(R Z5145 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2072 u38 38) u56 56),(R Z5856 u127 127),(R (R Z2072 u38 38) u56 56),(R (R Z2072 u38 38) u56 56)⟩,⟨(R u126 Z2978 126),Z6935,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z3082 92),Z6966,(R u65 Z19 65)⟩,⟨(R u109 Z660 109),Z4233,Z7541,(R u109 Z660 109)⟩,⟨Z1278,(R (R Z5191 u78 78) u127 127),Z1278,Z1278⟩,⟨(R u120 Z2095 120),Z6044,(R u120 Z2095 120),(R u120 Z2095 120)⟩⟩,⟨⟨Z175,Z3436,(R Z7177 u16 16),Z175⟩,⟨Z941,Z4656,(R Z7799 u118 118),Z941⟩,⟨Z1497,Z5358,Z1497,Z1497⟩,⟨(R u45 Z2299 45),Z6302,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z336,Z3598,(R (R Z7303 u16 16) u118 118),Z336⟩,⟨Z1076,(R (R Z4867 u96 96) u127 127),Z1076,Z1076⟩,⟨(R (R Z1623 u96 96) u127 127),(R Z5542 u96 96),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u49 Z2528 49),Z6736,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3816,Z7402,Z455⟩,⟨Z1165,(R Z5050 u127 127),Z1165,Z1165⟩,⟨Z1888,(R Z5711 u96 96),Z1888,Z1888⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z6856,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z7005 u118 118),(R u1 Z36 1)⟩,⟨(R Z749 u16 16),(R Z4366 u127 127),Z7599,(R Z749 u16 16)⟩,⟨Z1317,Z5229,Z1317,Z1317⟩,⟨(R Z2203 u110 110),Z6092,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z194,Z3489,Z7200,Z194⟩,⟨Z984,(R Z4750 u127 127),Z984,Z984⟩,⟨Z1518,(R Z5411 u127 127),Z1518,Z1518⟩,⟨(R u109 Z2326 109),Z6356,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z356,Z3637,(R Z7323 u16 16),Z356⟩,⟨Z1102,(R Z4918 u78 78),Z1102,Z1102⟩,⟨(R u102 Z1768 102),(R Z5595 u90 90),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2586 49),(R Z6767 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3860,Z7423,(R (R Z510 u78 78) u90 90)⟩,⟨Z1186,(R Z5079 u78 78),Z1186,Z1186⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z5754 u96 96),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,⟨(R u120 Z2872 120),Z6890,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,(R Z7057 u16 16),(R u65 Z69 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4494,Z7641,(R (R Z824 u78 78) u96 96)⟩,⟨(R u92 Z1388 92),Z5262,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2232 107),Z6186,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z258,Z3524,Z7230,Z258⟩,⟨Z1016,(R Z4789 u96 96),Z1016,Z1016⟩,⟨Z1572,Z5459,Z1572,Z1572⟩,⟨(R (R Z2482 u110 110) u128 128),Z6450,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨Z382,Z3708,(R Z7344 u16 16),Z382⟩,⟨Z1123,(R Z4969 u96 96),Z1123,Z1123⟩,⟨(R u107 Z1830 107),(R (R Z5624 u90 90) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2649 u56 56),Z6788,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3890,(R Z7457 u118 118),(R u107 Z556 107)⟩,⟨Z1202,(R (R Z5116 u78 78) u90 90),Z1202,Z1202⟩,⟨Z2035,Z5804,Z2035,Z2035⟩,⟨(R u113 Z2934 113),(R Z6921 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R Z7091 u118 118),(R u65 Z130 65)⟩,⟨Z897,(R Z4550 u127 127),Z7697,Z897⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5304,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u43 Z2248 43),(R Z6252 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z307,Z3560,Z7275,Z307⟩,⟨(R u92 Z1033 92),(R Z4833 u90 90),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1588,(R Z5498 u127 127),Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z6588 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z398,Z3761,(R Z7372 u16 16),Z398⟩,⟨Z1149,Z5009,Z1149,Z1149⟩,⟨Z1867,(R Z5666 u96 96),Z1867,Z1867⟩,⟨Z2678,(R Z6814 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u92 Z603 92),Z4112,(R Z7497 u118 118),(R u92 Z603 92)⟩,⟨Z1230,(R (R Z5151 u78 78) u96 96),Z1230,Z1230⟩,⟨(R u120 (R u102 Z2078 102) 120),Z5956,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,⟨(R u126 Z2989 126),Z6941,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u92 Z3098 92),Z6971,(R u65 Z23 65)⟩,⟨Z688,Z4243,Z7552,Z688⟩,⟨Z1293,(R Z5207 u127 127),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6052,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z179,Z3452,(R Z7182 u16 16),Z179⟩,⟨Z957,Z4682,Z957,Z957⟩,⟨Z1501,(R Z5372 u127 127),Z1501,Z1501⟩,⟨(R u45 Z2307 45),Z6316,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z343,Z3610,(R Z7308 u16 16),Z343⟩,⟨Z1089,Z4889,Z1089,Z1089⟩,⟨(R u64 Z1640 64),(R Z5548 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2532 49),Z6745,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z475,Z3821,(R Z7407 u118 118),Z475⟩,⟨Z1173,(R Z5061 u78 78),Z1173,Z1173⟩,⟨(R Z1913 u38 38),Z5720,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2801,Z6860,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3218 64),(R Z7012 u118 118),(R u1 Z41 1)⟩,⟨Z756,(R (R Z4432 u90 90) u96 96),Z7605,Z756⟩,⟨Z1327,(R Z5235 u90 90),Z1327,Z1327⟩,⟨(R u43 Z2212 43),Z6120,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3496,Z7207,(R u1 Z206 1)⟩,⟨Z989,(R Z4756 u78 78),Z989,Z989⟩,⟨Z1522,Z5426,Z1522,Z1522⟩,⟨(R u45 Z2333 45),Z6404,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z363,Z3654,(R Z7327 u16 16),Z363⟩,⟨Z1106,(R Z4927 u96 96),Z1106,Z1106⟩,⟨Z1772,(R Z5603 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2603 113),(R Z6773 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3864,Z7429,(R u43 Z519 43)⟩,⟨Z1190,(R (R Z5087 u78 78) u127 127),Z1190,Z1190⟩,⟨Z2000,(R (R Z5760 u96 96) u127 127),Z2000,Z2000⟩,⟨(R (R u120 (R Z2887 u118 118) 120) u128 128),Z6902,(R (R u120 (R Z2887 u118 118) 120) u128 128),(R (R u120 (R Z2887 u118 118) 120) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3326,(R Z7062 u16 16),Z88⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4512 u127 127),(R Z7656 u118 118),(R (R Z829 u78 78) u96 96)⟩,⟨(R u92 Z1392 92),(R Z5268 u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2236 107),(R Z6218 u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R Z272 u38 38),Z3539,(R Z7234 u118 118),(R Z272 u38 38)⟩,⟨Z1021,(R Z4798 u127 127),Z1021,Z1021⟩,⟨Z1576,(R Z5466 u96 96),Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z6464,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z386,Z3716,(R Z7348 u16 16),Z386⟩,⟨Z1129,(R Z4979 u90 90),Z1129,Z1129⟩,⟨Z1841,(R Z5638 u90 90),Z1841,Z1841⟩,⟨(R Z2653 u56 56),Z6794,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z565,(R Z4012 u96 96),(R Z7464 u118 118),Z565⟩,⟨Z1207,(R (R (R Z5126 u78 78) u90 90) u127 127),Z1207,Z1207⟩,⟨Z2046,(R Z5815 u127 127),Z2046,Z2046⟩,⟨Z2956,(R Z6926 u16 16),Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z158,Z3388,Z7109,Z158⟩,⟨Z906,(R Z4562 u96 96),Z7710,Z906⟩,⟨Z1467,Z5322,Z1467,Z1467⟩,⟨(R u43 Z2252 43),(R Z6262 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z320,Z3566,(R Z7283 u118 118),Z320⟩,⟨Z1042,(R Z4839 u96 96),Z1042,Z1042⟩,⟨Z1592,(R (R Z5511 u90 90) u96 96),Z1592,Z1592⟩,⟨(R u113 Z2513 113),Z6714,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z402,Z3765,(R (R Z7379 u16 16) u118 118),Z402⟩,⟨Z1153,(R Z5016 u96 96),Z1153,Z1153⟩,⟨Z1875,Z5675,Z1875,Z1875⟩,⟨(R u49 Z2693 49),Z6823,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z609,(R Z4148 u78 78),Z7507,Z609⟩,⟨(R u120 Z1237 120),(R Z5159 u78 78),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 Z2083 120),Z5978,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u43 Z3009 43),Z6946,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3035 107),(R Z6955 u118 118),(R u1 Z4 1)⟩,⟨(R u45 Z622 45),(R Z4170 u78 78),Z7517,(R u45 Z622 45)⟩,⟨(R Z1248 u96 96),(R Z5175 u78 78),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u102 Z2088 102),Z5996,(R u102 Z2088 102),(R u102 Z2088 102)⟩⟩,⟨⟨Z163,Z3395,Z7140,Z163⟩,⟨Z928,(R Z4572 u96 96),Z7779,Z928⟩,⟨Z1487,(R Z5339 u127 127),Z1487,Z1487⟩,⟨(R u107 Z2273 107),(R Z6284 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z329,Z3575,(R Z7295 u16 16),Z329⟩,⟨Z1063,Z4856,Z1063,Z1063⟩,⟨Z1610,Z5527,Z1610,Z1610⟩,⟨(R u113 Z2521 113),Z6722,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3795,(R Z7385 u16 16),(R u1 Z414 1)⟩,⟨Z1158,(R Z5028 u127 127),Z1158,Z1158⟩,⟨Z1881,Z5695,Z1881,Z1881⟩,⟨(R u113 Z2720 113),Z6834,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R u109 Z3137 109) 126),(R Z6978 u118 118),(R u65 Z28 65)⟩,⟨Z696,Z4294,Z7571,Z696⟩,⟨(R Z1305 u90 90),Z5217,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,Z6072,Z2177,Z2177⟩⟩,⟨⟨Z186,Z3460,Z7188,Z186⟩,⟨Z967,(R Z4706 u127 127),Z967,Z967⟩,⟨Z1509,(R Z5379 u96 96),Z1509,Z1509⟩,⟨(R u109 Z2319 109),Z6332,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z348,Z3617,(R Z7314 u16 16),Z348⟩,⟨Z1095,(R Z4902 u127 127),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5574,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z6752,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z484,Z3845,Z7415,Z484⟩,⟨Z1179,(R Z5070 u78 78),Z1179,Z1179⟩,⟨(R u109 Z1931 109),(R Z5737 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2812 u56 56),Z6871,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3274 64),(R Z7031 u118 118),(R u65 Z62 65)⟩,⟨Z774,(R Z4452 u90 90),Z7620,Z774⟩,⟨Z1371,(R (R Z5246 u90 90) u127 127),Z1371,Z1371⟩,⟨(R u43 Z2224 43),(R Z6169 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,Z7220,(R u65 Z232 65)⟩,⟨Z996,(R Z4765 u78 78),Z996,Z996⟩,⟨Z1531,(R Z5438 u90 90),Z1531,Z1531⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6422,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3683,(R Z7334 u16 16),(R Z374 u16 16)⟩,⟨Z1111,Z4947,Z1111,Z1111⟩,⟨Z1784,(R (R Z5611 u90 90) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6779,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3881,Z7439,(R u43 Z532 43)⟩,⟨Z1195,(R (R Z5101 u78 78) u127 127),Z1195,Z1195⟩,⟨Z2018,(R Z5774 u96 96),Z2018,Z2018⟩,⟨(R (R u120 (R Z2892 u118 118) 120) u128 128),Z6910,(R (R u120 (R Z2892 u118 118) 120) u128 128),(R (R u120 (R Z2892 u118 118) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,Z7069,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4533,Z7662,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1447 92),(R (R Z5276 u96 96) u127 127),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2241 107),(R Z6238 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z285,Z3547,Z7246,Z285⟩,⟨(R u92 Z1026 92),(R Z4812 u127 127),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1581,Z5476,Z1581,Z1581⟩,⟨(R u49 Z2496 49),(R Z6480 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z391,Z3737,(R Z7363 u16 16),Z391⟩,⟨Z1142,(R (R Z4990 u90 90) u127 127),Z1142,Z1142⟩,⟨Z1852,(R (R Z5651 u90 90) u127 127),Z1852,Z1852⟩,⟨Z2662,Z6801,Z2662,Z2662⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4040,Z7476,(R (R Z590 u16 16) u28 28)⟩,⟨Z1218,(R (R Z5138 u78 78) u96 96),Z1218,Z1218⟩,⟨Z2056,(R Z5846 u127 127),Z2056,Z2056⟩,⟨(R Z2971 u62 62),Z6932,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3052,Z6963,(R u1 Z9 1)⟩,⟨(R u45 Z634 45),(R (R Z4188 u78 78) u127 127),Z7534,(R u45 Z634 45)⟩,⟨Z1260,(R (R Z5182 u78 78) u127 127),Z1260,Z1260⟩,⟨(R u120 Z2092 120),Z6034,(R u120 Z2092 120),(R u120 Z2092 120)⟩⟩,⟨⟨Z167,Z3432,(R Z7174 u16 16),Z167⟩,⟨(R Z933 u90 90),(R (R Z4588 u96 96) u127 127),(R Z7791 u118 118),(R Z933 u90 90)⟩,⟨Z1493,(R Z5347 u90 90),Z1493,Z1493⟩,⟨(R u107 Z2277 107),Z6296,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z333,Z3593,(R Z7300 u16 16),Z333⟩,⟨Z1068,(R Z4862 u96 96),Z1068,Z1068⟩,⟨(R (R Z1620 u96 96) u127 127),Z5537,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u49 Z2525 49),(R Z6727 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R (R Z7393 u16 16) u118 118),(R u65 Z440 65)⟩,⟨Z1162,Z5044,Z1162,Z1162⟩,⟨Z1885,(R Z5706 u127 127),Z1885,Z1885⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z6851,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3151 109),Z7001,(R u65 Z32 65)⟩,⟨(R Z746 u16 16),(R Z4332 u96 96),(R Z7584 u118 118),(R Z746 u16 16)⟩,⟨Z1314,Z5224,Z1314,Z1314⟩,⟨Z2195,Z6084,Z2195,Z2195⟩⟩,⟨⟨Z191,Z3465,Z7193,Z191⟩,⟨Z980,(R Z4741 u96 96),Z980,Z980⟩,⟨Z1515,Z5403,Z1515,Z1515⟩,⟨(R u109 Z2323 109),Z6350,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z352,Z3632,(R Z7318 u16 16),Z352⟩,⟨Z1099,(R Z4912 u78 78),Z1099,Z1099⟩,⟨(R Z1754 u38 38),(R Z5585 u127 127),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2576 49),Z6761,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3854,(R Z7419 u118 118),(R Z507 u78 78)⟩,⟨Z1183,(R Z5076 u78 78),Z1183,Z1183⟩,⟨(R u102 Z1982 102),Z5744,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u120 Z2820 120),(R Z6885 u16 16),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R Z7053 u16 16),(R u65 Z66 65)⟩,⟨Z810,Z4472,Z7635,Z810⟩,⟨(R Z1383 u28 28),Z5255,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2228 107),Z6174,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z244,Z3519,Z7224,Z244⟩,⟨Z1005,(R Z4774 u96 96),Z1005,Z1005⟩,⟨(R Z1544 u62 62),Z5449,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2435,(R Z6436 u118 118),Z2435,Z2435⟩⟩,⟨⟨(R Z379 u16 16),Z3691,(R Z7338 u16 16),(R Z379 u16 16)⟩,⟨Z1115,Z4961,Z1115,Z1115⟩,⟨(R u107 Z1819 107),(R Z5619 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z6784,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z548 107),Z3885,Z7454,(R u107 Z548 107)⟩,⟨Z1199,(R Z5110 u78 78),Z1199,Z1199⟩,⟨Z2028,(R (R Z5782 u96 96) u127 127),Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R Z6918 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,Z7083,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4542,(R Z7669 u118 118),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),Z5298,(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R u43 Z2245 43),(R Z6246 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z294 u78 78),Z3555,Z7266,(R Z294 u78 78)⟩,⟨(R u92 Z1030 92),Z4823,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1585,(R Z5493 u127 127),Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R Z6585 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z395,Z3758,(R Z7368 u16 16),Z395⟩,⟨(R Z1146 u118 118),(R Z5002 u96 96),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1859,Z5660,Z1859,Z1859⟩,⟨(R u120 Z2671 120),Z6809,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4084 u96 96),Z7489,(R u92 Z597 92)⟩,⟨(R Z1225 u56 56),(R (R Z5147 u78 78) u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R Z2075 u38 38) u56 56),(R Z5861 u127 127),(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u126 Z2983 126),Z6937,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u92 Z3087 92),(R Z6967 u118 118),(R u65 Z20 65)⟩,⟨(R u109 Z663 109),Z4234,(R Z7542 u118 118),(R u109 Z663 109)⟩,⟨Z1279,Z5197,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6046,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z176,Z3437,(R Z7179 u16 16),Z176⟩,⟨Z944,(R Z4672 u127 127),Z7803,Z944⟩,⟨Z1498,(R Z5362 u127 127),Z1498,Z1498⟩,⟨(R u45 Z2300 45),Z6304,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z340,Z3601,(R Z7304 u16 16),Z340⟩,⟨Z1077,Z4873,Z1077,Z1077⟩,⟨Z1627,(R Z5544 u96 96),Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z6739,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3817,Z7403,Z459⟩,⟨Z1166,(R Z5055 u127 127),Z1166,Z1166⟩,⟨Z1889,(R Z5712 u96 96),Z1889,Z1889⟩,⟨(R (R Z2759 u38 38) u62 62),Z6857,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128),Z7006,(R u1 Z37 1)⟩,⟨Z752,(R Z4368 u127 127),Z7600,Z752⟩,⟨Z1324,Z5230,Z1324,Z1324⟩,⟨(R Z2204 u110 110),(R Z6108 u16 16),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,Z7202,(R u1 Z195 1)⟩,⟨Z985,(R Z4751 u78 78),Z985,Z985⟩,⟨Z1519,(R Z5416 u127 127),Z1519,Z1519⟩,⟨(R u109 Z2327 109),Z6372,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z357,Z3639,(R Z7324 u16 16),Z357⟩,⟨Z1103,(R (R Z4920 u78 78) u127 127),Z1103,Z1103⟩,⟨(R u102 Z1769 102),(R (R Z5597 u90 90) u127 127),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2587 49),(R Z6768 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3861,Z7425,(R (R Z511 u78 78) u90 90)⟩,⟨Z1187,(R Z5082 u78 78),Z1187,Z1187⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),(R Z5755 u96 96),(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,⟨(R u120 Z2873 120),Z6892,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,(R Z7059 u16 16),(R u65 Z70 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4496,Z7652,(R (R Z826 u78 78) u96 96)⟩,⟨(R u92 Z1389 92),Z5263,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2233 107),Z6188,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z261,Z3525,Z7231,Z261⟩,⟨(R u92 Z1017 92),Z4790,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1573,Z5461,Z1573,Z1573⟩,⟨(R (R Z2484 u110 110) u128 128),Z6458,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨Z383,Z3710,(R Z7345 u16 16),Z383⟩,⟨Z1124,Z4974,Z1124,Z1124⟩,⟨Z1833,(R Z5633 u90 90),Z1833,Z1833⟩,⟨(R Z2650 u56 56),(R Z6789 u118 118),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z3935 u96 96),Z7458,(R u107 Z557 107)⟩,⟨Z1203,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1203,Z1203⟩,⟨Z2041,(R Z5806 u127 127),Z2041,Z2041⟩,⟨(R u113 Z2937 113),(R Z6923 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z139,Z3380,Z7092,Z139⟩,⟨Z898,(R Z4551 u127 127),Z7703,Z898⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5306 u127 127),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u43 Z2249 43),(R Z6258 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z308,Z3561,Z7278,Z308⟩,⟨Z1034,(R Z4835 u90 90),Z1034,Z1034⟩,⟨Z1589,Z5500,Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z6590,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z399,Z3762,(R (R Z7373 u16 16) u118 118),Z399⟩,⟨Z1150,(R Z5011 u127 127),Z1150,Z1150⟩,⟨Z1869,(R Z5667 u96 96),Z1869,Z1869⟩,⟨Z2681,Z6815,Z2681,Z2681⟩⟩,⟨⟨(R u92 Z605 92),(R Z4118 u127 127),Z7501,(R u92 Z605 92)⟩,⟨(R u120 Z1231 120),(R (R Z5152 u78 78) u96 96),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u102 Z2079 102),Z5970,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R Z2996 u90 90),(R Z6942 u118 118),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3099 u128 128),Z6973,(R u65 Z24 65)⟩,⟨(R Z692 u16 16),Z4244,Z7558,(R Z692 u16 16)⟩,⟨Z1299,(R Z5209 u90 90),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6054,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z180,Z3454,(R Z7183 u16 16),Z180⟩,⟨Z958,(R Z4690 u127 127),Z958,Z958⟩,⟨Z1503,(R Z5373 u96 96),Z1503,Z1503⟩,⟨(R u45 Z2309 45),Z6318,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z344,Z3613,(R Z7309 u16 16),Z344⟩,⟨Z1090,Z4891,Z1090,Z1090⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5550 u96 96) u127 127),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2550 113),(R Z6748 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z477,Z3823,Z7408,Z477⟩,⟨Z1175,(R (R Z5063 u78 78) u96 96),Z1175,Z1175⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5722,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2807,Z6861,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3220 64),Z7014,(R u1 Z42 1)⟩,⟨Z758,(R Z4448 u90 90),Z7607,Z758⟩,⟨(R Z1328 u28 28),(R Z5236 u90 90),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2213 43),Z6122,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,Z7209,(R u65 Z221 65)⟩,⟨Z990,(R Z4757 u78 78),Z990,Z990⟩,⟨Z1524,Z5428,Z1524,Z1524⟩,⟨(R u45 Z2336 45),Z6406,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z365,Z3656,(R (R Z7328 u16 16) u118 118),Z365⟩,⟨Z1107,Z4932,Z1107,Z1107⟩,⟨(R u102 Z1774 102),(R Z5605 u90 90),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2604 113),(R Z6774 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3866,(R Z7430 u118 118),(R u43 Z522 43)⟩,⟨Z1191,(R (R Z5089 u78 78) u90 90),Z1191,Z1191⟩,⟨Z2003,(R Z5768 u96 96),Z2003,Z2003⟩,⟨(R (R u120 (R Z2888 u118 118) 120) u128 128),Z6903,(R (R u120 (R Z2888 u118 118) 120) u128 128),(R (R u120 (R Z2888 u118 118) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3327,(R (R Z7064 u16 16) u118 118),(R u1 Z89 1)⟩,⟨Z830,(R Z4514 u96 96),Z7657,Z830⟩,⟨(R u92 Z1393 92),(R Z5270 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2237 107),(R Z6233 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z273 u38 38),Z3540,Z7236,(R Z273 u38 38)⟩,⟨Z1022,Z4799,Z1022,Z1022⟩,⟨Z1577,(R Z5467 u96 96),Z1577,Z1577⟩,⟨(R u49 Z2491 49),Z6470,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z387,Z3719,(R (R Z7349 u16 16) u118 118),Z387⟩,⟨Z1132,(R Z4980 u90 90),Z1132,Z1132⟩,⟨Z1847,(R Z5640 u90 90),Z1847,Z1847⟩,⟨(R Z2654 u56 56),Z6795,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4029,Z7466,(R (R Z586 u16 16) u28 28)⟩,⟨Z1209,(R Z5127 u78 78),Z1209,Z1209⟩,⟨Z2047,Z5838,Z2047,Z2047⟩,⟨Z2962,(R Z6927 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z159,Z3390,Z7110,Z159⟩,⟨Z907,(R Z4564 u96 96),Z7771,Z907⟩,⟨Z1468,Z5324,Z1468,Z1468⟩,⟨(R u107 Z2269 107),(R Z6264 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z321,Z3569,Z7284,Z321⟩,⟨Z1044,Z4844,Z1044,Z1044⟩,⟨Z1594,(R Z5516 u90 90),Z1594,Z1594⟩,⟨(R u113 Z2514 113),(R Z6715 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z403,Z3769,(R Z7380 u16 16),Z403⟩,⟨Z1154,(R Z5018 u96 96),Z1154,Z1154⟩,⟨Z1877,(R Z5679 u127 127),Z1877,Z1877⟩,⟨(R u49 Z2694 49),Z6824,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4150 u78 78) u96 96),(R Z7508 u118 118),(R u92 Z610 92)⟩,⟨Z1239,(R Z5160 u78 78),Z1239,Z1239⟩,⟨Z2084,Z5982,Z2084,Z2084⟩,⟨(R u43 Z3016 43),Z6947,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u107 Z3041 107),Z6959,(R u1 Z5 1)⟩,⟨(R u45 Z625 45),(R Z4172 u78 78),Z7531,(R u45 Z625 45)⟩,⟨Z1254,(R (R Z5177 u78 78) u127 127),Z1254,Z1254⟩,⟨(R u120 (R u102 Z2089 102) 120),Z6006,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩⟩,⟨⟨Z164,Z3399,(R Z7141 u118 118),Z164⟩,⟨(R Z930 u90 90),(R Z4578 u96 96),(R Z7783 u118 118),(R Z930 u90 90)⟩,⟨Z1488,(R Z5341 u90 90),Z1488,Z1488⟩,⟨(R u107 Z2274 107),(R Z6286 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z330,Z3578,(R Z7296 u16 16),Z330⟩,⟨Z1064,(R Z4858 u127 127),Z1064,Z1064⟩,⟨Z1612,Z5529,Z1612,Z1612⟩,⟨Z2522,Z6723,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z423 1),Z3799,(R Z7386 u16 16),(R u1 Z423 1)⟩,⟨Z1159,Z5039,Z1159,Z1159⟩,⟨Z1882,(R Z5697 u127 127),Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z6848,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u109 Z3139 109) 126),Z6980,(R u65 Z29 65)⟩,⟨(R Z697 u16 16),Z4296,Z7573,(R Z697 u16 16)⟩,⟨Z1306,Z5219,Z1306,Z1306⟩,⟨Z2178,Z6074,Z2178,Z2178⟩⟩,⟨⟨Z188,Z3462,Z7189,Z188⟩,⟨Z968,(R Z4708 u127 127),Z968,Z968⟩,⟨Z1510,(R (R Z5381 u96 96) u127 127),Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R Z6334 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z349,Z3618,(R Z7315 u16 16),Z349⟩,⟨Z1096,(R Z4905 u78 78),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5576 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z6756,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3847,Z7416,Z489⟩,⟨Z1180,(R (R Z5072 u78 78) u127 127),Z1180,Z1180⟩,⟨(R u102 Z1970 102),Z5738,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u120 Z2816 120),Z6872,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3283 64),(R Z7037 u16 16),(R u65 Z63 65)⟩,⟨Z775,(R Z4458 u90 90),(R Z7623 u118 118),Z775⟩,⟨Z1378,Z5247,Z1378,Z1378⟩,⟨(R u43 Z2225 43),(R Z6170 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,Z7221,(R u65 Z233 65)⟩,⟨Z999,(R (R Z4767 u78 78) u127 127),Z999,Z999⟩,⟨Z1533,(R Z5440 u90 90),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6426,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3684,(R Z7335 u16 16),(R Z375 u16 16)⟩,⟨Z1112,(R Z4951 u127 127),Z1112,Z1112⟩,⟨(R u43 Z1789 43),(R (R Z5612 u90 90) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6780,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3882,(R Z7440 u118 118),(R u107 Z542 107)⟩,⟨Z1196,(R (R Z5102 u78 78) u90 90),Z1196,Z1196⟩,⟨Z2020,(R Z5776 u96 96),Z2020,Z2020⟩,⟨Z2893,Z6912,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,Z7073,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4534,(R Z7663 u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1448 92),Z5280,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2242,(R Z6240 u16 16),Z2242,Z2242⟩⟩,⟨⟨(R u102 Z286 102),Z3548,Z7257,(R u102 Z286 102)⟩,⟨Z1027,Z4814,Z1027,Z1027⟩,⟨Z1582,Z5478,Z1582,Z1582⟩,⟨(R u49 Z2499 49),Z6482,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z392,Z3739,(R Z7365 u16 16),Z392⟩,⟨(R Z1143 u118 118),(R Z4992 u96 96),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1853,(R Z5653 u96 96),Z1853,Z1853⟩,⟨(R u120 Z2665 120),(R Z6802 u118 118),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4046 u127 127),(R Z7479 u118 118),(R (R Z591 u16 16) u28 28)⟩,⟨Z1222,(R Z5142 u78 78),Z1222,Z1222⟩,⟨Z2058,(R Z5851 u127 127),Z2058,Z2058⟩,⟨(R u126 Z2973 126),Z6933,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3063 64),Z6964,(R u1 Z14 1)⟩,⟨(R u109 Z657 109),(R Z4214 u96 96),(R Z7535 u118 118),(R u109 Z657 109)⟩,⟨Z1275,(R Z5184 u78 78),Z1275,Z1275⟩,⟨Z2093,(R Z6040 u16 16),Z2093,Z2093⟩⟩,⟨⟨Z172,Z3433,(R Z7175 u16 16),Z172⟩,⟨(R Z934 u90 90),Z4604,Z7797,(R Z934 u90 90)⟩,⟨Z1494,(R (R Z5351 u90 90) u127 127),Z1494,Z1494⟩,⟨(R u107 Z2278 107),Z6298,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z334,Z3595,(R Z7301 u16 16),Z334⟩,⟨Z1070,(R Z4863 u96 96),Z1070,Z1070⟩,⟨(R (R Z1621 u96 96) u127 127),Z5539,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u49 Z2526 49),(R Z6732 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,Z7398,(R u65 Z446 65)⟩,⟨Z1163,(R Z5046 u127 127),Z1163,Z1163⟩,⟨Z1886,(R Z5708 u96 96),Z1886,Z1886⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6852 u118 118),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3191 126),Z7003,(R u65 Z34 65)⟩,⟨(R Z747 u16 16),Z4350,Z7597,(R Z747 u16 16)⟩,⟨Z1315,(R Z5225 u96 96),Z1315,Z1315⟩,⟨Z2201,(R Z6086 u118 118),Z2201,Z2201⟩⟩,⟨⟨Z192,Z3467,Z7194,Z192⟩,⟨Z982,Z4746,Z982,Z982⟩,⟨Z1516,(R Z5407 u127 127),Z1516,Z1516⟩,⟨(R u109 Z2324 109),Z6352,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z353,Z3633,(R Z7320 u16 16),Z353⟩,⟨Z1100,(R Z4915 u78 78),Z1100,Z1100⟩,⟨Z1755,(R (R Z5588 u90 90) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R Z6764 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3858,Z7420,(R (R Z508 u78 78) u90 90)⟩,⟨Z1184,(R Z5077 u78 78),Z1184,Z1184⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),(R Z5746 u127 127),(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,⟨(R u120 Z2823 120),Z6886,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,(R Z7055 u16 16),(R u65 Z67 65)⟩,⟨Z812,(R Z4474 u96 96),Z7637,Z812⟩,⟨(R Z1385 u28 28),(R Z5257 u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2229 107),Z6176,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z247,Z3521,Z7227,Z247⟩,⟨Z1008,Z4779,Z1008,Z1008⟩,⟨(R u126 Z1554 126),(R Z5453 u127 127),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u64 Z2452 64),Z6438,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z380,Z3694,(R (R Z7339 u16 16) u118 118),Z380⟩,⟨Z1116,Z4963,Z1116,Z1116⟩,⟨(R u107 Z1827 107),(R Z5620 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2642,Z6785,Z2642,Z2642⟩⟩,⟨⟨(R u107 Z551 107),Z3886,Z7455,(R u107 Z551 107)⟩,⟨Z1200,(R Z5112 u78 78),Z1200,Z1200⟩,⟨Z2029,(R (R Z5787 u96 96) u127 127),Z2029,Z2029⟩,⟨(R u113 Z2928 113),(R Z6919 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,Z7086,(R u65 Z127 65)⟩,⟨Z883,Z4544,Z7675,Z883⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),Z5300,(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R u43 Z2246 43),(R Z6248 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z300,Z3557,(R Z7268 u118 118),Z300⟩,⟨Z1031,(R Z4825 u127 127),Z1031,Z1031⟩,⟨Z1586,Z5494,Z1586,Z1586⟩,⟨(R u113 Z2507 113),(R Z6586 u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z396,Z3759,(R Z7370 u16 16),Z396⟩,⟨(R Z1147 u118 118),Z5006,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1862,(R Z5662 u127 127),Z1862,Z1862⟩,⟨(R u120 Z2672 120),Z6810,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u92 Z599 92),Z4102,Z7492,(R u92 Z599 92)⟩,⟨(R Z1226 u56 56),(R (R Z5148 u78 78) u96 96),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u102 Z2076 102),(R Z5867 u127 127),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u126 Z2984 126),Z6938,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z3093 92),Z6968,(R u65 Z21 65)⟩,⟨(R u109 Z664 109),Z4236,Z7547,(R u109 Z664 109)⟩,⟨Z1280,(R Z5198 u96 96),Z1280,Z1280⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6048,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z177,Z3439,(R Z7180 u16 16),Z177⟩,⟨Z945,Z4674,(R Z7808 u118 118),Z945⟩,⟨Z1499,(R Z5363 u96 96),Z1499,Z1499⟩,⟨(R u45 Z2301 45),Z6306,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z341,Z3602,(R Z7305 u16 16),Z341⟩,⟨Z1082,(R Z4875 u127 127),Z1082,Z1082⟩,⟨(R u64 Z1629 64),(R Z5545 u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2530 49),Z6740,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z471,Z3818,Z7405,Z471⟩,⟨Z1167,(R Z5057 u78 78),Z1167,Z1167⟩,⟨Z1890,(R Z5714 u96 96),Z1890,Z1890⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z6858,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R (R Z3209 u110 110) u118 118) 126),Z7009,(R u1 Z38 1)⟩,⟨Z753,(R Z4428 u90 90),(R Z7601 u118 118),Z753⟩,⟨Z1325,Z5232,Z1325,Z1325⟩,⟨(R Z2206 u110 110),Z6112,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨(R u1 Z200 1),Z3493,Z7203,(R u1 Z200 1)⟩,⟨Z986,(R Z4752 u78 78),Z986,Z986⟩,⟨Z1520,(R Z5418 u90 90),Z1520,Z1520⟩,⟨(R (R u109 Z2328 109) u110 110),Z6384,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z359,Z3641,(R Z7325 u16 16),Z359⟩,⟨Z1104,Z4922,Z1104,Z1104⟩,⟨(R u102 Z1770 102),(R (R Z5598 u90 90) u96 96),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2588 49),(R Z6770 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,Z3862,Z7426,Z512⟩,⟨Z1188,(R Z5083 u78 78),Z1188,Z1188⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z5756 u96 96),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,⟨(R u120 Z2876 120),(R Z6897 u118 118),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,(R Z7060 u16 16),(R u65 Z71 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4502,Z7653,(R (R Z827 u78 78) u96 96)⟩,⟨(R u92 Z1390 92),Z5265,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2234 107),Z6190,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R Z269 u38 38),Z3528,Z7232,(R Z269 u38 38)⟩,⟨Z1018,Z4792,Z1018,Z1018⟩,⟨Z1574,(R Z5463 u127 127),Z1574,Z1574⟩,⟨(R (R Z2485 u110 110) u128 128),Z6460,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z384,Z3713,(R Z7346 u16 16),Z384⟩,⟨Z1126,Z4976,Z1126,Z1126⟩,⟨Z1837,(R Z5635 u90 90),Z1837,Z1837⟩,⟨(R Z2651 u56 56),Z6790,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4008,Z7459,(R u107 Z558 107)⟩,⟨Z1204,(R (R Z5122 u78 78) u90 90),Z1204,Z1204⟩,⟨Z2043,Z5808,Z2043,Z2043⟩,⟨Z2942,(R Z6924 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z141,Z3382,Z7098,Z141⟩,⟨Z904,(R Z4552 u127 127),Z7705,Z904⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R Z5311 u127 127),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨(R u43 Z2250 43),(R Z6260 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z309,Z3563,(R Z7279 u118 118),Z309⟩,⟨(R u92 Z1035 92),(R (R Z4837 u90 90) u127 127),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1590,(R Z5502 u127 127),Z1590,Z1590⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z400,Z3763,(R Z7374 u16 16),Z400⟩,⟨Z1151,(R Z5012 u96 96),Z1151,Z1151⟩,⟨Z1870,(R Z5669 u96 96),Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4120 u127 127),Z7503,(R u92 Z607 92)⟩,⟨Z1233,(R (R Z5154 u78 78) u96 96),Z1233,Z1233⟩,⟨(R u120 Z2081 120),Z5972,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2999,Z6943,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3105,Z6974,(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R Z4250 u127 127),Z7567,(R Z693 u16 16)⟩,⟨(R Z1301 u90 90),(R Z5212 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2155,Z6056,Z2155,Z2155⟩⟩,⟨⟨Z182,Z3455,(R (R Z7184 u16 16) u118 118),Z182⟩,⟨Z959,(R Z4692 u127 127),Z959,Z959⟩,⟨Z1504,(R Z5375 u96 96),Z1504,Z1504⟩,⟨(R u45 Z2310 45),Z6320,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z345,Z3614,(R Z7311 u16 16),Z345⟩,⟨Z1091,(R Z4893 u127 127),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5558 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z6749,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,Z3825,Z7411,Z478⟩,⟨Z1176,(R Z5064 u78 78),Z1176,Z1176⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5724 u127 127),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2809 u56 56),Z6863,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,(R Z7018 u118 118),(R u1 Z43 1)⟩,⟨Z764,(R Z4449 u90 90),(R Z7608 u118 118),Z764⟩,⟨(R Z1330 u28 28),(R (R Z5237 u90 90) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2214 43),Z6124,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R Z7211 u118 118),(R u65 Z225 65)⟩,⟨Z992,(R (R Z4758 u78 78) u96 96),Z992,Z992⟩,⟨Z1525,(R Z5430 u127 127),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6414,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z366,Z3670,(R Z7329 u16 16),Z366⟩,⟨Z1108,Z4934,Z1108,Z1108⟩,⟨(R u102 Z1775 102),(R (R Z5607 u90 90) u127 127),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2605 113),(R (R Z6775 u16 16) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3868,Z7432,(R u43 Z528 43)⟩,⟨Z1192,(R (R Z5092 u78 78) u96 96),Z1192,Z1192⟩,⟨Z2006,(R Z5769 u96 96),Z2006,Z2006⟩,⟨(R u120 (R Z2889 u118 118) 120),Z6904,(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,(R Z7065 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4516 u96 96),Z7658,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1394 92),(R Z5271 u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2238 107),(R Z6234 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z276,Z3542,Z7239,Z276⟩,⟨(R u92 Z1023 92),(R Z4803 u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1578,(R Z5468 u96 96),Z1578,Z1578⟩,⟨(R u49 Z2492 49),Z6474,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z388,Z3721,(R Z7350 u16 16),Z388⟩,⟨Z1133,(R (R Z4981 u90 90) u96 96),Z1133,Z1133⟩,⟨Z1848,(R (R Z5642 u90 90) u127 127),Z1848,Z1848⟩,⟨(R u120 Z2659 120),Z6797,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4030,Z7471,(R Z587 u16 16)⟩,⟨Z1212,(R (R Z5128 u78 78) u96 96),Z1212,Z1212⟩,⟨Z2048,Z5840,Z2048,Z2048⟩,⟨Z2966,(R (R Z6928 u16 16) u118 118),Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z160,Z3392,Z7137,Z160⟩,⟨Z908,(R Z4566 u96 96),(R Z7772 u118 118),Z908⟩,⟨Z1470,(R Z5326 u127 127),Z1470,Z1470⟩,⟨(R u107 Z2270 107),(R Z6274 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z322,Z3570,(R Z7287 u118 118),Z322⟩,⟨Z1046,(R Z4848 u127 127),Z1046,Z1046⟩,⟨Z1596,(R (R Z5520 u90 90) u127 127),Z1596,Z1596⟩,⟨(R u113 Z2515 113),Z6716,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z404,Z3773,(R Z7381 u16 16),Z404⟩,⟨Z1155,(R (R Z5020 u96 96) u127 127),Z1155,Z1155⟩,⟨Z1878,Z5688,Z1878,Z1878⟩,⟨(R u49 Z2700 49),(R Z6825 u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4152 u78 78) u96 96),Z7509,(R u92 Z611 92)⟩,⟨(R u120 Z1240 120),(R Z5162 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2085 120),Z5984,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u43 Z3018 43),Z6948,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u107 Z3045 107),Z6960,(R u1 Z7 1)⟩,⟨(R u45 Z627 45),(R Z4180 u78 78),Z7532,(R u45 Z627 45)⟩,⟨Z1255,(R Z5178 u78 78),Z1255,Z1255⟩,⟨(R u102 Z2090 102),Z6008,(R u102 Z2090 102),(R u102 Z2090 102)⟩⟩,⟨⟨Z165,Z3417,Z7142,Z165⟩,⟨(R Z931 u90 90),(R Z4580 u96 96),(R Z7787 u118 118),(R Z931 u90 90)⟩,⟨Z1489,(R (R Z5342 u90 90) u96 96),Z1489,Z1489⟩,⟨(R u107 Z2275 107),(R Z6288 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z331,Z3589,(R Z7298 u16 16),Z331⟩,⟨Z1065,(R Z4859 u96 96),Z1065,Z1065⟩,⟨Z1615,(R Z5531 u127 127),Z1615,Z1615⟩,⟨(R u49 Z2523 49),Z6725,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R (R Z7388 u16 16) u118 118),(R u65 Z434 65)⟩,⟨Z1160,(R Z5041 u127 127),Z1160,Z1160⟩,⟨Z1883,Z5699,Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z6849,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R u109 Z3141 109) 126),Z6984,(R u65 Z30 65)⟩,⟨Z724,(R Z4310 u127 127),(R Z7574 u118 118),Z724⟩,⟨Z1312,(R Z5221 u127 127),Z1312,Z1312⟩,⟨Z2179,Z6076,Z2179,Z2179⟩⟩,⟨⟨Z189,Z3463,Z7190,Z189⟩,⟨Z970,(R Z4726 u127 127),Z970,Z970⟩,⟨Z1513,(R Z5389 u127 127),Z1513,Z1513⟩,⟨(R u109 Z2321 109),(R Z6336 u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z350,Z3619,(R (R Z7316 u16 16) u118 118),Z350⟩,⟨Z1097,(R Z4910 u78 78),Z1097,Z1097⟩,⟨Z1731,Z5578,Z1731,Z1731⟩,⟨(R Z2574 u118 118),Z6758,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z500,Z3848,Z7417,Z500⟩,⟨Z1181,(R Z5074 u78 78),Z1181,Z1181⟩,⟨(R u102 Z1973 102),Z5740,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2817 120),Z6875,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7039,(R u65 Z64 65)⟩,⟨Z776,(R (R Z4466 u90 90) u127 127),(R Z7627 u118 118),Z776⟩,⟨(R Z1381 u28 28),(R Z5248 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2226 107),(R Z6171 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3512,Z7222,(R u65 Z237 65)⟩,⟨Z1001,Z4770,Z1001,Z1001⟩,⟨Z1536,(R (R Z5442 u90 90) u127 127),Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6430,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3686,(R Z7336 u16 16),(R Z377 u16 16)⟩,⟨Z1113,(R Z4956 u96 96),Z1113,Z1113⟩,⟨(R u107 Z1815 107),(R (R Z5614 u90 90) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z6781,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3883,Z7442,(R u107 Z545 107)⟩,⟨Z1197,(R Z5104 u78 78),Z1197,Z1197⟩,⟨Z2021,(R (R Z5778 u96 96) u127 127),Z2021,Z2021⟩,⟨(R u49 Z2902 49),(R Z6913 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z7077,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4535,Z7664,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1449 92),Z5282,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2243 43),(R Z6242 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u102 Z289 102),Z3551,(R Z7261 u118 118),(R u102 Z289 102)⟩,⟨Z1028,(R Z4816 u96 96),Z1028,Z1028⟩,⟨Z1583,(R Z5480 u127 127),Z1583,Z1583⟩,⟨(R u49 Z2502 49),Z6486,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z393,Z3741,(R (R Z7366 u16 16) u118 118),Z393⟩,⟨(R Z1144 u118 118),Z4997,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1856,Z5657,Z1856,Z1856⟩,⟨(R u120 Z2666 120),Z6803,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u92 Z594 92),Z4080,Z7480,(R u92 Z594 92)⟩,⟨(R Z1223 u56 56),(R Z5143 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2067,Z5854,Z2067,Z2067⟩,⟨Z2975,Z6934,Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3076 u28 28),Z6965,(R u1 Z18 1)⟩,⟨(R u109 Z659 109),(R Z4216 u96 96),Z7536,(R u109 Z659 109)⟩,⟨Z1276,(R (R Z5186 u78 78) u127 127),Z1276,Z1276⟩,⟨(R u120 Z2094 120),Z6042,(R u120 Z2094 120),(R u120 Z2094 120)⟩⟩,⟨⟨Z173,Z3434,(R Z7176 u16 16),Z173⟩,⟨Z936,Z4612,Z7798,Z936⟩,⟨Z1495,(R Z5353 u96 96),Z1495,Z1495⟩,⟨(R u45 Z2297 45),Z6300,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z335,Z3596,(R Z7302 u16 16),Z335⟩,⟨Z1072,(R Z4865 u96 96),Z1072,Z1072⟩,⟨(R (R Z1622 u96 96) u127 127),(R Z5541 u127 127),(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u49 Z2527 49),Z6735,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3814,Z7399,(R u65 Z449 65)⟩,⟨Z1164,Z5048,Z1164,Z1164⟩,⟨Z1887,(R Z5710 u96 96),Z1887,Z1887⟩,⟨(R (R Z2757 u38 38) u56 56),Z6853,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩⟩,⟨⟨⟨Z35,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128),Z7004,Z35⟩,⟨(R Z748 u16 16),Z4352,Z7598,(R Z748 u16 16)⟩,⟨Z1316,Z5226,Z1316,Z1316⟩,⟨(R Z2202 u110 110),(R Z6088 u118 118),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z193,Z3488,(R Z7198 u118 118),Z193⟩,⟨Z983,Z4748,Z983,Z983⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨(R u109 Z2325 109),Z6354,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z354,Z3635,(R Z7321 u16 16),Z354⟩,⟨Z1101,(R Z4916 u78 78),Z1101,Z1101⟩,⟨(R Z1756 u38 38),(R Z5593 u90 90),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2579 49),(R Z6766 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3859,Z7421,(R Z509 u90 90)⟩,⟨Z1185,(R (R Z5078 u78 78) u96 96),Z1185,Z1185⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5751 u127 127),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R Z2839 u127 127),Z6888,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,(R Z7056 u16 16),(R u65 Z68 65)⟩,⟨Z821,(R Z4476 u96 96),(R Z7639 u118 118),Z821⟩,⟨(R u92 Z1387 92),(R Z5258 u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2230 107),Z6182,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z249,Z3522,Z7229,Z249⟩,⟨(R Z1014 u28 28),(R Z4783 u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5454 u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R Z2457 u16 16),Z6442,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z381,Z3707,(R Z7341 u16 16),Z381⟩,⟨Z1122,(R Z4965 u127 127),Z1122,Z1122⟩,⟨(R u107 Z1828 107),(R Z5622 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,Z6787,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z554 107),Z3889,Z7456,(R u107 Z554 107)⟩,⟨Z1201,(R (R Z5114 u78 78) u127 127),Z1201,Z1201⟩,⟨Z2032,Z5802,Z2032,Z2032⟩,⟨(R u113 Z2930 113),(R Z6920 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3376,Z7090,(R u65 Z128 65)⟩,⟨Z894,(R Z4549 u127 127),(R Z7678 u118 118),Z894⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R Z5302 u127 127),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R u43 Z2247 43),(R Z6250 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z304,Z3559,Z7270,Z304⟩,⟨(R u92 Z1032 92),(R (R Z4828 u90 90) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1587,Z5496,Z1587,Z1587⟩,⟨(R u113 Z2508 113),(R Z6587 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z397,Z3760,(R Z7371 u16 16),Z397⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨Z1866,(R Z5663 u96 96),Z1866,Z1866⟩,⟨(R u120 Z2673 120),Z6812,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z602,Z4104,Z7493,Z602⟩,⟨(R Z1227 u56 56),(R (R Z5150 u78 78) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u102 Z2077 102),Z5954,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2986,Z6940,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u92 Z3094 92),Z6969,(R u65 Z22 65)⟩,⟨(R Z665 u78 78),Z4241,Z7549,(R Z665 u78 78)⟩,⟨Z1292,Z5203,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6050,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z178,Z3451,(R Z7181 u16 16),Z178⟩,⟨Z954,Z4676,Z954,Z954⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z6314,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z342,Z3606,(R Z7307 u16 16),Z342⟩,⟨Z1083,Z4886,Z1083,Z1083⟩,⟨(R u64 Z1634 64),(R Z5546 u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z472,Z3820,Z7406,Z472⟩,⟨Z1168,(R Z5059 u78 78),Z1168,Z1168⟩,⟨(R u45 Z1904 45),(R (R Z5716 u96 96) u127 127),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2787,(R Z6859 u118 118),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z7011,(R u1 Z39 1)⟩,⟨Z755,(R (R Z4430 u90 90) u96 96),Z7602,Z755⟩,⟨Z1326,(R Z5234 u127 127),Z1326,Z1326⟩,⟨(R u43 Z2211 43),Z6118,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3495,Z7204,(R u1 Z201 1)⟩,⟨Z988,(R Z4754 u78 78),Z988,Z988⟩,⟨Z1521,(R Z5421 u96 96),Z1521,Z1521⟩,⟨(R u45 Z2330 45),Z6402,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z360,Z3653,(R Z7326 u16 16),Z360⟩,⟨Z1105,(R Z4924 u90 90),Z1105,Z1105⟩,⟨Z1771,(R Z5602 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R Z6771 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3863,Z7428,(R u43 Z516 43)⟩,⟨Z1189,(R Z5085 u78 78),Z1189,Z1189⟩,⟨Z1996,(R Z5758 u96 96),Z1996,Z1996⟩,⟨(R u120 Z2885 120),(R Z6901 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨Z87,Z3325,(R Z7061 u16 16),Z87⟩,⟨(R Z828 u96 96),(R Z4510 u127 127),Z7655,(R Z828 u96 96)⟩,⟨(R u92 Z1391 92),(R Z5267 u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2235 107),Z6198,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R Z270 u38 38),Z3536,Z7233,(R Z270 u38 38)⟩,⟨(R u92 Z1020 92),Z4794,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1575,(R Z5464 u96 96),Z1575,Z1575⟩,⟨(R Z2486 u128 128),Z6462,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z385,Z3715,(R Z7347 u16 16),Z385⟩,⟨Z1127,(R Z4978 u127 127),Z1127,Z1127⟩,⟨Z1840,(R (R Z5637 u90 90) u127 127),Z1840,Z1840⟩,⟨Z2652,Z6793,Z2652,Z2652⟩⟩,⟨⟨Z559,(R Z4010 u96 96),Z7463,Z559⟩,⟨Z1206,(R (R Z5124 u78 78) u90 90),Z1206,Z1206⟩,⟨Z2044,(R Z5810 u127 127),Z2044,Z2044⟩,⟨Z2946,(R Z6925 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z149,Z3384,Z7101,Z149⟩,⟨Z905,(R Z4554 u96 96),Z7707,Z905⟩,⟨Z1466,(R Z5317 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R Z6261 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z310,Z3564,Z7280,Z310⟩,⟨Z1038,Z4838,Z1038,Z1038⟩,⟨Z1591,(R Z5507 u127 127),Z1591,Z1591⟩,⟨(R u113 Z2512 113),(R Z6692 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z401,Z3764,(R Z7375 u16 16),Z401⟩,⟨Z1152,(R Z5015 u96 96),Z1152,Z1152⟩,⟨Z1873,(R (R Z5671 u96 96) u127 127),Z1873,Z1873⟩,⟨(R u49 Z2688 49),Z6821,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4140 u78 78) u90 90),Z7504,(R u92 Z608 92)⟩,⟨(R u120 Z1234 120),(R (R (R Z5156 u78 78) u96 96) u127 127),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2082,Z5976,Z2082,Z2082⟩,⟨(R u43 Z3005 43),Z6944,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3119 45),Z6975,(R u65 Z26 65)⟩,⟨(R Z694 u16 16),(R Z4252 u127 127),Z7569,(R Z694 u16 16)⟩,⟨(R Z1302 u90 90),Z5213,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,Z6068,Z2175,Z2175⟩⟩,⟨⟨Z184,Z3456,(R Z7185 u16 16),Z184⟩,⟨Z960,Z4698,Z960,Z960⟩,⟨Z1506,(R Z5376 u96 96),Z1506,Z1506⟩,⟨(R u45 Z2311 45),Z6326,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z346,Z3615,(R Z7312 u16 16),Z346⟩,⟨Z1093,Z4895,Z1093,Z1093⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5571 u127 127),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),Z6750,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z480,Z3830,Z7412,Z480⟩,⟨Z1177,(R Z5067 u78 78),Z1177,Z1177⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5733,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2810 u56 56),Z6869,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3270 64),(R Z7023 u118 118),(R u1 Z44 1)⟩,⟨Z772,(R Z4450 u90 90),(R Z7614 u118 118),Z772⟩,⟨(R Z1333 u28 28),(R Z5242 u90 90),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2218 43),Z6140,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,Z7212,(R u65 Z226 65)⟩,⟨Z993,(R Z4759 u78 78),Z993,Z993⟩,⟨Z1527,(R (R Z5433 u90 90) u96 96),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6418,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z369,Z3680,(R Z7330 u16 16),Z369⟩,⟨Z1109,(R Z4936 u127 127),Z1109,Z1109⟩,⟨(R u102 Z1776 102),(R (R Z5608 u90 90) u96 96),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2612 113),(R Z6776 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3875,Z7435,(R u43 Z530 43)⟩,⟨Z1193,(R Z5097 u78 78),Z1193,Z1193⟩,⟨Z2012,(R Z5771 u96 96),Z2012,Z2012⟩,⟨(R (R u120 (R Z2890 u118 118) 120) u128 128),Z6905,(R (R u120 (R Z2890 u118 118) 120) u128 128),(R (R u120 (R Z2890 u118 118) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,(R Z7066 u16 16),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4520,Z7660,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1395 92),(R Z5272 u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2239 107),(R Z6235 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u102 Z277 102),Z3545,Z7240,(R u102 Z277 102)⟩,⟨(R u92 Z1024 92),Z4808,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1579,(R Z5470 u96 96),Z1579,Z1579⟩,⟨(R u49 Z2493 49),Z6476,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z389,Z3724,(R Z7351 u16 16),Z389⟩,⟨Z1135,(R Z4986 u90 90),Z1135,Z1135⟩,⟨Z1849,(R Z5644 u90 90),Z1849,Z1849⟩,⟨(R u120 Z2660 120),Z6798,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4031,Z7474,(R (R Z588 u16 16) u28 28)⟩,⟨Z1213,(R Z5133 u78 78),Z1213,Z1213⟩,⟨Z2049,(R Z5842 u127 127),Z2049,Z2049⟩,⟨(R Z2968 u62 62),(R Z6929 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨Z161,Z3393,Z7138,Z161⟩,⟨Z921,(R Z4568 u96 96),Z7773,Z921⟩,⟨Z1471,(R Z5330 u96 96),Z1471,Z1471⟩,⟨(R u107 Z2271 107),(R (R Z6278 u16 16) u118 118),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z323,Z3572,(R Z7293 u16 16),Z323⟩,⟨Z1056,(R Z4849 u96 96),Z1056,Z1056⟩,⟨Z1597,Z5521,Z1597,Z1597⟩,⟨(R u113 Z2517 113),Z6718,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z405,Z3793,(R Z7383 u16 16),Z405⟩,⟨Z1156,Z5024,Z1156,Z1156⟩,⟨Z1879,(R Z5692 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2718 113),Z6831,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z613,(R Z4166 u78 78),Z7510,Z613⟩,⟨(R u120 Z1243 120),(R (R Z5164 u78 78) u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u102 Z2086 102),Z5993,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u107 Z3028 107),Z6950,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40883 ok40883)
