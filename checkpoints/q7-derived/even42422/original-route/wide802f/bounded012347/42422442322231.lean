import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s38333 : Store4 := (N (N (N (N (N (L 3589 31779413 8316449356544008 3589) (L 7616011 44123688 16240641866794 7616011) (L 8527424074368146 6556134180149278 8527424074368146 8527424074368146) (L 15421268398224 15343269451784 15421268398224 15421268398224)) (N (L 9802355207 208131 8316449893414924 9802355207) (L 30783392389 7048438636105744 30783392389 30783392389) (L 5660817894048293914 7260510164118568 5660817894048293914 5660817894048293914) (L 59093705 15348104454164 59093705 59093705)) (N (L 10611335695 201009 8597925945964564 10611335695) (L 31587130027 6415121007530008 31587130027 31587130027) (L 30791801541 12392891181102 30791801541 30791801541) (L 58983 16247770634278 58983 58983)) (N (L 40708755 218459 6626091413294116 40708755) (L 8468585999 22580056092 8468585999 8468585999) (L 5984585725245949964 27696602166 5984585725245949964 5984585725245949964) (L 31333140680 16795923703876 31333140680 31333140680))) (N (N (L 75399 31780407 6202638773266444 75399) (L 81439 24470417462 8601228238968880 81439) (L 49638067 7471477617092638 49638067 49638067) (L 29181184661 15349711927304 29181184661 29181184661)) (N (L 27015844485 211217 8385307078052878 27015844485) (L 31052357287 6556269740055568 31052357287 31052357287) (L 8202775085 27424495656 8202775085 8202775085) (L 113307 28363538470 113307 113307)) (N (L 27829026447 210235 12116950016038 27829026447) (L 6051088909 7893689279997976 6051088909 6051088909) (L 54365831 14179597589550 54365831 54365831) (L 120515 16246161070122 120515 120515)) (N (L 28628560531 209257 8597103459721252 28628560531) (L 23802498703 12805997094940 23802498703 23802498703) (L 31863442061 27429214266 31863442061 31863442061) (L 65920747 8172413332232200 65920747 65920747))) (N (N (L 18094597 66975467 16376747056140 18094597) (L 42286737 58820192 8387374836385852 42286737) (L 32932981397 7895339352758302 32932981397 32932981397) (L 60999 15348102357004 60999 60999)) (N (L 40704651 211229 12253580518420 40704651) (L 14103628297 7190413076100112 14103628297 14103628297) (L 8471211567 7893691964352556 8471211567 8471211567) (L 24422989 15346766466084 24422989 24422989)) (N (L 10884489741 202053 12942925920304 10884489741) (L 23801976485 26883428376 23801976485 23801976485) (L 31325523653 8949636525487156 31325523653 31325523653) (L 26511909 14526162962482 26511909 26511909)) (N (L 40185491 213369 8601226628356132 40185491) (L 6588486161 15418152481820 6588486161 6588486161) (L 32132931215 27432884296 32132931215 32132931215) (L 31869474988 12940772145160 31869474988 31869474988))) (N (N (L 3936775 34291178718 6626363069977612 3936775) (L 84517 10464719286288 84517 84517) (L 93877 7048854174194728 93877 93877) (L 102039 28357196814 102039 102039)) (N (L 4830535840238408708 207141 8174201649253396 4830535840238408708) (L 61166245 17474107535376 61166245 61166245) (L 49373344 27425544236 49373344 49373344) (L 130783 16795915315236 130783 130783)) (N (L 23794621065 216399 15968193531964 23794621065) (L 31855037069 34131213336 31855037069 31855037069) (L 8177645701662856 14592719759412 8177645701662856 8177645701662856) (L 62771943 16385215355964 62771943 62771943)) (N (L 40185493 11222520970264 16789862906918 40185493) (L 91699 30096277532 91699 91699) (L 13040392721 15420574711884 13040392721 13040392721) (L 16455422287022 8174200038640648 16455422287022 16455422287022)))) (N (N (N (L 5639 30722613 7331836686534664 5639) (L 41760395 14044992935988 8315767530480688 41760395) (L 8201201173 7470927861274654 8201201173 8201201173) (L 58963 15344343197704 58963 58963)) (N (L 9804456457 201993 8316999649232908 9804456457) (L 8034428933981316 11564230922256 8034428933981316 8034428933981316) (L 25416263323 8949360036965416 25416263323 25416263323) (L 48733 29969382420 48733 48733)) (N (L 21378702987 197939 11429486808100 21378702987) (L 31590276779 22588444696 31590276779 31590276779) (L 8036632798268098 24473267246 8036632798268098 8036632798268098) (L 58947 16797526452262 58947 58947)) (N (L 7400970914441363 213345 8596416264948772 7400970914441363) (L 6319525391 12804923349020 6319525391 6319525391) (L 31864494795 14592988194870 31864494795 31864494795) (L 31333126312 16798746208360 31333126312 31333126312))) (N (N (L 83595 66973415 8595176093132812 83595) (L 10069198377856014 17480968371258 8597929972496434 10069198377856014) (L 25414690469 6556821374921758 25414690469 25414690469) (L 32939281045 15352396292104 32939281045 32939281045)) (N (L 5921439234722948 220433 12113703100430 5921439234722948) (L 8104385361822854 23391656976 8104385361822854 8104385361822854) (L 16021037 7895890450753576 16021037 16021037) (L 108235 28366684210 108235 108235)) (N (L 7259959083474570 198973 15965240741926 7259959083474570) (L 14641550861 6556820569615384 14641550861 14641550861) (L 14112034373 30110433326 14112034373 14112034373) (L 100003 15348380230704 100003 100003)) (N (L 28635900549 207213 8597240898675748 28635900549) (L 32123999911 24190674972 32123999911 32123999911) (L 8317833031813260 27697650746 8317833031813260 8317833031813260) (L 61707947 6202225919532040 61707947 61707947))) (N (N (L 37032581 17488499299514 6203738284902412 37032581) (L 30241272465 30115950688 8388199470112828 30241272465) (L 8470160935 7895889108576286 8470160935 8470160935) (L 111315 16797519636492 111315 111315)) (N (L 44899979 218397 16239310198804 44899979) (L 22726658697 7472850127589392 22726658697 22726658697) (L 17062196783 7049679344792620 17062196783 17062196783) (L 24418845 15348377084964 24418845 24418845)) (N (L 9575653213215752 206151 15966582919216 9575653213215752) (L 23264578189 27420301336 23264578189 23264578189) (L 28104297097 13768086032436 28104297097 28104297097) (L 61196965 16383602121778 61196965 61196965)) (N (L 41758355 221561 7330466323521574 41758355) (L 20897309677584 26875039772 20897309677584 20897309677584) (L 7825252091006094 28506630216 7825252091006094 7825252091006094) (L 12886153764588622 16239307053064 12886153764588622 12886153764588622))) (N (N (L 4722237929827078151 65121 6274931663331340 4722237929827078151) (L 5263726381306497570 37763088 5263726381306497570 5263726381306497570) (L 93849 23397948456 93849 93849) (L 25473621 16246153730062 25473621 25473621)) (N (L 23257750149 202023 8596688995374100 23257750149) (L 8174891678910600 39860248 8174891678910600 8174891678910600) (L 102083 28499290156 102083 102083) (L 30257029793 15348109172774 30257029793 30257029793)) (N (L 28097979021 212309 26348652606 28097979021) (L 8315629705185420 12528165338140 8315629705185420 8315629705185420) (L 54368971 47247412 54368971 54368971) (L 64872167 31197024318 64872167 64872167)) (N (L 21649238665 15415080173592 6626779413372970 21649238665) (L 5514450355327091730 34124394524 5514450355327091730 5514450355327091730) (L 30253883085 30118821966 30253883085 30253883085) (L 124531 11700580930568 124531 124531)))) (N (N (N (L 34323 32946899156 8599298724896776 34323) (L 12803069781130 47269428 7331292299425840 12803069781130) (L 15717393941 6415534129699870 15717393941 15717393941) (L 124627 14522125405192 124627 124627)) (N (L 4758337232222555140 199949 11291506264078 4758337232222555140) (L 5298136284355380230 7189451003418640 5298136284355380230 5298136284355380230) (L 33737762475 25008567336 33737762475 33737762475) (L 48667 16246155302932 48667 48667)) (N (L 23526186631 214325 12941315307556 23526186631) (L 8245948021818506 7893139524179992 8245948021818506 8245948021818506) (L 8036632797480068 25010140206 8036632797480068 8036632797480068) (L 124645 14525087119402 124645 124645)) (N (L 7121154581 197987 11704339026980 7121154581) (L 14910510607 15416273426460 14910510607 14910510607) (L 31863445133 47771702 31863445133 31863445133) (L 28628523 16799286225004 28628523 28628523))) (N (N (L 6836920372497540 31780457 12116139466764 6836920372497540) (L 21381328527 53577292 13494268230716 21381328527) (L 49638053 8949358694788126 49638053 49638053) (L 8599858840176788 16247762769928 8599858840176788 8599858840176788)) (N (L 7048439728771718 205077 8175712672446478 7048439728771718) (L 6587436581 24196966416 6587436581 6587436581) (L 16017949 15415742873640 16017949 16017949) (L 104091 41985598 104091 104091)) (N (L 2285640201 197951 12942120613930 2285640201) (L 8200149517 12527377345560 8200149517 8200149517) (L 10890807817 17478134067246 10890807817 10890807817) (L 30724709 15972895346736 30724709 30724709)) (N (L 7471476828873860 203119 8175715625236516 7471476828873860) (L 16378903745702 14180660309020 16378903745702 16378903745702) (L 106063 14593525065786 106063 106063) (L 12814616116631596 11015016163336 12814616116631596 12814616116631596))) (N (N (L 39131781 30726717 8174063136557068 39131781) (L 18979 99960 8600954971672636 18979) (L 10915272581729302 15414400696350 10915272581729302 10915272581729302) (L 111255 14522126978062 111255 111255)) (N (L 7118946179815563 215327 5992633124538388 7118946179815563) (L 31319216807 8950868644239376 31319216807 31319216807) (L 17062194719 7894104281216044 17062194719 17062194719) (L 58043085 29973576740 58043085 58043085)) (N (L 23794622093 216393 12943194355762 23794622093) (L 31855040141 27688737816 31855040141 31855040141) (L 29180138121 14042963941428 29180138121 29180138121) (L 64342725 14526165583932 64342725 64342725)) (N (L 48049799 213919 12941558052902 48049799) (L 23802501777 27411912732 23802501777 23802501777) (L 107089 34143796296 107089 107089) (L 12886153763527726 6625950216243208 12886153763527726 12886153763527726))) (N (N (L 39657095 199555 8174887770284044 39657095) (L 24338846373 6132957760207888 24338846373 24338846373) (L 47534745 6556685278144552 47534745 47534745) (L 31769177 16795909548046 31769177 31769177)) (N (L 11839114384516 197931 8174888844025876 11839114384516) (L 14376787499 7188490004479000 14376787499 14376787499) (L 5840188786643076100 15416279744556 5840188786643076100 5840188786643076100) (L 15491736383648 15349719791654 15491736383648 15491736383648)) (N (L 6203464102779016 221525 31985818686 6203464102779016) (L 89647 21237873692 89647 89647) (L 105037 25012237366 105037 105037) (L 60657319 32002333758 60657319 60657319)) (N (L 42283657 27431573532 8597104265027626 42283657) (L 5516420955310408722 7259546749259806 5516420955310408722 5516420955310408722) (L 30253883025 30120394836 30253883025 30253883025) (L 64349875 7330462296989704 64349875 64349875)))) (N (N (N (L 75397 16868812368052 6624438924614668 75397) (L 9998691925767188 47737891 8597929704060976 9998691925767188) (L 15717386773 11978426833950 15717386773 15717386773) (L 6128983214411523140 15348101308424 6128983214411523140 6128983214411523140)) (N (L 20573393543 208141 14315163262990 20573393543) (L 5299825684776764422 11839108831248 5299825684776764422 5299825684776764422) (L 17205151224986 26887622696 17205151224986 17205151224986) (L 114397 16787447004692 114397 114397)) (N (L 27829019279 213303 15964972306468 27829019279) (L 8200149547 7048852026711064 8200149547 8200149547) (L 5876288089845695494 13767280726062 5876288089845695494 5876288089845695494) (L 124647 14526160865322 124647 124647)) (N (L 4973805503337735172 199017 6626778608066596 4973805503337735172) (L 14914706959 14042147085340 14914706959 14914706959) (L 29717011085 26892341306 29717011085 29717011085) (L 62773995 5850244757067784 62773995 62773995))) (N (N (L 9703941 65147 13490529011724 9703941) (L 15277240429710 15421668114516 16380497263676 15277240429710) (L 64318117 12803060560926 64318117 64318117) (L 45639 29972568076 45639 45639)) (N (L 11278859 214297 11291507836948 11278859) (L 14105727527 24465402896 14105727527 14105727527) (L 49641133 17477328760872 49641133 49641133) (L 25475669 31197053032 25475669 25475669)) (N (L 10876100105 209815 16240655521834 10876100105) (L 14645746213 12802255254552 14645746213 14645746213) (L 5912387943877872708 12531135441972 5912387943877872708 5912387943877872708) (L 28625477 16797529073712 28625477 28625477)) (N (L 8139287 205173 16239836560420 8139287) (L 90673 24459111452 90673 90673) (L 6020121941324106766 48820282 6020121941324106766 6020121941324106766) (L 31871060140 11291504691208 31871060140 31871060140))) (N (N (L 51718789 33349183 6626088192068620 51718789) (L 84643 6132545443344400 8601230923323460 84643) (L 48058007 17475986583582 48058007 48058007) (L 114375 15348102881294 114375 114375)) (N (L 10346570253 198949 8174064210298900 10346570253) (L 46486181 30102568976 46486181 46486181) (L 96945 7191378906877996 96945 96945) (L 65119 15972892200996 65119 65119)) (N (L 28089589385 218445 16791485081650 28089589385) (L 31859237549 30104666136 31859237549 31859237549) (L 7614145052117128 14180402895924 7614145052117128 7614145052117128) (L 118375 16246165788732 118375 118375)) (N (L 19253271211028 211867 8316453383075878 19253271211028) (L 46488233 15421642156060 46488233 46488233) (L 13040393801 7895895282591820 13040393801 13040393801) (L 34288291503 8385168833792008 34288291503 34288291503))) (N (N (L 52252295 203659 12938068391948 52252295) (L 30780246661 10877036149776 30780246661 30780246661) (L 8471737907 24203257896 8471737907 8471737907) (L 31765017 15346493835284 31765017 31765017)) (N (L 14041895736452 207147 8597238751192084 14041895736452) (L 5372024290913567754 10878109891608 5372024290913567754 5372024290913567754) (L 30789702341 17477865631788 30789702341 30789702341) (L 54885 14527770435622 54885 54885)) (N (L 75283 217431 16799269709932 75283) (L 14911036971 14041341775900 14911036971 14911036971) (L 14651005453 7895342573983798 14651005453 14651005453) (L 12674634408839240 15971289976900 12674634408839240 12674634408839240)) (N (L 7610840062175368 99868 7331291494119466 7610840062175368) (L 32664020627 11566109970462 32664020627 32664020627) (L 30253879953 58781792 30253879953 30253879953) (L 8813030826419378 12937531521032 8813030826419378 8813030826419378))))) (N (N (N (N (L 5637 31779381 8386818101245960 5637) (L 15481371 51206188 8319477576945706 15481371) (L 8527424342803602 7048715393062942 8527424342803602 8527424342803602) (L 15421267873936 14518904167432 15421267873936 15421267873936)) (N (L 9808646663 209815 8386818638116876 9808646663) (L 6345029317903492 7189176125509648 6345029317903492 6345029317903492) (L 5660817894048289818 7893828866436136 5660817894048289818 5660817894048289818) (L 59093657 14523739169812 59093657 59093657)) (N (L 10615529999 203057 16787446987796 10615529999) (L 25144153739 6555858496933912 25144153739 25144153739) (L 28642216581 8949223403317294 28642216581 28642216581) (L 52803 16383598976038 52803 52803)) (N (L 47000211 221531 7329778860313636 47000211) (L 14914708015 17477328719900 14914708015 14914708015) (L 5984586550283113484 14180671331382 5984586550283113484 5984586550283113484) (L 31333140648 16797534316612 31333140648 31333140648))) (N (N (L 83591 31254071 6624851241478156 83591) (L 10069194215795726 15419384053818 12943168665650 10069194215795726) (L 47539877 24200636446 47539877 47539877) (L 32940337813 28355623944 32940337813 32940337813)) (N (L 27022135941 213265 8596413312158734 27022135941) (L 31050256007 7048850952969232 31050256007 31050256007) (L 8202775069 14041353328680 8202775069 8202775069) (L 114379 29974151206 114379 114379)) (N (L 6132957785691270 212283 12254388970534 6132957785691270) (L 14641550885 24199063576 14641550885 14641550885) (L 8106588688450694 8951010109725742 8106588688450694 8106588688450694) (L 120483 16383600024618 120483 120483)) (N (L 28635900563 199021 6626916047021092 28635900563) (L 32124526247 14042952394780 32124526247 32124526247) (L 31867640461 14043769247802 31867640461 31867640461) (L 62772939 8313150821636104 62772939 62772939))) (N (N (L 9710085 66975419 16789063919628 9710085) (L 30241275537 30096277539 8598481070491708 30241275537) (L 32930876053 27421874206 32930876053 32930876053) (L 36375 14525079255052 36375 36375)) (N (L 44898955 212253 12940775290900 44898955) (L 14105727497 25002275856 14105727497 14105727497) (L 8471211551 24204306476 8471211551 8471211551) (L 47701 14522669618212 47701 47701)) (N (L 10884489737 204101 23664294960 10884489737) (L 23801976461 13764327936024 23801976461 23801976461) (L 31327621831 7191379980619828 31327621831 31327621831) (L 62247653 14527773581362 62247653 62247653)) (N (L 41759383 214393 6626366559638566 41759383) (L 10699422554935312 48788508 10699422554935312 10699422554935312) (L 32132404879 14045648296008 32132404879 32132404879) (L 122479 21510519816 122479 122479))) (N (N (L 10228231 34290130142 11701117801484 10228231) (L 7125357093 8947295231422480 7125357093 7125357093) (L 48065193 7189591663598632 48065193 48065193) (L 126615 29967809550 126615 126615)) (N (L 4830535840239196676 208165 6204151675507732 4830535840239196676) (L 31317117577 10878086297624 31317117577 31317117577) (L 35395 8950872402335788 35395 35395) (L 114335 16797525927972 114335 114335)) (N (L 28089588361 221519 16243071440956 28089588361) (L 31859235469 17475181277208 31859235469 31859235469) (L 104011 30112006196 104011 104011) (L 64869095 16795921606716 64869095 64869095)) (N (L 21649239689 12391423174680 8389845784776742 21649239689) (L 7933291059 17484844941340 7933291059 7933291059) (L 13040390673 53538892 13040390673 13040390673) (L 17486886575278 8385306272746504 17486886575278 17486886575278)))) (N (N (N (L 9735 30714421 8177086256685064 9735) (L 49102491 14592731031604 8597242509288496 49102491) (L 15719492147 23126890526 15719492147 15719492147) (L 42515 29972566024 42515 42515)) (N (L 9808650761 206089 8319473550413836 9808650761) (L 8034429470852228 8948394743058448 8034429470852228 8034429470852228) (L 33738290867 7049678807921704 33738290867 33738290867) (L 47691 14526155098132 47691 47691)) (N (L 23526186635 199987 11704364717092 23526186635) (L 6556273527833738 11565304664088 6556273527833738 6556273527833738) (L 7473132551373956 8949360842271790 7473132551373956 7473132551373956) (L 6381115388755739682 14523476500522 6381115388755739682 6381115388755739682)) (N (L 76309 215393 6204153822991396 76309) (L 14910510631 13766999693340 14910510631 14910510631) (L 28105348749 30112530486 28105348749 28105348749) (L 31332602024 16798749354088 31332602024 31332602024))) (N (N (L 99979 66973367 11291505739788 99979) (L 5155429569463331854 14595423774792 16241715608626 5155429569463331854) (L 24340417173 7049402587835422 24340417173 24340417173) (L 8600134121530564 15971274248200 8600134121530564 8600134121530564)) (N (L 7047339141565572 210195 12938336827406 7047339141565572) (L 8104935117636742 11976547785744 8104935117636742 8104935117636742) (L 16021021 28498241576 16021021 16021021) (L 128723 29977296946 128723 128723)) (N (L 7259959083474566 203069 16377557605414 7259959083474566) (L 8200149541 7471614250740760 8200149541 8200149541) (L 9816541705 15416548180014 9816541705 9816541705) (L 8530729332999330 14525088692272 8530729332999330 8530729332999330)) (N (L 12389946041476 209261 12941289617444 12389946041476) (L 32123999887 17478939338780 32123999887 32123999887) (L 8318658068976780 14181208202298 8318658068976780 8318658068976780) (L 121453 6624438387743752 121453 121453))) (N (N (L 39129733 60013 6274107029604364 39129733) (L 59064985 17484854656096 8599305704218684 59064985) (L 15988452903 28495620126 15988452903 15988452903) (L 114393 14519711049742 114393 114393)) (N (L 53288587 220445 16376749153300 53288587) (L 31317118629 26881331216 31317118629 31317118629) (L 17062196767 7190416834196524 17062196767 17062196767) (L 47645 14525085546532 47645 47645)) (N (L 9575653213214728 211273 16241460828208 9575653213214728) (L 31855040165 14039205845016 31855040165 31855040165) (L 31329718981 7473129837336628 31329718981 31329718981) (L 64346853 16795918985266 64346853 64346853)) (N (L 48049811 199555 8174891259944998 48049811) (L 20897309675536 17481623703580 20897309675536 20897309675536) (L 8389164252632206 30117249096 8389164252632206 8389164252632206) (L 12886153764588590 16789062871048 12886153764588590 12886153764588590))) (N (N (L 37556871 33354337 6626775386841100 37556871) (L 5263725831013024772 19358824464 5263725831013024772 5263725831013024772) (L 48059033 11979769011240 48059033 48059033) (L 23374409 16247764342798 23374409 23374409)) (N (L 27552717445 204071 6274932737073172 27552717445) (L 87595 20432566296 87595 87595) (L 104131 14591646017580 104131 104131) (L 30255981217 14523743888422 30255981217 30255981217)) (N (L 23798817417 214357 27959271486 23798817417) (L 8316454742348940 14589757504540 8316454742348940 8316454742348940) (L 53843595 34138553396 53843595 53843595) (L 62770887 31730751550 62770887 62770887)) (N (L 42283669 15419375140888 12117461196842 42283669) (L 5516420955310679586 6133646834028574 5516420955310679586 5516420955310679586) (L 28105874065 15420843147342 28105874065 28105874065) (L 30729779 7330049980126216 30729779 30729779)))) (N (N (N (L 4650039322884967428 32946899124 8389841758244872 4650039322884967428) (L 8194894349 24201982004 8175717235849264 8194894349) (L 8201194005 6556271619103774 8201194005 8201194005) (L 108179 15346759126024 108179 108179)) (N (L 4758337233296296964 203021 12116139991054 4758337233296296964) (L 5299825684777029154 7259819748120592 5299825684777029154 5299825684777029154) (L 12944407090330 12804402738216 12944407090330 12944407090330) (L 38427 16247765915668 38427 38427)) (N (L 27821153927 219445 22053682212 27821153927) (L 8245948290253962 23125317656 8245948290253962 8245948290253962) (L 101959 12805208044590 101959 101959) (L 117443 15349720840234 117443 117443)) (N (L 11416121877 200035 8315216164049956 11416121877) (L 8468057615 45111324 8468057615 8468057615) (L 31864494789 34139077686 31864494789 31864494789) (L 29152811 16799551514734 29152811 29152811))) (N (N (L 68101 31779433 12253578421260 68101) (L 7821947101064334 27431596108 14318905097276 7821947101064334) (L 49638037 7471889933956126 49638037 49638037) (L 8600133718083732 16383591111688 8600133718083732 8600133718083732)) (N (L 7048439728771716 206101 8316450161850382 7048439728771716) (L 5513169417 12388864649232 5513169417 5513169417) (L 16013853 8952246255009832 16013853 16013853) (L 128667 55394366 128667 128667)) (N (L 6581132813 201023 22858988586 6581132813) (L 14645748269 8949357889481752 14645748269 14645748269) (L 11964549641 6556824327711796 11964549641 11964549641) (L 27576901 16246162642992 27576901 27576901)) (N (L 14592727393412 205711 8316453114640420 14592727393412) (L 16378903745678 14592978742300 16378903745678 16378903745678) (L 10892381711 30113579066 10892381711 10892381711) (L 31871310509 6624850704607240 31871310509 31871310509))) (N (N (L 43326085 13378460767533116 8314800625960972 43326085) (L 20003 66684542 8390123615475772 20003) (L 48064167 8952244912832542 48064167 48064167) (L 108231 15346760698894 108231 108231)) (N (L 72205 217375 6203739358644244 72205) (L 44387977 27686640656 44387977 44387977) (L 17062190623 25009615916 17062190623 17062190623) (L 30122813644 14526159292452 30122813644 30122813644)) (N (L 28089589389 211277 23932730418 28089589389) (L 25413638821 7895888303269912 25413638821 25413638821) (L 31327621769 8950873476077620 31327621769 31327621769) (L 64342693 15971287879740 64342693 64342693)) (N (L 78361 215421 6909078489036838 78361) (L 46489257 17482160576540 46489257 46489257) (L 10892384841 17481623728200 10892384841 10892384841) (L 34288293583 7329637663262728 34288293583 34288293583))) (N (N (L 43851399 199939 8315625259687948 43851399) (L 23264053893 6414432739015696 23264053893 23264053893) (L 86681 7190003980462120 86681 86681) (L 25473561 28361959444 25473561 25473561)) (N (L 14038137640068 199979 8315626333429780 14038137640068) (L 5370334616419582986 7469964983286808 5370334616419582986 5370334616419582986) (L 5840189336398889988 8952246791880748 5840189336398889988 5840189336398889988) (L 15491736379552 28363488294 15491736379552 15491736379552)) (N (L 7330463521249416 210263 32791128126 7330463521249416) (L 6589011495 17475986537500 6589011495 6589011495) (L 14649955909 12806281786422 14649955909 14649955909) (L 8671741968485542 32804497470 8671741968485542 8671741968485542)) (N (L 29167530633 28505319452 8315766725174314 29167530633) (L 25146780339 7470652983365662 25146780339 25146780339) (L 30253882057 15421648453716 30253882057 30253882057) (L 65924851 8174887233413128 65924851 65924851)))) (N (N (N (L 83589 32943220916 11015017211916 83589) (L 9998691925767180 47793718 16241447173168 9998691925767180) (L 10840916898629652 8948808938970142 10840916898629652 10840916898629652) (L 6128138514200037396 14523736024072 6128138514200037396 6128138514200037396)) (N (L 27017941639 197903 16789064443918 27017941639) (L 24607806119 8948669620967440 24607806119 24607806119) (L 8809037429298330 13766475419688 8809037429298330 8809037429298330) (L 113363 16797521733652 113363 113363)) (N (L 23529856651 214327 16239850215460 23529856651) (L 6588487181 7893276963134488 6588487181 6588487181) (L 54366919 27426068526 54366919 54366919) (L 118467 14527771484202 118467 118467)) (N (L 4974933052512019460 201065 12116655890468 4974933052512019460) (L 23802500775 45636636 23802500775 23802500775) (L 31864494733 13768891338810 31864494733 31864494733) (L 65919723 6202088480577544 65919723 65919723))) (N (N (L 18092549 63035 14315162738700 18092549) (L 15277104901262 55674452 7331843665856572 15277104901262) (L 64318101 8949633572697118 64318101 64318101) (L 61017 15346491738124 61017 61017)) (N (L 11279883 217369 11428946791444 11279883) (L 14103629321 12526303603728 14103629321 14103629321) (L 25416264365 7259960945171500 25416264365 25416264365) (L 25475661 31733923948 25475661 25475661)) (N (L 10884489743 222127 16378094476330 10884489743) (L 14641547789 8949632767390744 14641547789 14641547789) (L 5911824443228325896 7894105354957876 5911824443228325896 5911824443228325896) (L 28625445 14525089216562 28625445 28625445)) (N (L 14430743 207221 8319476771639332 14430743) (L 6589012521 17479207775260 6589012521 6589012521) (L 6020685853485732878 34140126266 6020685853485732878 6020685853485732878) (L 16317982808236 11428943645704 16317982808236 16317982808236))) (N (N (L 51726981 34291445487 8174200575511564 51726981) (L 85667 6554757911556112 8601235755161704 85667) (L 64843431 23129511976 64843431 64843431) (L 126687 14523737596942 126687 126687)) (N (L 10346576397 199973 8314801699702804 10346576397) (L 23800924809 15412521648144 23800924809 23800924809) (L 96929 26888671276 96929 96929) (L 48671 16246159497252 48671 48671)) (N (L 28093784719 221517 25274907708 28093784719) (L 31856089741 15413595389976 31856089741 31856089741) (L 8177095005538440 8951010915032116 8177095005538440 8177095005538440) (L 29151847 16243057802812 29151847 29151847)) (N (L 9857674860046344 13770105589776 8386822127777830 9857674860046344) (L 46488209 55617564 46488209 46488209) (L 10892382737 28507678796 10892382737 10892382737) (L 34288279215 6203875186985992 34288279215 34288279215))) (N (N (L 6977933276680327 205711 6909074999375884 6977933276680327) (L 24338844293 8947707548285968 24338844293 24338844293) (L 8471737899 12392085874728 8471737899 8471737899) (L 59093717 14522128550932 59093717 59093717)) (N (L 14041896524420 208171 12939142133780 14041896524420) (L 5372024291182003210 8947708622027800 5372024291182003210 5372024291182003210) (L 27567426181 6556686083450926 27567426181 27567426181) (L 58981 15971282112550 58981 58981)) (N (L 13380115 210267 5992772710976548 13380115) (L 8468586023 14591099686940 8468586023 8468586023) (L 14649952781 27428165686 14649952781 14649952781) (L 12674634408839208 16246167885892 12674634408839208 12674634408839208)) (N (L 79387 12391424747550 8175716430542890 79387) (L 6556824359486610 8948396622106654 6556824359486610 6556824359486610) (L 15421268400328 34150087776 15421268400328 15421268400328) (L 125557 6909074462504968 125557 125557))))) (N (N (N (N (L 9733 16271067733 8597924335351816 9733) (L 15482395 51207214 8601227433662506 15482395) (L 92725 7189452882466846 92725 92725) (L 108115 15343537888264 108115 108115)) (N (L 3359904261 222127 8597924872222732 3359904261) (L 8034429471640226 7470651104317456 8034429471640226 8034429471640226) (L 5660817756472759322 24471694376 5660817756472759322 5660817756472759322) (L 56988313 14525081352212 56988313 56988313)) (N (L 10615537167 207153 8598475701782548 10615537167) (L 31590275755 7470652178059288 31590275755 31590275755) (L 30789700229 6556823522405422 30789700229 30789700229) (L 58987 16385209588774 58987 58987)) (N (L 47001235 207763 8174203796737060 47001235) (L 14911036943 12392604915740 14911036943 14911036943) (L 5984586549879670796 7895892329801782 5984586549879670796 5984586549879670796) (L 16042568028328 16248990390376 16042568028328 16042568028328))) (N (N (L 99975 33353271 7328538688497676 99975) (L 10069198377858070 51213370 7331292567861298 10069198377858070) (L 47539861 12390743697438 47539861 47539861) (L 29718055573 14526151952392 29718055573 29718055573)) (N (L 27017945737 215313 6626363338413070 27017945737) (L 6415535501558918 7259957187075088 6415535501558918 6415535501558918) (L 16021045 14178792283176 16021045 16021045) (L 128735 28364587050 128735 128735)) (N (L 7258857692533894 215355 12941583743014 7258857692533894) (L 8199099917 12389938391064 8199099917 8199099917) (L 102985 28499814446 102985 102985) (L 124611 16385210637354 124611 124611)) (N (L 28628560517 200045 8175028430464036 28628560517) (L 32124526223 15417347172380 32124526223 32124526223) (L 8318658068976836 8950874281383994 8318658068976836 8318658068976836) (L 62772907 11014210853896 62772907 62772907))) (N (N (L 18098693 65922747 5851894561392652 18098693) (L 59064991 30107562080 8177093236006972 59064991) (L 8597930391455892 14040011151390 8597930391455892 8597930391455892) (L 60951 15972885909516 60951 60951)) (N (L 53287563 215325 21513665556 53287563) (L 23800925861 12801181512720 23800925861 23800925861) (L 17062196791 12392622745644 17062196791 17062196791) (L 24422941 15348108648484 24422941 24422941)) (N (L 9575649051678728 206149 13492681738288 9575649051678728) (L 31856089771 7473126079240216 31856089771 31856089771) (L 28104298121 7472854959427636 28104298121 28104298121) (L 64344805 15971285258290 64344805 64344805)) (N (L 40185479 215971 6626778876502054 40185479) (L 20897309677608 24995984412 20897309677608 20897309677608) (L 32132402831 27701320776 32132402831 32132402831) (L 17074804303 14315161690120 17074804303 17074804303))) (N (N (L 10231303 17557085609182 8315212942824460 10231303) (L 13569905189 11564209944592 13569905189 13569905189) (L 48065177 7259960408300584 48065177 48065177) (L 8670640303869078 15971275821070 8670640303869078 8670640303869078)) (N (L 23257750155 197927 6626364143719444 23257750155) (L 46486153 12527360030744 46486153 46486153) (L 36419 27693980716 36419 36419) (L 115297 14522670142502 115297 115297)) (N (L 23798817421 203089 16380510395452 23798817421) (L 6626779844921484 11566088993820 6626779844921484 6626779844921484) (L 20748875 15417353486388 20748875 20748875) (L 61198023 16797532219452 61198023 61198023)) (N (L 42283671 12528862129176 8600952018882598 42283671) (L 15450532403 61468 15450532403 15450532403) (L 11827525788405776 34144844876 11827525788405776 11827525788405776) (L 17486885526702 6204150064894984 17486885526702 17486885526702)))) (N (N (N (L 9739 6705586425683814452 8317823746088968 9739) (L 49100435 14594748753972 12942900230192 49100435) (L 7126927893 11840987879454 7126927893 7126927893) (L 109267 14521856968712 109267 109267)) (N (L 9808654857 208137 8601223407130636 9808654857) (L 85543 6133919832889360 85543 85543) (L 25416259227 7471891276133416 25416259227 25416259227) (L 63069 15971277393940 63069 63069)) (N (L 27821153931 202035 12116681580580 27821153931) (L 8245948290520738 8948395816800280 8245948290520738 8245948290520738) (L 8036082504795268 7260785847333934 8036082504795268 8036082504795268) (L 118501 15348110221354 118501 118501)) (N (L 3898878483 220075 6274522567693348 3898878483) (L 8468059663 14041878648860 8468059663 8468059663) (L 31863445189 15417621921846 31863445189 31863445189) (L 120427 16386969361516 120427 120427))) (N (N (L 83603 64868023 11428944694284 83603) (L 21650814607 15420057501768 8598479728314418 21650814607) (L 32930883237 24469072926 32930883237 32930883237) (L 7755433910044820 15972884860936 7755433910044820 7755433910044820)) (N (L 7048438653193348 198933 6909075267811342 7048438653193348) (L 8104935922943110 8948807059921936 8104935922943110 8104935922943110) (L 8201198109 8951421621282856 8201198109 8201198109) (L 108187 25274918460 108187 108187)) (N (L 7259959083209862 205117 12117486886954 7259959083209862) (L 6588484109 7893826718952472 6588484109 6588484109) (L 14112034313 8952247060316206 14112034313 14112034313) (L 117349 15349722413104 117349 117349)) (N (L 14588969297028 197999 6909078220601380 14588969297028) (L 32123997839 12806265531420 32123997839 32123997839) (L 8318657665534092 7895892866672698 8318657665534092 8318657665534092) (L 14657821229 9776435567624 14657821229 14657821229))) (N (N (L 43324037 59965 6625950753114124 43324037) (L 59064977 17484863044704 8319479992864828 59064977) (L 10915272581735446 14589766969374 10915272581735446 10915272581735446) (L 111303 14521858541582 111303 111303)) (N (L 44906123 210207 16789066016788 44906123) (L 46486183 13763254194192 46486183 46486183) (L 8470158879 7260785578898476 8470158879 8470158879) (L 59095765 15349719267364 59095765 59095765)) (N (L 19499129481 213321 16378899782704 19499129481) (L 25412589197 8950869717981208 25412589197 25412589197) (L 31325522569 7895342305548340 31325522569 31325522569) (L 62245573 28369255484 62245573 62245573)) (N (L 41758343 201607 8597103728156710 41758343) (L 20897309151248 15420568410140 20897309151248 20897309151248) (L 8389164252630158 15420037840968 8389164252630158 8389164252630158) (L 12885122300288046 5851894024521736 12885122300288046 12885122300288046))) (N (N (L 39654023 62049 12113434664972 39654023) (L 5263726380768838660 17474107488272 5263726380768838660 5263726380768838660) (L 92841 8948810281147432 92841 92841) (L 31765077 16383592684558 31765077 31765077)) (N (L 27560059533 207143 6626776460582932 27560059533) (L 7931189803 5921852599843864 7931189803 7931189803) (L 100933 8951422158153772 100933 100933) (L 15491736383696 15348377609254 15491736383696 15491736383696)) (N (L 28093784713 217429 31180509246 28093784713) (L 8316454338906252 15414394371100 8316454338906252 8316454338906252) (L 54367883 17478939373620 54367883 54367883) (L 62770855 31733897278 62770855 62770855)) (N (L 40184457 42807320 8174891796815914 40184457) (L 5516420680164066322 6415121812836382 5516420680164066322 5516420680164066322) (L 30253883081 54063182 30253883081 30253883081) (L 64875251 6626774849970184 64875251 64875251)))) (N (N (N (L 69253 32946890932 8601222870259720 69253) (L 9996488740972556 15417633194038 8316454725253168 9996488740972556) (L 15719492133 7893277768440862 15719492133 15719492133) (L 109141 14522662278152 109141 109141)) (N (L 4758337233298133510 204045 12940773718030 4758337233298133510) (L 5299825134215644166 7893138450438160 5299825134215644166 5299825134215644166) (L 17205151229098 8949634914874408 17205151229098 17205151229098) (L 63003 16383594257428 63003 63003)) (N (L 23529857679 220469 13491071125540 23529857679) (L 88621 11840182573080 88621 88621) (L 20746823 8949635720180782 20746823 20746823) (L 117411 28364536874 117411 117411)) (N (L 11422413333 202083 8596691142857764 11422413333) (L 14914706983 23116929052 14914706983 14914706983) (L 28105345677 17479207809078 28105345677 28105345677) (L 32298539 11013942417416 32298539 32298539))) (N (N (L 3412485 13237654830239832 12940773193740 3412485) (L 15277240431766 17482178690124 15968178830396 15277240431766) (L 64322229 7894102402167838 64322229 64322229) (L 45651 16795907975176 45651 45651)) (N (L 71179 211225 8386818906552334 71179) (L 14103629349 8949219376785424 14103629349 14103629349) (L 11122461266434076 44101672 11122461266434076 11122461266434076) (L 8811378329097370 28371402820 8811378329097370 8811378329097370)) (N (L 10876100109 203071 13491876431914 10876100109) (L 14642600461 7049676660438040 14642600461 14642600461) (L 14112033289 7893830477048884 14112033289 14112033289) (L 27576869 16247773255728 27576869 27576869)) (N (L 14592728181380 209263 8386821859342372 14592728181380) (L 16378903743630 15417615608860 16378903743630 16378903743630) (L 14919441935 15418158792762 14919441935 14919441935) (L 31869737645 7328538151626760 31869737645 31869737645))) (N (N (L 51714693 130687 8596275604768780 51714693) (L 22051 34134097016 8601229849581628 22051) (L 48064151 41480222 48064151 48064151) (L 126675 14522663851022 126675 126675)) (N (L 6047408653 218399 6274108103346196 6047408653) (L 61166247 28491950096 61166247 61166247) (L 11197297449266222 12804939609132 11197297449266222 11197297449266222) (L 49759 14527769911332 49759 49759)) (N (L 21647138441 212301 15966851354674 21647138441) (L 23801973389 28494047256 23801973389 23801973389) (L 31329718921 7895479744502836 31329718921 31329718921) (L 60132005 15972898492476 60132005 60132005)) (N (L 19244814706696 219517 7331290957248550 19244814706696) (L 23802499729 54041628 23802499729 23802499729) (L 13040393805 27702369356 13040393805 13040393805) (L 34288293551 8174062599686152 34288293551 34288293551))) (N (N (L 52240007 201607 8597100238495756 52240007) (L 30781297317 6555170228419600 30781297317 30781297317) (L 24474898584 7471478959269928 24474898584 24474898584) (L 31765065 29972572180 31765065 31765065)) (N (L 7189451020506244 203051 8597101312237588 7189451020506244) (L 5372024291182269986 7892177451498520 5372024291182269986 5372024291182269986) (L 5840189336935760900 45150252 5840189336935760900 5840189336935760900) (L 15491735330976 29974101030 15491735330976 15491735330976)) (N (L 7330465535302792 213335 16793901000772 7330465535302792) (L 8468586027 11979749609500 8468586027 8468586027) (L 14651005509 8949636793922614 14651005509 14651005509) (L 119401 32807643198 119401 119401)) (N (L 56967833 30107549724 12942094923818 56967833) (L 25146254995 7892865451577374 25146254995 25146254995) (L 28105347729 55636052 28105347729 28105347729) (L 64874163 8315624722817032 64874163 64874163)))) (N (N (N (L 99973 126583 5780426305054732 99973) (L 5119330265992800268 47744566 8317004481071152 5119330265992800268) (L 10844766129644564 6415946446563358 10844766129644564 10844766129644564) (L 6128983214411523092 15348369744904 6128983214411523092 6128983214411523092)) (N (L 20573393541 200975 6625951021549582 20573393541) (L 31050257063 6345163505949712 31050257063 31050257063) (L 17205014647962 7473128226723880 17205014647962 17205014647962) (L 113355 28363014180 113355 113355)) (N (L 23529856647 219447 16789606033444 23529856647) (L 14642600491 23393754136 14642600491 14642600491) (L 60658375 8950872670771246 60658375 60658375) (L 118435 15971283161130 118435 118435)) (N (L 4974933053048890372 202089 8174890991509540 4974933053048890372) (L 23802500751 23385365532 23802500751 23802500751) (L 31867640517 8950599403475002 31867640517 31867640517) (L 62248651 6624300948789256 62248651 62248651))) (N (N (L 5511685 33355323 15964430192652 5511685) (L 21650813585 17483252431956 8176268602279996 21650813585) (L 25414683285 26885001246 25414683285 25414683285) (L 45591 15346760174604 45591 45591)) (N (L 19682827 218393 11703824700436 19682827) (L 6587435529 8949356815739920 6587435529 6587435529) (L 49638061 23398997036 49638061 49638061) (L 49757 32791128159 49757 49757)) (N (L 6581131785 198981 16790411339818 6581131785) (L 14645746189 7472851201331224 14645746189 14645746189) (L 5912387943877872648 25011713076 5912387943877872648 5912387943877872648) (L 30722629 28366634034 30722629 30722629)) (N (L 14433815 203659 8389845516341284 14433815) (L 6589012497 14043757704220 6589012497 6589012497) (L 6020685853485730830 17479744679994 6020685853485730830 6020685853485730830) (L 31871047852 11703821554696 31871047852 31871047852))) (N (N (L 6907426824589445 17557085609182 6204150601765900 6907426824589445) (L 87715 7469551592681488 87715 87715) (L 33199842983 6415535471877160 33199842983 33199842983) (L 114327 14525079779342 114327 114327)) (N (L 4829408839209325572 202021 8596276678510612 4829408839209325572) (L 31319216805 37810192 31319216805 31319216805) (L 49636001 13767012290604 49636001 49636001) (L 115423 16247770109988 115423 115423)) (N (L 28097979023 210255 13494292351036 28097979023) (L 25412586125 8952244107526168 25412586125 25412586125) (L 8177644761352328 7895892061366324 8177644761352328 8177644761352328) (L 27577895 16247776401468 27577895 27577895)) (N (L 19253271211016 15419373043728 8597928361883686 19253271211016) (L 46486161 28485658652 46486161 46486161) (L 13040393745 14595940984908 13040393745 13040393745) (L 17486886587598 6626087655197704 17486886587598 17486886587598))) (N (N (L 70153 206083 7331287467587596 70153) (L 30783396517 6133644954980368 30783396517 30783396517) (L 8202774059 8949222598010920 8202774059 8202774059) (L 56994505 15346762271764 56994505 56994505)) (N (L 73231 216365 7331288541329428 73231) (L 25144679083 6133646028722200 25144679083 25144679083) (L 30791799493 7471479764576302 30791799493 30791799493) (L 51779 15972892725286 51779 51779)) (N (L 4938833749578622995 212315 6203878945082404 4938833749578622995) (L 6589009423 15415736553500 6589009423 6589009423) (L 5984586550283113540 14043232376886 5984586550283113540 5984586550283113540) (L 12673603213496360 16247778498628 12673603213496360 12673603213496360)) (N (L 8141339 15415081746462 8316453919946794 8141339) (L 8527424343074466 6345027946043422 8527424343074466 8527424343074466) (L 14390073069712 17484844953696 14390073069712 14390073069712) (L 30729781 7331286930716680 30729781 30729781))))) (N (N (N (N (L 34309 16271059509 14311925775368 34309) (L 41760403 13770115026996 6626917657633840 41760403) (L 8201201189 7259821627168798 8201201189 8201201189) (L 43603 14519709476872 43603 43603)) (N (L 5509489161 216327 16236615334924 5509489161) (L 8033879178167428 22586347536 8033879178167428 8033879178167428) (L 25416263339 12529524829224 25416263339 25416263339) (L 15422343712920 28358769684 15422343712920 15422343712920)) (N (L 4866635141830415366 208177 8600949602963476 4866635141830415366) (L 25144678027 7892864646271000 25144678027 25144678027) (L 30791797381 7260510969424942 30791797381 30791797381) (L 54851 16795915839526 54851 54851)) (N (L 47003283 211297 8385310030842916 47003283) (L 8468059687 12530044393500 8468059687 8468059687) (L 5984586550283110412 28501911606 5984586550283110412 5984586550283110412) (L 16042568028328 16248993536104 16042568028328 16042568028328))) (N (N (L 75403 66973427 8313701114325004 75403) (L 10069198377858062 25007288378 8316454993688626 10069198377858062) (L 64318131 8949221255833630 64318131 64318131) (L 32941386389 14527762571272 32941386389 32941386389)) (N (L 27022140041 216337 6626775655276558 27022140041) (L 8104935923207842 7893275889392656 8104935923207842 8104935923207842) (L 8202770973 8951009304419368 8202770973 8202770973) (L 114331 29976772656 114331 114331)) (N (L 7259957204161670 219451 22322117670 7259957204161670) (L 14645746219 8949220450527256 14645746219 14645746219) (L 10890808901 14591914453038 10890808901 10890808901) (L 124579 16795916888106 124579 124579)) (N (L 28635902613 203117 8315765919867940 28635902613) (L 23533014671 47212572 23533014671 23533014671) (L 7754883078391948 7895480549809210 7754883078391948 7754883078391948) (L 65918635 5991119685426184 65918635 65918635))) (N (N (L 18106885 65918651 5992632050796556 18106885) (L 42283665 30096277571 8317830725410876 42283665) (L 93751 14177450105886 93751 93751) (L 6165082517612825622 16247763818508 6165082517612825622 6165082517612825622)) (N (L 40705675 217373 15964432289812 40705675) (L 44388005 8949631693648912 44388005 44388005) (L 8471207455 8949223134881836 8471207455 8471207455) (L 47693 14523743364132 47693 47693)) (N (L 9575653213215756 209221 14317315465264 9575653213215756) (L 25412589221 7895338547451928 25412589221 25412589221) (L 31327621829 26890768436 31327621829 31327621829) (L 61196997 16246163167282 61196997 61196997)) (N (L 48050839 219513 12116924325926 48050839) (L 10699422554935312 52465692 10699422554935312 10699422554935312) (L 8389164252632262 14183087250504 8389164252632262 8389164252632262) (L 17074789935 15964429144072 17074789935 17074789935))) (N (N (L 18619911 65145 8596687921632268 18619911) (L 5262036981152760836 12801165244432 5262036981152760836 5262036981152760836) (L 93865 7893279110618152 93865 93865) (L 111193 15972886433806 111193 111193)) (N (L 27552717451 200999 8315214016566292 27552717451) (L 61166217 15413589063704 61166217 61166217) (L 101059 14179329154092 101059 101059) (L 12391577405141072 15347303863334 12391577405141072 12391577405141072)) (N (L 28093784717 211285 16792827258940 28093784717) (L 8316454742348964 11840967949340 8316454742348964 8316454742348964) (L 28089931 8952247865622580 28089931 28089931) (L 61197991 31193878590 61197991 61197991)) (N (L 40185481 13770107686936 6274935689863210 40185481) (L 15449482771 66649116 15449482771 15449482771) (L 28105874121 28508203086 28105874121 28105874121) (L 8953285932850350 6626362533106696 8953285932850350 8953285932850350)))) (N (N (N (L 34315 32943483573 8388192490790920 34315) (L 49100427 15419382480948 6909079831214128 49100427) (L 15717393957 8948671500015646 15717393957 15717393957) (L 108227 15346490689544 108227 108227)) (N (L 4757210232804084740 198925 8595176361568270 4757210232804084740) (L 7394316839 7048713514014736 7394316839 7394316839) (L 33738290859 7894103744345128 33738290859 33738290859) (L 47643 15972888006676 47643 47643)) (N (L 21378702983 205107 12254120535076 21378702983) (L 8245123388097674 7048714587756568 8245123388097674 8245123388097674) (L 8036632260609156 7894104549651502 8036632260609156 8036632260609156) (L 120549 14523744937002 120549 120549)) (N (L 11415071251 221537 6626366291203108 11415071251) (L 14914706987 14591636559900 14914706987 14914706987) (L 27567950477 8952248134058038 27567950477 27567950477) (L 29153899 16799283079276 29153899 29153899))) (N (N (L 99987 17487962426550 11703822603276 99987) (L 21650812559 52528712 8601228507404338 21650812559) (L 32930883221 12528182651934 32930883221 32930883221) (L 8600134121530516 16246152157192 8600134121530516 8600134121530516)) (N (L 7048439726935172 202005 7331287736023054 7048439726935172) (L 86569 6556682056919056 86569 86569) (L 16017965 30108860456 16017965 16017965) (L 128715 25274924604 128715 128715)) (N (L 74257 207165 12254925841450 74257) (L 14642600485 24467500056 14642600485 14642600485) (L 14114132549 45674542 14114132549 14114132549) (L 28627557 29976722480 28627557 28627557)) (N (L 14592728181394 201071 7331290688813092 14592728181394) (L 12118160657550 14043220831260 12118160657550 12118160657550) (L 8318658068973708 28502960186 8318658068973708 8318658068973708) (L 28613165 7328125834763272 28613165 28613165))) (N (N (L 51712645 55869 11288800937996 51712645) (L 15414813339792 83576 8389848737566780 15414813339792) (L 10915271640894486 30106239006 10915271640894486 10915271640894486) (L 126681 15346492262414 126681 126681)) (N (L 53302923 213279 5851895635134484 53302923) (L 23800925833 27418204176 23800925833 23800925833) (L 17062194735 7471891813004332 17062194735 17062194735) (L 59095757 28362964004 59095757 59095757)) (N (L 21647138445 214345 16791216646192 21647138445) (L 31859235499 7895475986406424 31859235499 31859235499) (L 31329723081 27427641396 31329723081 31329723081) (L 62245541 29979868220 62245541 62245541)) (N (L 48053911 212349 8175028698899494 48053911) (L 46489261 53516316 46489261 46489261) (L 8389164117101710 52490312 8389164117101710 8389164117101710) (L 12886153764576302 6203737748031496 12886153764576302 12886153764576302))) (N (N (L 43848327 197891 6908250365648908 43848327) (L 5263726381305709572 6062589015505936 5263726381305709572 5263726381305709572) (L 92825 6415947788740648 92825 92825) (L 23374361 16385203297294 23374361 23374361)) (N (L 27560057477 208167 7330463907602452 27560057477) (L 6320051723 6555171302161432 6320051723 6320051723) (L 11428729413 30109909036 11428729413 11428729413) (L 7931769028452512 14525086070822 7931769028452512 7931769028452512)) (N (L 28097979017 218453 31717382206 28097979017) (L 8316454742345868 41434140 8316454742345868 8316454742345868) (L 8247326714725514 7049680686969910 8247326714725514 8247326714725514) (L 64868007 31999188030 64868007 64868007)) (N (L 56963733 51195928 8315629286219818 56963733) (L 5516420955041973266 6555859302240286 5516420955041973266 5516420955041973266) (L 28105872017 34145369166 28105872017 28105872017) (L 65923827 12112897794056 65923827 65923827)))) (N (N (N (L 71301 16868812368052 11014211902476 71301) (L 9998687764228108 15419383005238 8386823469955120 9998687764228108) (L 15719492117 23395327006 15719492117 15719492117) (L 15725791765 15347295998984 15725791765 15725791765)) (N (L 4758337233298133508 206093 21512092686 4758337233298133508) (L 5299825683971458054 23123220496 5299825683971458054 5299825683971458054) (L 17205151229082 7472853348814888 17205151229082 17205151229082) (L 6237280849675981850 16795911120916 6237280849675981850 6237280849675981850)) (N (L 27824824975 210231 14315704852516 27824824975) (L 6588487205 6556270813797400 6588487205 6588487205) (L 19172871 26889195566 19172871 19172871) (L 120551 29975149610 120551 120551)) (N (L 11422415381 207203 6274934884556836 11422415381) (L 14910508559 17477865592860 14910508559 14910508559) (L 31867642573 7895068232945722 31867642573 31867642573) (L 28087851 5779876012365832 28087851 28087851))) (N (N (L 5509637 128635 21511568396 5509637) (L 15277240431758 54101582 16243057785916 15277240431758) (L 47532693 25005945886 47532693 47532693) (L 48729 16797518587912 48729 48729)) (N (L 3938827 213273 8597925140658190 3938827) (L 6587436553 6556819495873552 6587436553 6587436553) (L 49641141 34135407656 49641141 49641141) (L 113245 31193907304 113245 113245)) (N (L 6581132809 205119 15965777612842 6581132809) (L 8199096845 25004373016 8199096845 8199096845) (L 14114132489 24474840116 14114132489 14114132489) (L 30726757 16385212210224 30726757 30726757)) (N (L 77335 218023 8597928093448228 77335) (L 16378768215182 47737884 16378768215182 16378768215182) (L 6020685853485732934 8952248670928954 6020685853485732934 6020685853485732934) (L 31871060172 8595175556261896 31871060172 31871060172))) (N (N (L 43330181 33355375 6203875723856908 43330181) (L 26147 34142485624 8601367288536124 26147) (L 64843443 34132786206 64843443 64843443) (L 108183 15347297571854 108183 108183)) (N (L 10342375949 220447 6625951826855956 10342375949) (L 31317118601 14587887921168 31317118601 31317118601) (L 11197297449262110 8949635451745324 11197297449262110 11197297449262110) (L 48719 15971281588260 48719 48719)) (N (L 23794622089 216397 16241729263666 23794622089) (L 31856089765 14588961663000 31856089765 31856089765) (L 8177645701663940 27696077876 8177645701663940 8177645701663940) (L 8601235784829092 16243057796668 8601235784829092 8601235784829092)) (N (L 9857674860046344 221565 8175715893671974 9857674860046344) (L 46489233 27680349212 46489233 46489233) (L 10892384785 14183624121420 10892384785 10892384785) (L 34288291535 8314800089090056 34288291535 34288291535))) (N (N (L 43855495 201987 8597237677450252 43855495) (L 24337795717 21244165136 24337795717 24337795717) (L 95803 7893691427481640 95803 95803) (L 23368217 14521860114452 23368217 23368217)) (N (L 14041896524426 204075 6626913899537428 14041896524426) (L 5372023466279846922 21246262296 5372023466279846922 5372023466279846922) (L 28642218693 34136456236 28642218693 28642218693) (L 52837 14526159816742 52837 52837)) (N (L 7330465535301768 214359 16798732839016 7330465535301768) (L 6589011471 12804386476060 6589011471 6589011471) (L 10891856397 26891292726 10891856397 10891856397) (L 16267907625 14527778299972 16267907625 16267907625)) (N (L 56963721 30115938332 6909079025907754 56963721) (L 32664021683 22590017566 32664021683 32664021683) (L 30253882001 34146942036 30253882001 30253882001) (L 65922739 7330599735944200 65922739 65922739)))) (N (N (N (L 71303 33354359 5991532539160588 71303) (L 9998691925764108 51211318 8319478382252080 9998691925764108) (L 10844766129637396 6556683935967262 10844766129637396 10844766129637396) (L 6128982939130169364 14525078206472 6128982939130169364 6128982939130169364)) (N (L 22720877189 206095 6626088460504078 22720877189) (L 24607805063 6415532250651664 24607805063 24607805063) (L 96829 7895340694935592 96829 96829) (L 128733 29973626916 128733 128733)) (N (L 27824823943 220471 11704633152550 27824823943) (L 8199099941 11977621527576 8199099941 8199099941) (L 52792967 7895478939196462 52792967 52792967) (L 124651 15972893773866 124651 124651)) (N (L 4974933053049678340 207209 8315628480913444 4974933053049678340) (L 32124526251 17478134029340 32124526251 32124526251) (L 29715958413 7895343110854714 29715958413 29715958413) (L 62248619 7327988395808776 62248619 62248619))) (N (N (L 9705989 66975475 16239308101644 9705989) (L 42286745 58803808 8317006091683900 42286745) (L 32932981413 13765133242398 32932981413 32932981413) (L 42567 14522663326732 42567 42567)) (N (L 37558923 220441 12116141563924 37558923) (L 14105727525 7049675586696208 14105727525 14105727525) (L 25416001708 7190004517333036 25416001708 25416001708) (L 25475613 14522132745252 25475613 25475613)) (N (L 10876099081 200005 12255731147824 10876099081) (L 5408123594653062156 7895063669542936 5408123594653062156 5408123594653062156) (L 5912387943877871624 12806013350964 5912387943877871624 5912387943877871624) (L 30722597 29977246770 30722597 30722597)) (N (L 14429703 211321 8600951750447140 14429703) (L 6589010449 14181197181980 6589010449 6589010449) (L 32132931275 7895344989902920 32132931275 32132931275) (L 16317982808236 12116138418184 16317982808236 16317982808236))) (N (N (L 69127 34291182814 6274519346467852 69127) (L 91811 20438855696 91811 91811) (L 16929599868054 6556272961281064 16929599868054 16929599868054) (L 126663 15349713500174 126663 126663)) (N (L 4830535838627795972 204069 6626089265810452 4830535838627795972) (L 44386953 34129116176 44386953 44386953) (L 90785 7473128763594796 90785 90785) (L 114383 16383598451748 114383 114383)) (N (L 21647137417 215375 14318926078012 21647137417) (L 31859235493 39907352 31859235493 31859235493) (L 8177645701663880 28501387316 8177645701663880 8177645701663880) (L 29150759 16383604743228 29150759 29150759)) (N (L 19253271209992 51191824 15965226040358 19253271209992) (L 12186746441872 58769436 12186746441872 12186746441872) (L 10891858449 30118297676 10891858449 10891858449) (L 17486886587566 7329775102217224 17486886587566 17486886587566))) (N (N (L 3359904263 207763 8175712404011020 3359904263) (L 30781295237 6555857423192080 30781295237 30781295237) (L 8471209515 6556822717099048 8471209515 8471209515) (L 56994457 14522665423892 56994457 56994457)) (N (L 6316368399 198961 8316450967156756 6316368399) (L 23533541003 6344752262828056 23533541003 23533541003) (L 28641168005 24204830766 28641168005 28641168005) (L 54887 16246160021542 54887 54887)) (N (L 39660179 215387 6274247689784356 39660179) (L 14911036967 44060700 14911036967 14911036967) (L 5984022775292528652 8950873744513078 5984022775292528652 5984022775292528652) (L 31332864681 16383606840388 31332864681 31332864681)) (N (L 7616019 51199006 8386822664648746 7616019) (L 8527149196461202 6415396690745374 8527149196461202 8527149196461202) (L 15421268400272 66649208 15421268400272 15421268400272) (L 15733664309 8175711867140104 15733664309 15733664309))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x1a99f6a0c180ae20284b297d88d61fd65f718a830602b855e1409fe212c8606803a5f6392806202f858e1709fbe80586f63aea61f14aa61b1e2a60b472939647f65f70c180ae20284b292f88d723583551a9c80a1a99fd697d868e13a9ffa20ba609985c04e181880197dc80a12ca5f63878e223a9a02220b9ffa2438802013862197dc80a12c851600b803297d880238f862197dc80a2439ffa20ba022233a60d972c0a67cf802e1409fe212c866219a9ffa806a577243a5c91a9c80a1409fe212c86a695da58318d863a7cfa01a0298e9e1456577202a5f622386a6170a0161758502163a5567ef855e7f884b29608e223a78eaa13ca5761ffa01a8048ae20138f222bd85ea7cf91e207a90e2097a61347f878d960c80a983a0223988eba12c851600c806602980b61ff9f3e8048e3e271a5822b88af63dfa019983c4b23a98fe214580321ff46a7175855e202850218a84ea16385c27efa5568058eba1a9a01a3c88e5e17a91e243893323bd9006982e022981cfe240946a718a85027f886c27cf86a6980d1e2438a5ff47f878997dc5d615785027f8a5f618a858e1709fbe955a0163ae852647390ea479a5fb1a985ea7cf8f221b0a01997dc80a175855e1409fe212c858e1709fbe955a0163ae852647390ea47986a67cf80a61458e9e8068f2218e85e91a9c17218d85e5140c6a614065f3473a5ef4e691e597ac02a00b855238b861d979c2f61f465e305c85f63c68f223dca019977d0b226a50f743d921d976c42605c864a25a85e69719251975c9ce02d8eaa28665d330a8c2e804a5cf27380b63aa8a1d972cf3e188516743f9165971d39647865b73cf8f7596bc5261f5911f473939a4854b5f00f861d2d4cb5e34e8b511a9c4b21ab86a61aa86828069ffa7cf9fd696ba5b68048eaa44785b2144511f96da0123aa86ae80686a67fe86aa7cf86827f5a5ae3c8862a202886e7da911e2119fed970d30a44b511f01e8426273817212a88fa0bd85f247890e2447915a070833a2b88c2a28865b71aa9f3e1a09fd605c86ae8068f2212a86a67fe862a39c8af6020a5b69709fee23e85f247890e244781c210990a27da888680865c302089c6215885a7daa0221098c2e07089ea96fd12696ed37a4a065b71aa9f3e1aba01a1a99ffa1a09fd696b84b216c85123a9a5b3428a02196bc1723c884aa18a84b200c806602d84f602ba0127da89c639c8af610981c2447912643890f2478928217c89ea23b88fa30b9fee808a5a73f88801140c5b212ca59e804a5a601980a602b9f3e7da8502142880a21188722189fee8089ffa12b82f63f58c2e109833a45690e248487de96ac8f2803450302b9f6a0299f3e019803200b89c612c8e1e3888e5a3a48e9e3a98502805a01a8088af630b89ea49e928243890f247291e24c8912696a9fd612a8f2205c865217c81c223b842625f9ff996ac61e1b8873e1ce87368079f5e7ef8f1e3ad80ca1298e1614c8fd622387fe7fb65a716c84b2141850e21c88623a7a0227fea5a3428a019967c4b202d8eaa143659b4d3a5974de91b9964ce7602184dd963cf520678621962c90e7fe65873a98fe22008032145658305ca57e43891ca4788526179888e1f188ee1fd9fed95fd11e49e81c20cb89e995ecf4a18765773968e9e8068f2217aa5733d891e24e5934595bc7f61fe80323888515548df3e1dc9f5e0b982665484f833668cf63774f7b3de8e1e3e0656b12a80ca1c48529959d3b246642573a38f01094c25200f8255958d8aa56e82026f6502f3f8885a40b5bab7e99ffa2099f696e2db8a6ea959e2e995a56e2d5966e08bae6e25fdf559901656b5bab2ef8bb66ea5fd3559964a0449a917f2c0c63ae85297d6d96a40099557d4c19e35a5f4f7d49f4e7f486ee7d65f4f1c086ea7d35f537f79f521c69fc9957c1923cf8625956ceda3cc8fcd3c5cf1661e52a34db92a1955dfbe7f886e67f5655336e8d022fc8ddd3c5d7ee3bb98a93c4cf163868f11953cdba3068cf63325fab15c85627ea654b36e8bd22b48b91941cdbe941654706186860784a971d4a5412a0ca962a08cc9950cf4a3f0508f3d3861d3f9ccca35a8fe63959082417508b423908a395653f10480612b0ceba14b4ab72b08c9a2ad653b2738c523a88a2194dcf463d08d6994cd3a24b4652f3628c3694ac42e949d2d6948d38a462651f35f842e373a51b46193a24c465172b28afd88ae22a16ca289944e05616ca061943cd0236e8bda9408d3a376650b36f8a362b48bce2e4650728d8b99940ca3693fcdba2f68b9193ed08643064f736e8be63678dd993cc8e65fc64ef4218fee2004fcb3d286253f1cfca38b8fc593ac3ba939d19a4ec916924ac4062518901066c91a0668621249c92a3598925938c7ba1eb850e00b861d937c3921038475936c75a15664d73a28f01934c41611a64cf1f18899344cc0e31b8d1230e64cb0de8449062c1820628d69931ce4638780ae14564c312a871e23d85e992fc3061ff64bb12884d5) (packedGroup 6 0x808517f4e59211442d10a45f66073578b55969d21a4de91e9961ce164d193964c847e31f89211960c0ea332657f2738a2195ccec23c253733b08f0540bd2864d993711f8d39649446a721887ca80884f243fa01239e902e3a7a01a9319f3e2d48af665f868e7f586a61f864c712c80a61ae85051f8cf2212a81722bd87e140bc7ca80890fe8048e7a27184b214285121a386ba1af806602b9fd61a99f3e8069f6a12a81723c88af630b85ee27a91e24e592791f2c4b23a987ca40b9ffa21f868e14258c703985515d1c792448912f4e6920143cc54a153803e38b862540bc7ca23586923a9869612c902e7cfa01a13c80b613d80ae8048b527da8af61099745235cea612c88d51f2cea612c87ca235c87214247cb3a9850212c87ca23586d6029902f21c8511235dfd61f2a01a3c886a612a887e1ae90fe7cfa01205c8af639c87e395c85ed1f2dfd63a984b21af9ffa1f288ee23e9fee216a5a600c85111f2c8721f246a77f585027f8a5561bb86a60399f5d1f2c6c27cf86be7fe9fd612a8ea613c84b2144802a02b9f6a97686a77f585027f884b21b8a5561bc85523b6a01d13cc4b2202912e13c88ee1f287e218a88d6144803240ba0221a9a5a61a586be7fb9fd623e9ff940bc80a1f284b2235851202b9f6a0299f3e01987e218a90fe80489c644b850239e882e7fe868e1afa6227f5a01a40b81722bd85ee971a57d235c7e218a87ca44b84f23a788d67f590f27cf86ba9959ff943cc7e218a87ca3a788d67f585028068ea6808902e13f8e5a386880a43fa012271912e12c808205c8af63d893464d390e243c91e24a085ee27a86e29558c2a30b85527da80420d947e31f2880a1409fe212c850a1418e9e029a01a63187e14d5c4b296147cb4d5912e13c88ee20284b21f28ea614580329699fee9319fd695bc8fe80364c712c912e13c88ee2028ea614580a67cf80b600b85027f886223cfa01a19aa5811f2e0221f2a56e7fb47cb170a016398858e7ef8eba4d5855e44b84f2202850212c87ca1f188227da80ae1458e9e3aaa01a80489c69319fd69558f221498e16473939a4c964c7202a4c602b912e13c88ee12c8622061a63698e656f4d5912e13c88ee20288ce12ca56d4d5c55e44b84f223b880a14084b218a93567f5a64e7fb858e1709fbe955a0163aea6567fe86ba1af9f3e80681723c88e5e98185ee22391e21fe90e23f8933280890063bd665723da00d993d3567f5862a44b84f21f188fa7fe86ba1af9f3e80681723c8a6077f5855e140858e1709fbe955a0163ae852697c85ed4d5d12e13c868e2529ff9441d1064d565cb4e591c944bc4a67ef858e12a9fd620284b244b88d63a78696142512f12b9fee12a9fd612c862a9728505235c6a61f888d680844f320285027f884b213c912e18a850a1418e9e029a01a631c66a7cf512f20284f212c912e3a7850a14486be02b9ffa7da882e204a0229819fed44bc4f21a9a0221f888d67f5902e8068e6e20290fe804912e7cf86ba548d0a27fe512f05c8af695c85f143fc4b202d8eaa14447e3806880a12ca59e141a01202987e140bc6a6808a01a20285027f884b23c68f1e3c8a01e7f588d69678506804802e029861e7cf8b521d58af654848d7806880a1409fe212c868e1a49ffa7cf881620b9fee7da80ae0c185123888e923aaa4be200a0168048b5222985fa2bd9fbe235a00d1a9e01a20285027f884b23a9850a144803200e806602980b602b9f3e8048b527da8af61a98f1a3c78f228079fd61a39ffa2049fee3f8a5a61ff8e5617e88a63b0a00e7efa016235c5721bd98c51a9e01a39c8af62718ea63d8934e4d490f243f928244b89ea30a832e07081727f5868e7fe881240b9fed13cc8d61a99fee13ca64d994cae24d18f61993c5027f885c2805858e7ef8eba157a64e9868525993c58e7efa64b224a00d991cc5240d66432b88f6d960e582804663f43c91d198ec4b21458eaa8048e9e960e01a1f8df3e2d48af667044f320285027f884b218a84f29609fd513cc62a170a0161639fbe3ae88d61a99fee157880a12c87e280784f21458e5a3a78eaa3a9a01a804a0223c789c63f58e164c990e780390ea22491ce14944f318a85027f880a613c9f3e19aa01a3d6cf3e3dc47e3202a63618a858e7ef88d61a99fee15784b23d2861e1d59f5e80380ca224852247291ce43890ea49e933243992164c987e2145806602980b602b9f3e8049f6a05b89c60bd80251f8c5c2805858e7ef8eba1a99fee1578e5a3a78eaa3a9a01a804a0222718fd63bd8e161f8900e3d6800a27a663718a85027f884b200b81861459f3e3a7866a80666333d88ae22bda53a80448d7235a00d97dc9d203a8b8a3b58a45235c5027f886f61639fbd1a9c80a12c86a67da80ae97d851638888d692f662f18e8666962e58a7f548d70c1880a23565fb3c885e997dc55e1409fe218aa5f67f5858e955a60297e662b3dba6273cd8f3a35a65fb18a850297e9fe1988dfd67f886ea80365f7)) (q (packedGroup 6 0x3988067d78e3e1bba6850c3c6e238b8eda189a01e1bc9fd503adfe27ef80ea1bda00d03adfbe7f884be0069fa61289c4e714830e4e591b24569ffa210a5766ea84d60198002001808e021807e8049f6a7cf89ce0c183560d983de0f083d6312a58a3888fee3fa818a332806228f80ea2868b1e35a891211c8421962c30612f801a7e984a292f880222388ee24385227f591ce97b85e56eac8420069fa639fa0223f89ba995dc4be0069fa618a865a18b865e7cf9fd6806818695d5bab3969025456c01a7e984a224f8656498a022213a58a8068e7613484d66ea80660238306456a011962c4be3f8a60e213801a7e984a27139c523a597fa13384d66ea8e8239aa4be804a01622b89ce02c8c522a08a1d5fece960069fa6019808e021807e8049f6a7cf89ce314a659498c4a239f882a134430f7ef9fe2498830e210884e9889ff9548c16e09981b9498d26247891ca12f801a7e984a2223a67e1488eb237f8ebe8038012032a01e7d7952217b9fd63d28756064862623b89aa42a8fbd548c4be0069fa618a865a195862e7cf9ffa7f581862438756185430f7ef9fe212f801a7e9830e1fd87fe3f8a022962801a7e988ee12895227f5890e4269ff9548d1e247285ea1798dfe0048529288c8ee0069fa6128a5fa7f5890e548430f4789fbe7f884be0069fa6128804e00c805e0bc830e0c283067da8086990a6961fe8e2238f8fee3f8a02239f883213691be4d991629a697fa1888a227fe869e9a24a23968801a7e988320219c4e71486a27cf84260ce8c2a30ba0122c68a215fec01a7e98086128883239f84da46f936645891e24729fd617a85ee00481721489f3e5fea69e7fe86ce99889560ce669f1b1a68b425a0195fedc5280388f62619ffa9a297f99a6c01a7e9862a18b86227f566970069fa69a5a58b195862e962669723b801a7e99f6a02184a217a9fd62439baa9a4e68e13366430069fa60c19f6a02191e24729fbe7f884a237c8dfe149852a00480ca7d7a64223ba6827f5890e7fe9baa19584da9a3d1b64e692021e26683128862e17966430c19f6a0c2830e0139fe212f87fa3888fee3fa8fe2808a682990a0199a2c9b611a66833c68f229a0a6871899fd5990c01a7e988320069fa602184a237c84da46e937a4498f1a714a6427f5862e179a00e23d89862629ffa26d90be11a984d990c01a7e9808618886a218a869e7cf9ffa109a64207066833c88f1e7f58756807667f0069fa6128888e2299fbe1588525983c84e22a830a1ff655733e8cc94cec0b2456cc520d950eb03c85551a9c0b294e401b1a9858e006401f17b801e38550e73bd9206438d37a4ce45033cc8f7113cc41e1068061006c6a6157915a43a9fd67ef850295585c28058eba006a67e43891fe1e29fe1006c4f20068846439915a1a985c280588ce662a60e419a02195bc4aa23da5d9439d0ea7f58f2280686be1b09f3e7fe86a6139801a21190ea140a5567f584aa13ca00e23da5da7da88e60c18355006dfbe1a985c28058eba43a85029559fd612a855e7fb801a43991e5006dfbe1a985c28058eba43a85029559fd6456855e13ca56e12a85ea1798e0a004801a14a911e1f7667f12a91ca478852a00485ed448d39a448667b47aa63e95a66773c9a01d99cce3e3ef50df4378025992c74e039861e38b855998bc2661e165d31c1878996ac41a24b50eb97488627fe90ea211a5a9974d15a13c998643a868e1a59ffa806a5d296ae5aa7fb661f0b9826655865d323b86a612c88ce42887fa3f8a02143ad0ea7fb8846987a5d243a9fee21184f298b85fa69e662f43a9fee211915a13c9985987d0ea7fb86a6170a0161639fbe3ae84a6456855e1409fe298b9f5e03286fa98766333a78f7198bc8461a9858e7ef84f21409fe21d5a00e1bd99fd974c5027f886a61639fbe13ca01e1bf99fd43ac6a61639fbe99290ea1a985c2805858e7ef8eba129915a15784f212c87d697987d237d8e0a3f59f6a005a02202b888614b8ea614591ca1a58692438a01a7cf934698c50eb1a985c2805858e7ef8eba129855e1409fe248590ea473a00e1bd889214965af1098969456c6a615784f21409fe212c862a4568e1e3a48e9e3a9a016806a02219a863a7cf9fd6061861e18886e223ba62e7fba00e12b8fd61639fbe3ae889296b515b18a85027f884b298e9ffa1989f3e02985164568872808515b18aa63a7fe85027f8866680686327f58f3e12c86627cf80a6145818618888ee99ca01299d86a613c858e170884621b9fbe2ad9fee7da84a69748fd60bd87de48490e245689660ce6677022886e7da66730298b4207c666f3d38d6999ad37a4d34b3b02984b22ce66679828795998cc2a30ba012997c9ce996cb42288664f2718e7a30b89e998ec9b67e2663712c80ae21e85152cec8621454b1b2ce8b1a35a46a71409fe212c86a618aa636143850a0299f3e19888627fe66371a985027f88e9e806866a1999f3e7fe87cb218a4c51a9c6a67fe87ca988d09a) (packedGroup 6 0x1288ebe7ef87361d09fd67d788fe05d85f6479939a499a5dd05ac16a80687f21aca01d1fce00e1b8801e7fb801a7e984a21cf87461d29fd67ef9f5e1fc889203291ea98f85311acc16a806a00e1b8801e7fb801a7e984a21ac939a47987f27f5873a1cd9f5e7ef80ca2248ac214c47f312888fe191a5f91ace00e1b8a6a905ae00e1b8801e7fb801a7e984a25fe8e9649aa0161fc9ffa1ac8f5a7f588fe05a9fbe1d187428079f5e05d85f6479939a9aad35e978d0b23e5416b803801e7fb8e9649aa0165fe87f27fe86b23d69fd623f86e20069fa6128889215a852647291ce4e5939a46c91e6136a5e217d881a7cf816a05d9f6a7d780a2962c2a20784ac347490b24de93623e547f3803801e7fb801a7e984a220387f218f9fd61ce87367d79fbe032889215a8ac26ea84d949ad7fa80386e20079fee0069fa6128a6aa7fe88f21fc863e7f5873a1cd873e7d79fbe80780ca2248532474937a49aa5dd1fcc01e7fb801a7e9880e80388f21b884a213791b24e591ca47885ea9629fd67ef873a22487f27d766ab3a597fa80386e20079fee0069fa612886b23dc8e3e3cf9fd623fa6a67cf864297891ea4de91ba137880a40966a71ac8e963dc8f323cd8f3e3de9c4e7148b46062a6a69a59fbd9a9e00e0079fee7f588fe1b8801a7e984a214688921db82a207880a27da881a979921e4d991d647ba6a314c801217d669f12891ba47484d6000852194ec01a7e984a213384d2019808e021807e39d8e7e8049f6a7cfa01a8088b4294e669b3cf81861a8862144bd12e46d41f73a58f7d07bc1ee00b81f5962c6e21cda4c27f54b5f3b68f4a2d7855922ec4be3fa88ba96285559a5ce863b385a23c166933a890259a2cf321b666873c9872205d85ed9a0c7423b385a2631525b4d9925999fc1761c485ed983cd9a3174a83064a60d007ca8200764c30069fa618f84a293085e680781761d29f5d998cdfe14c665b2718af627a665735a818a2c781f1990e5c646c662312f884e3f887fd987d30a4a2660f1ce861d968ce863db5bab97291b1456ce2238f8f7d312cb222d18d692a0c9be7e24a230288355245c91626c9ff9245c01a7e9866e19c9f3e80681863cf87ed1fcc0ca14c47ef1a1862103aca3e018401f12f801a7e984a27139c527f8801e157856215f9fbe80588a63b3855600f804203b80ea1fd8806202884a2138e2238f8fea7daa0229a6808639f84de4708f0e4c28a4a2a0928a804830f2718c2e27940eb7f8801a7e9801e1589fbe15788a612f857e8058ece15580e67d780ee03c804a010854e1b884a27139c5223b80ea1ff880a21288422139f6a7fea0220218e7e0c386567f584de18491b239593963a191e2288a0190c3c4a218b817617991ea4de91ba13740eb3888fea1fb8cca23a8d0a3c3401f7f884be0069fa612880ea229830e23ba5a21b8a61e7f5862e456a60e98885567fe85aa2109baa245a0169908e4a3f487f23f8a02231291b24e591e24c8a6820078176807875a7d74c4b0069fa61289c4e71484d21358832019808e01f9f6a018a0127cf818a3128365990c01a7e9862e1b884be128a4be9959f6a80780861d684d67d791b205d939647885e5983c01a7e98e323b68ece807a01639aa655456c8ee7139c5200a804203c80ee039915a7d78fea3f887ee332a60e808661f7f880ea0c3a5a21b8801a7e9890e98765a323b88a612f801a7e9a642456854a15685aa3b6a0168078e6a9959fd62439ffa80386561c1a5a1995c4be0069fa6128862e1bc8f2617a91ea4de91ba13484d6202808692f9f69456c8ee22984be0069fa600a803e01080e61ff9f5e210884e7fea02245691b246d93964e691e2480a6567f586ee05da681995c01a7e9865680387022888786806825e0999f3e1a881e1990c8ee22984be7139c5238c8e3e1fc8fea3f887ee156a02200a803e03c80ee0398cca7d7a60e7f5861e243862a7fea00e1c0a5a1983c01a7e98e7e12886ee18b817617991ea4de91ba13488327da83de0d5430f03a88a612f830e9838e32156854e01088da1fd660f12f88a61fe880601088da152658b01088050c3dfe203a88a60c384be962a64201080e61fd9f5e2109ffa45691b24e591e2244a60e7f5658b7f880ea96288a60c384be38b8e329a687fa210a5a27fe491305d8911990dfe203a88a60c384be0069fa6128a60e7f5862e9889ffa21087fa1fd8fe20c1a0227da808620ca691007cf263ad801d988c01a7e9862e22984be45691b24e591e224481767d7a4da807a00e930cf26930660f7f880ea96288a60c3801a7e9874e983a61f7fe8656968660f7f89f5e12f801a7e988421fe87f638f8fe20c186228089f6a1a688329879f3d968e68e456658b229830e12f801a7e9803e013816a1fd8806212884238c9f6a7fe855a021865645691b246e93964de91e244989127f5874e0619f5e7cfa5771099521244c01a7e9a6569a0430f12f86e20c3803e013855a38c88050c3c6e212f830e1568042))) (q (q (packedGroup 6 0x80367273658cf2400a5b19c0cdba9c067232e08251808cd4234ca0219c7e5324e0671b04e8132018671737982ba2706713102a70f22689029c2d232491d3a2491670730389de30c522f4ec922d9c0cd0637866ff3eaa6f59beca2a4b9d3b24b98c8d9bdd04e4148e554b0d36e4b066f304483b99bbc3260ec66eb06ba07d933d04293366e70dda6e336283269b4d0027da50bf37190869b490bd24ac7c624a66df0c8896210c66db04483ad9b5ce9214264d3371a4d19b4ccb6331a4d1983cc1a98351af49d91ad9b3cd9e2fb8ddd48dd38a48d66cb4c5a6c74e291719b0d0167da66bf370846a35990bd9aed08241f8e559adc0a20d5a6b301381f19abc72290b50cb37090864324c5f3068da231766ab3068c5d315c9ee31566a72b48b4d9a8ce863dc669f3068c55998c432991d18645b663b0fe83724e38449059e4e60ec4163058802a05965f33ea8fb239565df0448a7596cc326714cc0e714657b3a2903194ec7e624b64c3371a0230e78469807d31a4648431806c41208484657daccde3039f6948fd27648f60173cf861d804c26210b600f0e7a4d17fbc40a41d8db60de87c6261890249193a246784497f8ca362af539f4e8939d7f5c7c620e5fa74b493a24a652d74e292d57dacc3a0ec9f5f4b493a245b5f3f37090bd714cc3a713d2d64e2918a10c57fb3b090b946ad31a46a51874e891854e3c432466d19a4ec91813e0cdba3e0532b28a8a754a2cce637344d702384d5487cda227b8c59485cada9405213061875295e51e73b88ede33251e33d28fbd474d08643ad05642f452739890663bd41f79888fe20178e5505ac4b63b890e9007cb4607c400b0079fee0069fa61289c4e714800a7f8852605a862a18b865e19686567f5a01a7cf9ffa12e8f3e9a68186066891e31284ca7da808620682f647491e213691b24e592121f78fd607da021478dc52713800a7f8801a7e9816a197a01a18b9fd61959ffa18a84ba3cf819a1969f3e9a6891e3128e5a3df51d30029fe20069fa605a865e806857e805862a7149c4e18b9fd61959ffa12e8f3e066865a7cfa69a2478c4a00844cb02881f105ac16a0029fe20069fa6132a01615fa53a46d939a48085231b88789132c16a0069fa612884ca1488e5a3a384de023a011472c876409452305a85227ef85aa46ecece3c144cb05a85227ef85aa98e9ffa3b384b6132825e14986e20079fee0069fa612891b246e93964de91e2484925625a91ca4749f6a0bd842697987de7cf888e3f48e0a15585ea00a803e0129fd6078860239551d398e9ffa05a91ca470930a4a285227ef85aa3b3801a7e9909e426a01a80897fa21d87f240d8f0e8048c2a29289c63a089e5472ce863a2a5b2806517b4e3931a45e491706181e1148c00a7f8801a7e985620079fee803889214986e2128a53a46c9396472921214880161f446b345f91b1132c5260029fe280386e20079fee0069fa612886b27d784ca7ef875a1d3a01e7f58f2617a8913479939a4808791132c8921588786481937a132a69d1fccea2991476f3a18f051acc00a7f8a00e1b8801a7e984a205aa63a7fe86b248191fe4de939646e91e24d6a53a1589fbe2449fd61d4a01e427909a42ca01a80897fa1378dee37c8f9505ac01e7fb801a7e9880e05a46b30029fe21b88791149e00e0079fee23c816b98e9ff9008ce863dd400b80386e20079fee0069fa6128816a808881e39f8fd600888ee23f9fd612e873a1cd873e7d79fbe80780ca2248ebe14c91ca47393964e691b248587da002891613740230079fee05aa0223f5801a7e98e7e20786e212885267f5876e7ef87461d086b28079f5e05d85f647a937a46e921a4ca87de00280221378e161918eb6806a696805476f1499fd60079fee05aa0223f5801a7e9881e80386e212888921f5921e4d991d647b876e7d7874a8078f263afa6a11dbc176032a66217d45270079fee05aa0223f5801a7e9881e80386e2128873a1cd873e7d79fbe80788920328ebe1f5911e14c416b0069fa61fc816a3968e7680685261a28f59149c7f205aa00e1b8801e7fb801a7e99fd623f876e7d787427ef852622491ea4de84c9149e00e0079fee23f801a7e987f205a8e6a8058e768068dee1b884a217aa4c21909ffa9a99f3d132cdf637b84a2474921a14984ca1f5476f977801a7e987f205a8e6a8058e7680681fa9a5876d977c7f205a8dee80386e20079fee0069fa6128873e1d1874a7f59fbe7d788fe22480ca05d853297c85f51fce00e1b8801e7fb801a7e984a23c68dfe1ac9fbe224a5de807873e1d287f27f59f5e80688fe03281763a58532473939a47985e699dc62a3dc65df3c68f263c79fd6806868a49ace963dc46b31cd874699d9fd505ae00e0079fee05a8eb21ac88927ef8746166a01e3ada016499ce8a3c146b33aca00e1b8801e7fb801a7e984a21aca01e1cf87461d29fd67ef9f5e23f8eba032817680585f63a291ea4de91d2148855e3c146b380386e20079fee0069fa6) (packedGroup 6 0x94aa729a03c0aa07c680b0dc83fa11168079598445a00d19a11167ff4ab92d99eccd82277a7b230d67fb0e480619fdc1a201867f33a88a1940dcad22e3502b40d8e2240a67ef92e912e1e667eb94d8fc19f9e59692e65eb364832697a67d71ac87d99d8d0567cf67173a38a199b7ccf20c9a72a99fdf5e0eb665b3668cf6376664b3d2862198ec0b63aa85152dbcaca2db661735f8dcd97ee5b206f65eb2778c364b8910a9bb65e73678dd9978c3769bb65db9b1a6ed96cd0ee449659328d8aad95bcd9a378652f025809e31643970e58061947d2ba4a964e336ba7d5936cdba9c55fcb36da6397eacd8a96c53b312aa5d94e8cc0e94b539b36aa51d4e5c7b6938538b412a7614e1cd969b741f712f81f54deceb6978536f1baa56d135ce8213550f312e90f14dac4ba99247ef12e87ed4d9c4a699f535b39ca659007c6c60074b5f12e8b5d4d2c56e7ea5343014a6154cbc4ae979532715d9fc94c8c4aa97e531b12ea5e94c2c4a2964444f36d844d49dc4b693647db12b87d91f5c4ae1f547df12b87dd1f4c4ae1f4452b129852914cc4a614c45ef12a85ed179c4aa17945f312a85f117ac4aa17a45f712a85f5278c9c627849e727189e527ac9c627a4c3f3038c3d134c4a213444df12884dd2dccdae2dc4c3b3038c3930ccc0e30c445736d8455111cdb6111445336d84512decdae2de4b6f36b8b6d2ddcdae2dd44db12884d9133c4a2133522b49d92294bad31a4ba51934c6919143bd37a43b515f4de915d444d37a44452f34e692f149fd39a49f51b74e691b54c1d39a4d240d34db80d14abd36e4ab51fb4db91f9453d36e453510f4e2910d4c0d38a4e152234e29221455d3a245552ab4e892a94a4d3b24a442fb4ec82f9490d3b2490527349c93694bfd2724d0528f49c928d28cd30a28c513f4c2913d445d30a445526f4d9926d458d3664584e174e58e15437d39643752fb4e5935944dd39644d4e174c88e154bdd32e38552f34c98e1534bd30634b52ef4bf8d2d4bad30234b52934bd8d2d455d2fa34b4c8f4bc8c8d443d2ee32351034ba8c8d28cd29228c42fb45582f9034d10e0344027440802543bd0ee00967e33ae852f129852d112c37a36d8449373cce622acdaa373430b2138fe20c288aa1ff4c5733e8da231557fb37097f99b3cdba9b36797342a79522ecede22e664f022a64d9a1c4aa9a14a8312e8a81631c4b6631521312e9211957c4ba957535721693552a5ceda2a5508f12e908d93ecdc293e64ef12fa4ed3f2c4ba3f2451712c8515144c4b21444a132738a11287c9ce2874ff33088ff1066c4ba06643133098311142c4b2142450f12c850d141c4b2141455712d8555156c4b6156461712e8615379cdba3794de336e8de1377cdba3774ddb36e8dd9154c4b6154454f12d854d152c4b61524c673068c65316cc1a3164c633068c612b7c9d62b74a172738a15286c9ce2864b9336f8b9137acdba37a4a472748a45189c4ba189461b12e8619188c4ba188461f12e861d2e5cdbe2e54b8f36f8b8d2e6cdbe2e64b9f36f8b9d42ecdc242e50c337090c1200c4be200480712f88051ffc4be1ff47f712f87f51fec4be1fe64bf12fa4bd11ccdc611c4467371846511acdc611a446f371846d431cdc2431666b340a6699a6c4ba9a6668312da681963c4ba96364f7340a4f5937cdc693767df0e083f111dcdc611d67db28e8cc99f5c4463498b719b2c3764a2cce636a83ba9b292899f4cad22d567cf02481519f2c2da05867c738c8f055fed0525fe67c336f8a3633267bf491919d806cdc680667bb0dd9f6999acdba3678be637752833d8a66a4a067b7365840625584314b4d2d24e8916e0ea5c534059c514acd3aa4c692b19ecdfa629c67af33c90029caa71f9c790699eac21208780619caccf2365a729714cd962589c519e9e6620ea67a33678bd22d2679f36d837211266d712ca6d59e6c3160ea529f4e2929d465d276465551f046951d9e5c38611e814a0fc521b4de92199e4d18a9e3e6c60ea678b41e898a24a50eb37190e99e1c1d60184c373038c359e0c1ae10d677f0c88d8a4039f699decd8a9ddc3267da61e3878a0e2109a42566dceee66d4a7b28a8a799d0cd929d05c530cb9c519dcc32e10c48a3468923622850fb009930a43e676f3a18e559dac3720ec676704383b9932cdb6268a4c9474cdc2474601736d899a9325fc733083f1451d18645151774a891754b7d31a4b7515349d91517ece0267ec856a7f152bb4ec92b9587c10e045961d0efc4ba80543ab0ef8c7a0ea6763267a7519d7cc0e336832e4038d8a30e4c573068c55487cc1a487675b3bb8cea0458a2a2ed8a79282ca0a02e675738d80619bbccde9bb675314788a19d3c32610c674b36583229b7a52399183b145cc3ae36481ae45ca52210b672b30383269ca43470d48346018674710189460c884319d0c1ae10b673f2b48d699cec32e362900e714673736e91d19cccd8a0c983727da672f34f8d4224b672b4008c39803cdc6)) (q (packedGroup 6 0x4b8910a320a76a9789859320ea8ea9388da2339b3a292a75e4b8910a403832233c9d323798de23278ca29afa4d232090620ddaa6a2948db236b95be2f89bdd418e75e4b8919644292ce362900e303985655c9b266b88bee2f88db2101907a6bda8de6c04c832e88a4a9d792e2465910a4038cf2320904240f9062615957aa498bee6bd5d33403832233c8d42a24902a74ca77e294904240f9b259dfc36e11a5b3baa38322233a77e6ce836e35084699dfe77eaa35b3b9d792e248a92ce490900ea228de23278ca29afa4d26bbaab66ce87c62518839aade78a6cc6ab34339ba1aabd0ce56f68933508d3ea249f3d6b7c322aa65857362832280483aa9d181126b7a4d26156aab401a199aa9cf8642e6aa3aa3832a403aa9fa9388daaa6d02a86666fb36ba6f9aa3ea7ea9388e6236902a5d3aa8e5916a9786385ce7d86a93410a7adaa3c326400a199aa2cd02aa1cbf237a671f336a71e30e6a8336283769dd6a7f2369abda9ec93e2706a770fea79da9ccc9e7cf6a6f2fb8de5a9accf2044a825a99c24211b64cf0dea4cda98c7c6261894a9116a5f46a9239a96d84a592aa127f4a4eaa2f6a57405a2059ffcd82277a7fda94e186203a171a93c8e6236835d933c98693352eb4ba93a9a92cd867da41670de8166112689b28aa899a91c25a2f88245a90cc3a4b7d2de20e6a3f9659125a8ecd3e7cf6a373288de1a8cd0ce4369b6d850c7021c186f68506a2f8f890668f66a23a88aa32a8ba3d219ba0b9a8cc62e19686568306a2f18f86428356a23a88a332824864a8c56a23a88a08e198a31da8ac62e19786568fe6a2718f864690a6a2318d86328266a1f18b865a8336a1b02baa173a98515608ea1660889a62649851608d8222659a09a85ea1626289a26096a1726689822679875a83db0a4039a69296cce2a834a533038a524b392e294c92e644293820ed8a5a41a537f0dc81669e74d1302ca57d30fc2320ba4a533038d1230f937e0ed916a44292e64e48a514dfca5629a92e64df9069a26c112a266a130de837657c6a0f3368cf25a96a0b3608c39a81ca9e2a18cc9a80ceca3b18cc9a7fd6ae3399be5a7ec4aa18b84d5a7dce9ea7d523f48f92e1a7dc6c214569f30dd83b1a7bd662a779b11a7ac9de30d69e700b861da78d2d64e990a5a77cd86405a6c27daa9db0dc985da75c1761bb85e50efc6a20ef69d317e8931a73c7b21b769cb1828e554b7d2de4895fd72529fd5a71d00269c670b59d90ce59c489b1f1898a412a78a9c28899a70e5ee48069bf592a5e269c69bb1018d962558435a6de02e7d2827a84969b3338939994ae52a6746977a5d8aada6bc3220ec652b589a99e5c9848a126952e605a52a67a436b464924d0d7c36a00c835da6ac10e54769a7101a7a5a68d0fa470a4b99b0c3769b0699fa5c99dda66d1869ed688f939a8bd804c3720fe8cde0c98d8aa238c3a4b392e295991968048445a04d292460652b0dc83fa94aa72a9b78262a046967a599181009d28e009699702981e1a64c192018536b0649369a63cf4a1d4861da62cf3e98c698734e8dd9a60e6c60eb697f061861da5ec0de9f3597f0ca997da5dc09e95f59e3a5d99e1679cea640859e367990ce678697743690d267c4a532949069a5cd0da67a44532698451a5bcd7222a696b3ed90c5a59e566a2f6963266845307f8451113c98e113695f0298515a56ce96a55cf3239569534158faea4d694f1f9a94b421892da51c75a3f068bb080a8ba2dd69433498b05a4fc2020a2693b0808445a4de6ba7cf68a7102a8a5a4cd28e4714fa73eb8fa6395692f3a68a19a4ad04241a69270cba7b1a48c3fa932691f2918cc99ffcc329ff8b0da46c9de81c691741d9291a44d02aa43d016a42c32ea41c9628806903460a5664aea8c3a308445a3fce8a935a8fb38c9025a3dd00692568f33369c512b5cad62d64fdf3f79025a3bc17e07868eb28d8b8da39c3fa10c68e31d5a541a37caca4a468db3278cc60fc68d702a8a15a34ca2a2db68cf11d823b08d823a01852770399275938ca2a93868cb3aaa57da31d31222a68c33218b7113bc4ee01868bf261840a11268bb3498445a2dca362ff656f33da56da2cd18610b68af04483a9a2accbe2e7685b06ba859a29c9969e768a302a8a19a27cfee92f689b0dc82020eba8379b1a835a25c17e07a68933318469a23e67e30e688b3408de1a21cd860ca901630e683333b8ff631989daa0c8a75a20cd5e2d6687f03e8ab9a1ed2ae46368770358155938c2029386873055a86f0108355a1ad0867cf68674b091a5a18c09e0248b51a17cb4a02a8a1da16cd9246192aa10b8d262bf685702881e1a14c14627f8ab1a13cf1e3978efaa12cf624c19335a11c41611d68430258155a0fc04e0d5683b38c902129fca7e7e9dfa630c683746892be938683332183b92e1e5362e18adda0bca362e4682b2b58b4da09c3760ee682328a8b71a07c09e285681b94b8155a05c17e07c43970e88395a04e8064b3652b3658326) (packedGroup 6 0x2f69aa26ac81ae3648aca2bf8202a0192a50eceb0612288da6118c823668cf6abe88e623688ce0ec83f610283fa5d0ab16a6f43b323388da2398c82ac1849a3668cf60ec831631689da69ba65aac49562468a6c646792aa0deab1a6a38cea9bc9645ac6cba293d8bda6a7974e6ab81ae364a515ac4e4caac443b3ac1849a12288e623688ce0ec6b17421ab0224b43b369b90ce61196460de8cf20ec916a959ab120fe974dac4e8be0dea016111ab120809561ac4da7a6b599fe6abab0f3eda4f9a2cd19e06b8d92a2c6b0b33c83b1ac1e56e3206b0333d8d9aabb8fe292faaf1abfce964096aeb9a7aaea9aa6afb26d8de13fbc7fa3fb8fea7cf6af7105849dabcd0263a88c59abbe6aa9a78306abac0b20d56ae734f8d4224c6ae317e86cdab7cc02ab58bfdab6c95669d6ad733e921dab4c3169ed6aa31209ab9a7dccfa2af689f2369ac59eac0a202a8c596aec3926ae677724ca89e249653f3a185d16aee7aa69ac39211c846e0e6a53d590e6f643142230858222018507b029a9f5320d07a32088daaa896426b29aba2339a6a36190020dda7765d26acf05f824daadd0d26b66aa341eaa9f236aa974369ad1a94e6ba9bfdf3e9bf90c1a93cefaa84d2fe4715643236907a32088e659290da5906a0f12089c144ecd5e2d24d73105846d2d9cca23308ab9293d31698540cf0dd904235c8c0e3398daa0c9a5e20fe816645a916e9b1899a95992e6461a5324c5844610b8c36a5b8b66033816e020826a2938aee08389e249f91399b0ca420898b9148fd23ea94881a204a22148fe1828a88826887507b41e90da48f507b41ea6c25ee5fef2529fed0e4c40e0e484699b0c8e641e95d62339772aa8923e35ca6c1a7bc7c661c523f41e8c8248f97c1a77e93227857c743397c55b5c9860dea4ce10295af48e91aa115523f41e8c8223995ce41e8c8223397b2403aa4a0dd9769439e75e48fa4cd41ed5ae2398c824398a5a41e83fa23688ce5b5837a9d29c525a956d75969b0aa8383720c8a9dd56bd0da439d07a11088e6233aaa2a7b907a43988e60fe8442a9388daa84aa9e339a749439c8e6aa88c822339b1aab696b541ecc8223988ce41eaaa2ab390e6ab69b19439d5ae26c89b624faace239907aaa8aa4e23688ce339a18a85f96d640aa19a7f790e60ec8376aad9b11439cce685f96d635f855e45ba6c6461931610fa6160698ba20bb80fa169aa9685d8e621bd8eba439879556beace239907aaa88c8223395ae628989a6178d7e9b055afab388e641eaaa2320aa4eab4aad626f8482ab68d7e339896287696d69b095adab6dbe6362a6c1ab5ea4e41e88e6aa8a18625689c21ec99e9ab4c8cea938c8241e88e6aa8aace6c69b12334896286189be120a1da5b59575ab3d07a23688e6a93aa9f5abaaa240aaa9e40589b68666a9f5abaaa2aa76aab403a75e0cb89461f192ddaa6cefa048a523445933d41ed07a23688e6a938c8226da5220cb900eaa667e71e68e769f992056c7d0ce6c756570c88d7e595652340a95c60c8aaa9595e5229d1507b32088e641e95c6236aa4e2589655a42cb822ff6907061a1df02481e560ecaca2dd56d735f96d60ea828609e88aa946843d5b5cd7e45ba6c6461931610f828298556570c8902a401a201571d0da5a9507ba9388da0cb900e40aa905320ea4e23988da2338c8226f89b6122a1de60e95c6595902a41e95e6401a90941ec32241e565787783fa595837a5b596aaab2c3faa3c56570fe9856a3c9655ab0c32e88056d733ca749572e4cea97a8bd571d83a23388da239aa4e32089be26da1de1229006572aac2571aaca5b557679bd9f3d572d766572aacb5b4aa49ab0d5d20deaabb40197b6a92c32aa92583b236983a5d36a7f17e8925a6fd0ce5d5583b23688e660e96459b4cd5e430583b2368c82233848a60ea6d2a9f692710687fd60ec3760dc98399b4c32636288ce23688e6a938c8226f89b69b4a1df126848aa49964a6b09752a6f984a559a9da362832645a916e0fea566461844610b820209a81ae0999ab26a88bd28776927126848aa4969df3629f69a76c376a766927aa8902aaaea9dea4996ada77e9eea84a9de62695ae36589620fea1da9e9827aab06abbaa897baa7795d5aa8eaa25ee832a5756aa30c8832e5ab67fb3fb87fd6b7c39a9fe4c8332097ca23688e6a938c82aa8aaba6b78326aa65adfaae88da239aa4e320aaa26b79ac1aaecc82aae9be9ab1c9722706ac30fe842e460918a959a6c6111826e0ea6abf08a846daaec8da32090166b46a6f367aa6d80dc1ae80d6ab74059a71059c32633783fa0596aa35ab964a40595d659296ae0cbaa99aa7d02aa49d016a414c8332088e6a4996a9aa3cbe23796927a49aa8e0cb9006aa7692723995d2320cc82aa897b55b4c3760dc96d141ed006a414c8341e8c8274ca77f4339bed9afc22a11c5d33a248de26cecc9e328a6bd615c3fa33c83729d2507b320aa8e33c9896418c3720fea749320ea8e0c88cf2233a75e)))) (q (q (q (packedGroup 6 0x3529e6e24c9e1a3f398367974fcf79b9e1a3538d4a24c8fce60dc8c2608cdc2371982260d9a2a6854fcfb259e9e3f39dea1589da221c9e7d3f3de6e78b9e9eb25862a3f39ee29a191ea4869d1279fd09a7ba5d13157880a21c9da221d884e15f857a7449e7eb2b82f623e888e1f44fcf7a7ac9636f8dc23f3a55a7b690a221c9ee9786de1a1c086ee78b5e1b797871a7865e6f07eac96b288fce79b9a633708dba696ecb669690da6986cb743490ce695653b3538d4a94e5f177669e5a1589de1780de024289e117c3df0e4289f15b2cc0de1546caf153854a3b380de7166cab0378549b29c8fa4ec6ca31a5aca1b27cece1545ecbb279eca4259eb9b28eca27ae909621c9ec9b28c872b27d09e4269f21b26d09e79a5e7379c9e59b10deaa4269f153f3ec9a1b3ac423f39df9b26cdbe3709a469569dfbb26ac9e760857e77e6c9f15c856276c6c9b7629e6215a9dd179cd09a79c6c972368f2f36e8f2e43490ce6586c930998799659c0c204857db09880c204752eb4ba97f626699114bac9a626797d93cbcdc236e996643699713cacf2a3cb92ea4296c8f658ac8b4349971b21d12e98b6c8364490ce6436c736918769b1bdbaab145e6f79bac6e1c1ac71b1bec6e7975e6f7379ee21c09e6db1fea3e06e6c7b0128e55b09c74eb096c770319a19b1cc6e21cc872a72cac267746c6f1b8870a1bf9cc6b099de9b1aceda1546c671c6817617b6c63031852d74dcdbe371817e74d6c5f36f8dc60358259b16cf2617b5d370a69d35b15ceb63be6c53032872e6866c4f0329a19b12c0de0185a2b2619a29b11c8c61565a473b08dbe3708f323ee5a1b3af8529609cdbe3708dc660d9a460809559608cdc23719821550cdbe371982668682025504f673d98e553f3cdbe3708f4a3b68fcdb10cdbe3708f4a3b08fcdb0fc1923f26c3b0fe8d7e10b696f334a96db0dcefab0cd2fe4775d370358249749dd364289d25b0bceda6316c2b01f84cdb09cdbe37181920398259a95c32ea956c23064874e1876c1f18bac1b01ca4b9b05c0f20398b912a0cf3e1a28a81b04e59a3d86a4f3adaa4db02c172b026a4f39aaa4eb0369473cc8eda2e0a945b03c07e92e6c0b3c986f21e3a9c217b660b032a609b01c756187660b3ae86fa1e3a60a14a4def37b8dfe3d86c03048911b4a39119affc1721b985ed4e7d0762618d960fe844a4679186491939e10d890619490a59b3cd06124a6cdafeca2a2ec8b71aafc482aaf6bf73f887fdac1c0920a6ab05afccf323db6bef2808b49afaca9a3a3809e287693f2eba93daf9cc3a949a7419ffccd69ff418f0c0818e0186be3039a4c9af7c39e120847104eccfe04e834a0fc6bdb835a33219da429af5c61a18981861b76bd30278e8e2a68a19af3cf3e3a786963dd6bcb1a480a607c6b431cf861daa0c8062225fb751d943e4f7aa824fc5f9b7ed857e15c85867e65fb7ad0858215a9fb5ad0eb427e76bc78d0866e83a6bc300c81e5aefcf4aa5f6bbbaeea36283f865a9096bbbaeea0e2195a0a1aeec66e198a339894df8e894856688c6bb762d99b667a6bb3025815daebcb923f06b6faebab6e83086468266b6f194ab6daebe1028d986428fe6babaea864a19ba325aeae0ca18fa0a5ae9c2a20b48b91ae8c02a0108359ae7c2da2706b9b15a85728cc6b97116818e0916b93ae4ab96900864a8436b97193867a8316b9391ba3ea194a0f1ae3c3d20546b8b011804a9bd6b2b3a7ab2a1436373ae2ab8e8dc86668d56b8f195865e91b6b8b8cda43619ca419ae1c09aae0ce9e1436b7f11f8469adec7521536b772f48dd9560cea614254cf53381b606a958148ad00e48a6b73817863e81554cf53381b25de6b6f19da31dadac0a61416b6732088e9ad8c3b223a6b5f69f89866126b5b2669541ad5cf323a7ab2a1456b53062a855ad3e51a10d68c7461a8c548ae75e0cb92e248a883d8cae32a8e0863a8d06b4b1cfab473d28619ad0c5768be6b3f5d4978a1f19771acec5b614169ef35fa966a396413612a9ee617634f6b29b6a1f19b19807c376595cce6595522780792258c6e31aacea41218ba34dacec63a191a32d8f3c04e0d9631b8f9a3ce197a319acdc32e9c760d3062a7aa0786097acda09618ba0d19ceccda9ce6b3719086368cb60bf82fa3ce196a319acce6be08b8fc1acbce9e1426b2b00d803a9bd527736481b610e443f3b6927510ac42a347843dac9cec64176b2352f8bc25a46b1f2ab85ce2ac6b1b842906683f6b1743090c6414a6b9ac4c0aaac1c17e0796a9f06181e5a96d33e3be69bf12d84b217468b302b8c65a27c0ae02d8c59a01ce2a00d8e4e0d590269aa64e33878fc1932c55a4148eda42e43b30ecaa9ea275fd325984350eccc8223988da2338d9a33dab06122849a9968ba20ec964a69c9752612a9da55983fa7f4a4f62f6a8066a89ab2276820231684460c5a8b17f4d566612964a6a49fd233b83baa96916a69fa5664aea962932a4e26809adaac39ab1a01c3fa2e8a4f6) (packedGroup 6 0x537c206537551b546997607f9525546c20a0809519723c1923d2ac05722e69a1d95c437109c8a195867279a5c8b762866676e5c8302a8e9a9975c7b563898655e5c776fc9c6f4349bfd0efc1860ef532712993251acc6b21f75c630b0a979716c0de054517b45e9d11710deba796865e7665c3b029ab8170cc1861855c2f3a49c1f029850d705dd3e75d865e7535c03990ac29691cece1535a173f587dd66cc57e19698b5614c40a9e758233a485c6550c09a143503f16b9c1d3fcc12244591c13f3ce2e3dd4cb718dac091a8caf666c454739f9821085cfce1e782150eecb6a56942f33538d4aa744217b25855e0bc821621c83ba550917a3b392650eec21621d8cba353884e0c488720bc88c225e8fceb25855e2029c327629d127949d021598e8a7748ece15580e600a84b60bd9d8a796862a79788f21519c123f487de45f91b2494930a25a9e6a10983b9151c6ce6918765085c97a79c82f225eac961579c160859a161b7421770582f2230897a3f3ac961578d4e3528cb632e84b213d84fa211886e3fc83120859c4215b85867789eaa7048ece70b86d5085cd4e705897a21b8cba211831232d8d4a3fc84fa13d84b213082f223788c23f386e2b25855e2028dba3719c0270486d670b8ece40f8546085985212786a170bc55e155804a0398e563cc8765704c60217f85467185c037008696716856e7805c0371b856e7009c2e70eaca67045c6f7739c7a776aca673e5c17705897a7b25c63b1e8555716dc6e4289c61705c2f2b25855e1b09a17550917a60acece1db517b45e9c5a15e9db145ec57e60a46a31619c150eec6a272042f30ee82f225e9e710bcc3ba230897a3f3ac96157917a0bc9c1e7b29c8e735503f12d8fce3538d4632e84f621186c20c481a215142f345e83ba23788c23f3ac961578d4e32e985215c9a160bc9da240f9de9685c8de230897a3f3ac961578d4e32e9d9a778903f12c84f6211886e03783121559a1617f85450bcd17a0ee88c23f3ac9615782f274d903e1d7876603793e33b6855540fc6921a89dc64289db90bcec960ee917a6148572230897a3f386e2157862a72284ba17f93e277e9c76037ac261559c9e38d82661e49206480921a44882f2212903e724c07a95d42f3771880a2229d920258fd623c80620bc87dd4f8cfce17f84ba0ee8d4e32e8d3232584f6211886e1a5a6aa0c49e024f8ac49722c8de230897a3f3ac96157880a3538cba1b284b213d884621b83126859cfa71e936e7735a1703785560548eda15182161d9585325e880a76c9eaa7b4886e7c39d1e1a586c2724517b0ee897ab25857eb10ac9625e88c2130857e45e85620ee855e707909a784517b1579f167079ea90eec8c225eac9615788720ee9e5a7c59d9a7079cc50eec87621c88de230897a3f3ac961578dba37183ba40f917a1279a160af82aa10986de71d985215f9c89614dc1eb1c517b1579d3e158857e7519c1e75c503f1579cf2158857e73e9c1e74743bb21d8cba353884e0c488723fd88de2308d4a25e8fcea74ac962029e527409e5e03e855e3708dc623c9cde3ba9c1e77488926b996526ba985240f8cf20dc83ba45e9069737dd8a021855e18a9dfa79884b639a9cde1379c8246f8426749d25a25a5c9378f936e7225c8f1a59a461d853e72a981594f8dd2634c8d462738b5a4f99f227249f062bd84264f853e727390a27239efa1098c2e4f95d83b1f84dd151ce361518061744dd8a70c85827985cdf02480de0548556072a755735dd9a4269dc5733cece1555cc715f9ea972fc4069c95caf99084dd729cfd60bd87d9707cece0378555698cf2217b4fcf25e8fcd68acfd60bda7d61375a173708dba683d7ce5ef90d65f2582b1619c1d608c07e137553f3b6854d487e5c24974fcfb25855e3f3953e72b98226839a163259e72b268f123a288761db8e2e38c8f6e4879021608ec963f3953e6838dbe3708fc63538d4a2309a2a60a9ca685085626089c9e211892d68acdbe3708fc677a9a2a7b8582bb258fce54f9a0e36f8dc23f19a62b258fce54f9a0e2308d4e352982260a893172bd53e7968fce72f88c272b5cb3039854972bec963538d4a7a79cae608892e24c8606211ac26b17954172bc6f61ba9de2b099e25709c2aa2705a631bd87067825a2b1bf9a61685ddfa21c9e71683c55e6859a0e72c5a171579a1668a9cce3b39c0b230854d68ac55e1619c0a230aca9685c55e683c0e6230854960ac192b17aca255058275509dd270c85667625543550856215b9c1d550dc2615e9d8154fcfce36f8dc23718fc669887b60949cbe737909e735868a72b871e7314fcf36e8fce54f87b6b2d982554fd53e7a78fce36f8dc260a9e2e1c887127b89dea956954160ad82a7a758373c78f6160ac68a550d09e7b6553f3f38dbe370953e1cc871a3f19ec2792868a4279f1954fcfce550a53a36f87b6609982a2689a0e080953d60ac7b66098dba3719829550cdba37187b65509826265982b43498293f3cd4e)) (q (packedGroup 6 0x5ded77e2ea9779b74d05643288be2a5893929dca2a2e98a75b73c0e615567530de899a9d46dcb32791773a68e969a748a30de899a805851e2284a7b0ed917629e52c7028835946bd2c646b8445b71e7b6991a769b70ce9a3dc6dbfab588763156dbb38b8f71b6dcf3e0666db33918f71b6bc37293a8445b6ac0d60186da72caa8d5b68c0960d66d9f36481b610d6d5725dad55b66d01eb65ca023196d9339a84ddb63cbda6c06d8b1f78df61376d8706a8435b60c0e60916d7f2318551b5ec976a9f67db277a7daa346d779ea81e5b5cc9fe94ba7aaa2780b9a34cba6a34687b2b2a87a2bf5b836e08eee6506d6f07682ed7c8cd9e2f49f2240d6d6b2fc8f81b59ca0276c6d6340a8d5e34f8fde2808e962d2453f415853db57d6825a88bb652f6d5b0dc9ee99a4cc5a9a4a6a9a40c2022b2a90210d6d5717eaae5b3eceee92d67dbb3ea7d9b54c9de9f6ccda3608c316f4dbd23ed9a51416d05a9f66d4f1a4aa35b52ce9a2846d4728d8bde7e96d4398f9125b4fcd02b446d3b2eba515b4de4762bda0f9b4ccbae2dc6d2f32a90b9b4ace1a3f0660f33da60db49cd0228d8bda2ac6d2313e86cdb47c24a1d740eb27480e94add1524ad65df2efa5dda5dccf69eaaca57f8cbda28d8d02a5d9fe1b46ce9a3a18aadb45d1564676d132f68dd9b43ce863c06d0b41490b9b41cbde9416d0398789e5b3fc5d61b26cfb4b092d9b3dcaca4ae929231f8b6db3cce2a3939025b3bc2ee2e082e1b3ac0a6a8668fb386a8f9b10ce263929025479d1e61556577386ac41417ce36392905e95d6ce73898e363c06ce338a8e3a3c16cdf3868d11b36c17e5826cd71a28f79582c0d609154bb582811652e6cd3269a12da32c0b6a3252ef44392edb33c86eb32c0ae1446cc72a98f1130fcbde30f6cc302baa59b2fcc969a76cbb0c18801b2dea021db6caf152854e03b91e5b29ccf6983a7f27354a1b2a4a52e2864b8733c83720ed4a3f28f8b85345cf3e1884b0f12c84ba1b24b032c08d162c36ca3a198de19c5ca8e9c5453f14f88bdb26c30621287fdb25c30624b6c7f3a78511b1ecf3e3db6c733a2a8fa3c16c5f3a18f02b10ce2e3db6c1f3878e3e4096c0bad0aafd71edc7a26589a255b6c070358151affcea61aa9c1d1f8c7e225a6bfb0dca939af2d0564316b8f1ad8f79ae0cc9635a6b7f370a58e0618d6a4208621adecfe29ec6b773a58e9a3196b433888e3e3db618336da181aced5ca6476aa73cf8619a96ce9e1456a4b08982e9a8dc18607a6a271818931a86cea614469ff3a59021a23e88e7b469eb36f8a362e169af0648769272c9caa9669632eaa515a45c98e61468e73d781b22c168b750d943e01868872aea8b62ad6867327a869a14ce9a34468275729abd9f7ca360865b336a395ca6cc67d703781599eccea640967a324988a61d85f5337090867d489319e7d50e04499319e0d0024019abd9d5c5da241669b94b83f1997c02a00b82457f8cd022f69fe1990d03aaa9660b2b28202111a8662dc64578cf9e728f763e78f9a40291588fa91b63e7982a3fa23ca3e5982c8fe23da44d95dc9d23078cc9956d78e3bb96fd955c1ca074806194eccfe0d0a7dd3f3c76e3a18fcd921cc9232b83f18cae32a921865e18ba409921e442191a3e1918e0ea30ba0418f1c3820c463970e280f58dee41e90c8c2e876630f91ba4622baa4657f1cc9a7f1630b28f80f5751c14a7739d457e9cabe2ac8e8e95f4ceb03580920564a7333a8d8e277900204bdfa629c412b04a800204b6183102a91504dc38a04d83f1809c46e11c8d42a8d5fc308c8bdea0b5fb3415904e1ff5fab0e784717c8cc9a3775f1b43395797c3cbe23778c9a3288b9235884657c1cd82a7a5efb15ca6097bad016a925ee3364a7817b6c376a6b5ed333ca7657b2ccd69ec539712e93957b0c636aff5e9f025ab8d79fc57ab075e7318baa2579bca5aa7f5e6b0dea961798c972a745e5f33ea851305ccf2a094a3335fa8e50becc160be49cb2728a31718c59e7185e533b0876d792cedaade5e3f367ab7578bc386adf5e273d2ab41786c186af25e13026ab39782c4829af5e03337a885135c4a2135535b02093592d7c7522d75de30e19de1735ccf67355d331229d3177ec886a865deb125a56d778c47e9344b87306a555065cd6a0658b85776cacaafe5dd340190025065dcf38d8e263c15dc7921a4aa2bda109501d4623d7940576ec9ce275a7a176cccf6366a69d762c9d639089d238d8be27628b91768c9ce2758d9e2fb8b49764c9ce2748e363898d022fc8aae2ac814e3c15cfb73e9fb215d85828c35d8b08c8fbe2e35d7700e8e2675cc5b61435cfb809a3c6159a3794d2df9a73e934a8c2857a7f05d4727389d23428ab974dc4c2adb8672aea5d1f4658439744ebd61b35d030528d0a2ac5cfb7e69fe68ce85668e55cf3985a51a9d15cdf7d8856685c4adb860881e85c47ef06187ed086c21a2b68b91735cd9a3165cc725d85fa13e86c9727c02a0d559773379fa9) (packedGroup 6 0x462918e959922e4c092ae6c590420dea8be805844607ea396146889e1f08d1e6d39a3e25caa7d347c48eb5a81a6234814a6c590423428aca9458b062768aba3ba909641a44572db8226052848e1eda53a04ea55634281360d381d207280ea0e288e6bc888d20c581a6b5a8ba20ba8abe2ac81fa08880e627e90da1154c735d88baa5d7445731c990663398ee5be837a26683fa3658962115919a10e4c733069826b854b6f089814a12387b694e813a9558d0a07481ca03a838a23988d2b5a8c1a2dba306bc54c3f2f7aa492dbc48e0529e0a08882ea2fcaf15089cd0a052848e94e813a95581360d381d207280ea0e288e6bc888d20c587b65df82267828c3e08882ea2e88bf262a9bf25f281a60feac3a4e6918231c92ba27089721a687663e18a3e2db9afa6d19fee6a84a3f6c19b567fb9ab1089c48e23488e604d834e0c581a6306814a342a30656b822654f80e6b2b854eb418d3236e8ecea3ea69e45e89da65142270e281360d38316069814a342a30a07e82a60898ab23e089da65192326098a3e34752336be9b1a6c18baa88ba28e15e9f89347c37a3479231651d8f6651994a5c099623638baa258a87a28c5233695973a68083fa258a80228c4d1f0de899a9d4923248e92aa46a845634783fa5eb97c2a5897a18c1cdc6087acae8e555af123838a23488e6306814a342a4f2617988a60c851e56b9fbfb2b854e3b3917956be30a0a982263e0988e6288baa7efa30615ea39104ec48e052a53a1ed977e34282e20bb81fa2fc88de23988d204e8222bca893e25c9aba56baf3272c98aa23488e6237814a12387b60bb8bf20b881fa5dfaf1a0c58136b7981921b4a5761db934a65a6f3323488e62378d0abae90fe3188316bc698a956bc8e623481fa56baf15b2decb61b46f2f43697e9bcaee5206480eabc886de3cf8f6e27eaf2795d876e2ae6f2343f85123a48ab956bef22bc7904243697be0fe9a52657899a56b6f230deaf1db1cc192189413b0528d0a27f813a0d28c62b1c8b65a31dac65b59b65338cce235fa8c628c6f1f4369b15bc6db22bc69a26acfc986acf6f1b2669b72acfd076102aee6467918649189028d38a32acf6f17436989db23ec8e657af13435996db2dd826b2d9349bc3c416a1aa4fa3319c8e11d511b3998a6a04a911a2785bf743690ce6fd6f0b74caf07bbe9ad1bc0c09abbfce921446efb4369ac5bbdc1921856ef33098c1a0d96eef63c8eee6a36eeb0e1847e11c669b33f834a9a66ee7102837a2618455bb8cd8e06ba8c6a6e6edfadb86da62d6ccb221acc9bb6ce5e3ae8a6e3be6ed73999326bb4c9e249f91cdbb3c3e20546e873a091b649fae861366ecb9d7832eaf6d2e24658429826ebda8266be34009069a6bc61aa6b8621932e4caaf8839a11d6d7333ead71bb1cf4e1886ec333faaf3368aaf23176ebf01e842606e6ebb21caa19badc68ebacc8621416c0f15fac0dbabcaf6baac16e06f6ea703286fa14a6ea303785920576e9f1099719af6ee9eaf68656196a101af6ee9e839866eaf66e9f19c8676197a0d5826ee9e826a09219eabd9826c6668266e9f8cfa0a6198a365ba6cf4e18665930c89fc92f3cbce9646e9736b8d76a376e930c08355ba3e7aa077a529ba2cc1aba267c39f0a9eaba2cc2240c5f0f410a751121d1d241586263d390b9119c22e7c3848634e8d422e48cc21196e870ca89e5ba0c06a3978af6b9fca6a2786e7b05d85e5b9dc696a966e731fd87fa0108e321564f533d4861db9bc3264df6e6b07ba6e9b99c3267f26e634aea5663214b7b080a5664ae90c63e18b79011c04601482457c3c4867c35f073359f0533ac29a33a41373428135704c4b67044a5333b8a513cacf223ca6be7362abe5834cc1a8346807016a805accc482acc539f259939db97c3769d24a7f3358a7d97accde97a6937415a935936c49a9366dc3b708b4db96cbc66e768aba2a90c5b95c10e6455b634059b61690c20207f9a4146bc20246b8b75a06c00a290a819b94c6d6b1f86c9826c66a826550b542811264b6d97a85ad961456e4f27589ce2d65937544811264d6e4b3edae39b91d0d25b06e43012805627482462e44f773a784e23dd67df2f7a7dd28fd03a28f6e3f2d68b522b48c01b8ec2322f5ae372b48b95b8ccbba6c0673f36fa73d281ca063166e2f0588f124d26e2b2cd8b222e36e272c58d69a2ed27e4cd4c870808b7ba2e8c862de6e233edaae1113c40a1136ae32b48bcea3a68c32b28202a30444f07f844d1e8c7a2ab86e1f2569275b86c99a0fe8449b85ea023c155af56ba751b84c32630e6ddf069adddb83c0360168355b82e6aa3198cfa9756e073a6a57db80c6468986dff01c8e761366dfb02b8365b7dc6768a56df33aa8a1db7bd27247767f3316a7f29aa6deb02b8505b79c2e20bb8bde0966dd3342834ab5c43074158c260c083069f0add1b78c4be12d88bdb77c2e20bb81fa2e88b71b76c8c610f6dd715bac7514fc3a214f6d6f12f84ba249577f2faad6d))) (q (q (packedGroup 5 0xab0434f07e8daa4368d7a71b98aaa1a9bea6dc9b226f69bc6303840a41daee62b2ad15096c13a123814a1ed977e34283f223788d20d3802a00b803207480ae02c82e20bb8bde30f825a1fd90da3384d1f410a71d338d02a6b49bea6dc9b226f187c6405a45a83b8af69174c3f052848e1ed977e30f8c7395d876d30fcd0a052848e234834e00a83f202c8a321ed80ae4d28a87436996928cc16a1558ece2ae489f064ae510d3ca3e227834e3878e1a123814a1ed977e342813ab5183f20c588d22379d460728366010804e30983021558ade6ae90da3728da671b996a370934a35a90fe41b90862ad8ba2a9e8a31227c48e23788d20528d0a0fc834e3888e1e38687b65df813ab51831675181ca3a48e863a38366010804e30983021558ade2278ce22a182ea09682ee06982ea07e8ade3728da635a90926ae8c3e270893e31c8d7e3cb8f363479aae2ea9a9d3cddb422ea9b51347c40610e9182462a5664888d1d3cbcdca38eef1e6c84d1fbb99fd6344e78262a4c7331c977a5d396de5b597c9096dde225c87a20964c3f41b90866ae8c3d338cd0a0fc8302309831623488de3728ab22e88ccaac98da635a906e421839230fc9c224f8a3228fd0da5f24a3335f90da62a83fa28c8a3e46091864c488aaa5b8c6aba59bb9227d8263cb434f12388de0528d0a0fc813a1ed977e34485120d38a3a2ae8ece2278c260d9489fa808dc2609af12b22434f12388de144814a34283f204e8366010804e3098302115893e0e4848e05287b65df813a3728da6234855634283f234483163c1889e4d28ab62ae8ba232f96fe0d381a60b886d2b798756431ac8a338af2d0d3c34e5bf4b6f43498b1227cf063db8aba3ce8f3632c8d690d3d96a372af160fea9b1089c14a3c18b6504ec13a072c4b212d8e3a38a814a1ed88e63c1934a500413b04e88e6751413b052848e94e813a95588d204d834eb5a82262db90da072976a5d295ca2279781072c48e052a53a04ea55604d834e08990dab5a8d960728962255889e69d41cb123814a1ed977eb5a813a069a53a95581360c5834e30f82262db90da0fe81ca31a843a460922e3479aaa6a68aca227a18269d4d1f123ad6a23482262db90da6c5a4ce089848e436ad6a6d9889f25c845712387b627041cb123814a04ea53a95582262db81d207280ea11590da12388d204d834eb5a814a1ed977e2279af26a695caab19b3d227c3fa052848e1ed8c3e23481360c581a6b5a8d9210b9182) (packedGroup 4 0x237813a07288e6751834e0c587b6052977e09681a60898d0ab5188d20f098a26f59b6a6f997c21028aca3038d82251843a86091810f0c48eaa2831606983c26249b0a5ec9b5a102a4ce364894610e919248e43c3123aa8a342814a1ed977e07483660108ce20c5900e336aa0a270a53293193827e6a92abc7434f0528d0a04d83f20e0a555089cd0a12388de239aa86654993e65896fa63b991e360832e9d78946101821f74792e102ec14a12387b60bb8bde2fc82e207e88e675188d2237825a072813a5df8d0a087a79604d9fc60fca486a368da632e83820d380ba43faf2213f8b6600b82261088e2e38c8ec22b78d6a431909102ec0ba4d28556152874e95d86d102eca8e31c80baa6486d10d3d7ea35e9961087c14a12387b60bb8bf20b888e675188d209681ca04e977e34283c20d3821e78282123389aba78b80ae3568456b2d995d115c6263878e2e3c1934a657434f0d38455338c556b378a310d3c25a23788d21ed848e05282e207e82ee2fc831624f834e338989d36ac3021084d7b64198ee5b5991d338c1faa31af1d0d3d8a26c6ab3e6da425b04e8c82072813a123814a1ed977e751825a0e0838a95582e20bb8bde33183860e3834d30fd016)) (q (packedGroup 1 0x123aa8a6b140bb12388e60729d4602e81d26ae848eaa288d2096813a05287b65df82266f09af25e698826cf90e66ec4227123aa8a02e81d2) (packedGroup 0 0x13700a80420d9813502ec8de02e825a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(6,14315832778760),(7,8353908593595524),(8,16317984118956),(9,5857004023020260356),(17,11979107934351),(46,13837624750737),(51,1117832875043014326809),(52,7658584886872641543),(58,7085755747341444),(74,9293627408785417),(75,548755403131451269745732),(77,7472923698868871),(88,13766483845257),(89,2994939625224729),(90,26757124263),(98,8811378329066123),(99,3500503850672786564),(101,2310156276534588028047),(102,16105769883291),(123,27425579149),(125,8636282449259699),(133,58550957),(134,14321486209675),(135,6146150981033273356),(136,3500961728144154244),(142,3500961729889246852),(148,14179607584911),(149,31333126341),(188,15349725355693),(190,14534585141962771),(193,1206513194335985204800147),(194,64317079),(195,5840788570236004868),(196,12252775786643),(209,3843905110712587398),(215,28501422229),(218,161565),(228,42024595),(229,6838365632402564),(234,37587527688),(236,86580),(238,7257891174359055),(239,31855302285),(266,19524392069132),(271,32125832847),(273,19657937923086),(274,19662106279450),(275,19661701529105),(276,10071464107322385),(281,15489853898385),(282,21516596374),(283,21516596366),(284,21516594318),(285,21381065870),(289,8988394725660298),(306,14041897835146),(307,10277415978813956),(308,10280715588489253),(309,20075359784997),(310,10280715587439108),(311,10280715588487684),(315,1792600738799421035654),(316,6838640511356036),(320,32140282028),(321,12392635386500),(322,15692245061797),(323,15691170269828),(324,15692244011652),(325,15692245060228),(328,20914221897768),(329,24754742676520),(330,10351220965264902),(331,10351222039006726),(332,10351222040579590),(335,17548075163271),(337,10281883819592205),(338,12530342776454),(339,15829952975015),(340,15828877659782),(341,15829951401606),(342,15829952974470),(377,10488934797694474),(378,10492234943715371),(379,10492233332577802),(380,10492234943190538),(381,10492234943714826),(389,12805221734026),(390,16105367754923),(391,16103756617354),(392,16105367230090),(393,16105367754378),(424,1885176834432374691853),(425,32936921749),(428,10316862840661522),(475,31870799016),(488,4258025584266135697),(498,25411275405),(500,10770410850248210),(501,10774259678341171),(502,10774259140945426),(503,10774259677816338),(504,10805801917634588),(507,16105368540813),(508,32935078037),(509,12806297577106),(510,16655125670067),(511,16654588274322),(512,16655125145234),(513,16655125669522),(550,4472477100292630),(551,889468282378725302015620),(552,4155541796699674),(554,24202299093072),(558,16998722261159),(565,32928518309),(580,20553712293904),(581,11842739051140),(585,25282045098),(586,5660817893913029149),(626,970295056324728999942),(632,11406618723912196),(633,11406619797654020),(634,11406619798702596),(641,7755433908709509),(642,4132521344844763269),(644,15696548434117),(645,14595962014340),(646,2106899606564699736713),(647,15696547383940),(648,12389946041485),(652,1995876162727504056454),(655,49692),(657,15833181032070),(659,28875220335129),(660,572496795310984970644500),(662,15421656855129),(668,2183407246257721926),(669,5911824375046506504),(670,491939214894152359094280),(671,1071787896534284404744),(672,31856088719),(673,44089896),(677,32132126375),(685,15970888681608),(688,10387031881973294),(693,8318657663932555),(694,3212344186721561108),(695,16108059989642),(704,11688643994617868),(707,12942929381004),(710,4511953607518947994),(718,15693453019789),(724,16245767637132),(727,16448427742887),(729,15969947823752),(731,17475984998942),(732,11757088458443790),(733,11759150178276366),(734,7448935515048132113),(737,9859943408871432),(739,16383207118022),(740,14321487285390),(741,16383207117966),(742,16383207115918),(743,16383071587470),(755,8177645568496324),(773,19257708261896),(780,11970670340647492),(781,11969020535539732),(782,11970670340647444),(783,4402138080173124125),(786,4511953607518925965),(789,32805067465),(790,15147331848340),(791,16796599294612),(792,16796599290004),(793,16797136160916),(800,108713),(801,6026879402484973073),(803,7642263195390348310),(813,3908838338076685),(826,13766481484425),(836,14592729737758),(837,16311525660298),(839,2183830766005546516),(843,7786519121491432474),(860,25140739726),(874,12803069782666),(883,24202299088921),(886,30256771280),(887,15491466895520),(888,30256771232),(889,30256767136),(890,30255718560),(891,25028546304044),(901,7011619336587609122),(910,58813494),(964,61182120),(965,13766485398046),(970,1071842010579858380314),(971,47759926),(980,13973452838538),(982,31869458603),(985,2236333553466789681826),(989,8354803970560677),(990,62232748),(1001,4602202692574348450),(1009,34154060974),(1010,16448965138058),(1011,16317842282664),(1015,33752991924),(1017,74784054865502219011070316880934038),(1019,17548478867635),(1020,5280754788997532676),(1034,64334004),(1035,191301),(1037,16383207119558),(1039,31320526473),(1046,4169151857939541654),(1047,8952115276639382),(1048,6054435633689),(1054,31856872077),(1058,8847113526539938),(1059,17271987721866),(1070,34291182830),(1071,34274623647),(1072,66974958),(1073,66972910),(1074,34290130107),(1079,7009925527627107332),(1080,203625),(1082,34291150495),(1083,7154040715702963204),(1084,6556823552086183),(1085,204595),(1086,7298155903778819076),(1087,26488164517),(1088,7498148007314492438),(1089,208749),(1090,221977),(1091,7588219999861902358),(1092,203529),(1093,207625),(1094,969825588630150713860),(1095,157479),(1096,201485),(1099,156453),(1101,199439),(1102,8847524773337796),(1103,207631),(1105,146193),(1107,217873),(1108,221969),(1109,7516303143849202714),(1110,32677140652),(1111,203541),(1112,204565),(1113,207637),(1116,416278973473437990789640),(1117,16317309628629),(1119,199475),(1121,213789),(1124,219933),(1125,221981),(1126,147229),(1130,219935),(1131,1016014860589587770385),(1133,201509),(1134,31332585639),(1138,32946899093),(1140,66942647),(1144,17486885510315),(1145,2051487103507484191878),(1150,217901),(1156,16447085301389),(1157,15489718099083),(1158,203571),(1159,162573),(1160,215861),(1161,10878301227987988),(1162,4263158245247005),(1163,211767),(1165,215863),(1167,6626916073285685),(1168,211771),(1169,213819),(1174,204605),(1176,10281885027553317),(1177,32944540840),(1178,32945591468),(1179,204607),(1180,208751),(1181,5118802502559740948),(1183,201541),(1184,11442425605167148),(1186,3419217028459528),(1187,208709),(1188,7444245549811274778),(1191,215881),(1192,217929),(1194,213837),(1195,217933),(1196,195405),(1197,170769),(1198,211791),(1200,217935),(1201,14588969297037),(1204,45774809096),(1205,215893),(1207,12005850408576020),(1209,7444104811786046486),(1210,4582072343223623208),(1211,295536007888346133676176406),(1212,7083676930625537058),(1213,7281835314229838882),(1214,199535),(1215,208745),(1216,215929),(1217,201581),(1218,10281334063778325),(1222,6133923488812677),(1224,10492441102145579),(1225,20217631100425),(1226,5911824444034418696),(1227,10770410850248213),(1230,16862759955090),(1232,8527011621721739),(1234,8174891275718697),(1237,16861283309733),(1238,22279762250253),(1241,10492233063878159),(1242,12530075127439),(1243,1137056932795525645),(1244,32139233448),(1246,12885122301066798),(1247,3100489518952980),(1249,19523452548121),(1250,10915890115400214),(1251,10104245042033684),(1253,8248834910931601),(1254,1750498381620848652),(1255,4085449005219357),(1256,1588262417285523468),(1260,1100922582257641997),(1272,16448426692230),(1273,4204719950711295108),(1281,27431622765),(1326,1958386648694261035017),(1331,7190413071374861),(1335,1589271337288258829327),(1346,1958963672396509229577),(1350,3717100012785647119),(1351,1847777953493333319689),(1352,4829585862192536068),(1359,16448428265639),(1360,15691170269833),(1376,16860476166309),(1393,7895888309823512),(1394,8322989976095),(1410,6132957785691273),(1415,3608941865172476425),(1424,8988401584932002),(1429,3416945662898710),(1460,12528158519831),(1461,4261370867760654),(1489,18492127991824),(1497,8989226218652834),(1521,17484843630620),(1526,4757210232670917124),(1534,34291176167),(1544,31317904009),(1545,7858231926919209),(1546,31870767271),(1549,12814753958238252),(1550,11759150178277902),(1556,19662107328025),(1557,8322178365977),(1585,15828877659791),(1613,3608800588128596489),(1625,4758337232224129540),(1629,4087236378506265),(1631,1884816544813447918101),(1644,6063270977096205),(1645,7048710435657769),(1656,34150111276),(1657,32946890917),(1667,66699292),(1669,10774465836246546),(1670,10351839440555526),(1674,553440190310051436833284),(1680,7259953953513999),(1681,16036111405223),(1686,34150112302),(1688,10492439491008010),(1690,6836922257054852),(1710,6836922257056388),(1719,6836922120737924),(1735,8952248132747318),(1740,3609436380869979679),(1742,34282487967),(1752,7471884842333237),(1760,7191378381820492),(1762,14183645126737),(1770,151333),(1780,8988468927568942),(1789,66699385),(1792,10523706583435789),(1794,15829818757287),(1796,586198478063903916389377156),(1797,8318859921670189),(1799,15691170269837),(1801,12942922030729),(1803,16034767653517),(1804,12805221734029),(1806,16309645560461),(1808,8318861535430701),(1811,12004201134830612),(1812,6058736368154),(1814,5922471102452356),(1816,12185801661065),(1821,66699384),(1822,4582214040905596432),(1824,31865277069),(1826,4295778346932706445),(1827,32123213455),(1828,4830008420404043277),(1831,12389946041479),(1833,10774465299375637),(1835,10527006193109508),(1836,12530342776463),(1839,4263158246816281),(1841,4131889198145559180),(1843,16036109831814),(1845,30254925972),(1847,2960001043836194324),(1852,1750639123142818329),(1854,4295601049061874729),(1856,7332188635869841),(1860,2180937797416389270180),(1865,14042764149807132),(1868,66962079),(1869,8316453928327717),(1884,8034223312409220),(1885,13424099674761),(1888,472717057570163450450948),(1890,17485000443537),(1892,30251779729),(1896,16248049338001),(1900,32808217284),(1902,16248049867459),(1905,2254761084115815012924),(1907,61179560),(1908,14594748772981),(1910,11758256690336270),(1912,49102489),(1914,59091609),(1918,32928516757),(1920,45656336921),(1922,23529860241),(1924,12393307523721),(1926,27425327757),(1929,16447756654218),(1931,41759897),(1935,30255718093),(1938,16448427479207),(1940,32140284584),(1943,7508591935836805),(1944,17205013863066),(1946,19661164658193),(1947,15421656838740),(1948,8316454708729381),(1951,10280715185572361),(1959,5922058382938758),(1968,10492233734966797),(1970,1876493624525753364),(1972,9859944751049745),(1974,9857678894709273),(1976,9997661133616145),(1978,11422413334),(1982,3697732239499279),(1985,23376050819604),(1987,10915477798539807),(1989,4023837646518253609),(1990,8949356814429200),(1992,16385488820896),(1999,66974966),(2003,6204150893272584),(2004,4601426638149596299),(2006,28498258472),(2007,174873),(2010,4087720769235988),(2025,1996074744839839223940),(2026,24603868814),(2028,17556665624210),(2029,14594749313140),(2031,523249332865300922278940713),(2032,14252096446097),(2033,13696690890888),(2034,1659510221278818836),(2036,9998689912501260),(2037,10844765995952660),(2039,7471475747514896),(2040,4187377981426866377),(2043,7933291039),(2051,25146769567),(2052,4087232486191633),(2053,19661164658202),(2054,11016496292491),(2055,3416945937627673),(2056,29710172319),(2057,30241013390),(2061,2887520679655385105),(2085,3212766672973224491),(2086,8316454739974189),(2095,1644936749329871821354),(2100,2309849961116699009165),(2128,8385307065737775),(2144,14537478889829919),(2167,14038137640073),(2168,2143215222108878561309),(2186,6907772013666340),(2196,4185192351471292457),(2243,4258729891902815292),(2246,4257672983957496877),(2250,4403828865614538797),(2259,4041782090467950643),(2268,8316454739934253),(2270,2254040225876890908720),(2289,12252776573075),(2291,14592727389828),(2297,8316455009966139),(2308,3357094069227513374),(2325,2180108711771348426797),(2328,2253678528049456635916),(2350,10280714513697284),(2351,16654588274325),(2352,24603868826),(2353,13012184418957),(2354,4602480243282624154),(2356,25140739734),(2357,32944540872),(2358,15491459523215),(2359,41756302),(2360,16454885153966),(2361,147225),(2362,19734307548168),(2363,17557202495122),(2365,59087561),(2366,66968763),(2367,7930735816445070),(2368,15489718391438),(2369,16383207117454),(2370,27836912270),(2371,30253355662),(2372,5957172802373644),(2373,5984022775561750540),(2374,181021),(2375,171853),(2376,185097),(2377,174877),(2378,14591656800300),(2379,15147331818117),(2380,213845),(2381,8425243860378778),(2383,4277481785309874312),(2384,16454879108267),(2385,12186336434820),(2386,15489719176334),(2387,16935246204054),(2388,15491462938769),(2389,3500891359399975558),(2390,13766475698716),(2391,16311526184591),(2392,14177456418831),(2393,211743),(2394,10351220562611727),(2395,59091616),(2396,16455287541928),(2397,62246604),(2398,16868813678772),(2399,15696548432516),(2400,4439367835568381575),(2401,6579273772360041506),(2402,6239472839890052),(2403,27295045803),(2404,1659510224232135193),(2405,203557),(2406,187173),(2407,26486067365),(2408,31871062732),(2409,157483),(2410,17205151229075),(2411,5694700168414243341),(2412,4848197706489269252),(2413,16317171194027),(2414,203589),(2415,166669),(2416,207629),(2417,199467),(2418,199463),(2419,28506688165),(2420,10703685445507112),(2421,27432946341),(2422,28942315827734),(2423,3026854009379786600977),(2424,19252876425753),(2425,30255718605),(2426,2995972832768534),(2427,201515),(2428,4602202692570930850),(2429,32130567823),(2430,184068807210786622028647428),(2431,26669745723432),(2432,20553712293928),(2433,8847524773337740),(2434,739295614441812929553),(2435,32808217236),(2436,13654909810397200),(2437,24202295917081),(2438,20278834386984),(2439,207685),(2440,32931145362),(2441,8354875116201114),(2442,4277449768890374298),(2443,5478104348126879245),(2444,31871031461),(2445,15693453019797),(2446,26488166565),(2447,203559),(2448,34291117679),(2449,146201),(2450,16448964613770),(2451,22280833894933),(2452,13665638520768556),(2453,1182643179879544151153284),(2454,59091664),(2455,11978433175173),(2456,9893138809500692),(2457,20278834384912),(2458,30252831392),(2459,4241209726855632538),(2460,17487424769198),(2461,31871060013),(2462,10527142423055887),(2463,12003921557465096),(2464,31319215759),(2465,20493313791503),(2466,4313722513733011596),(2467,20141395433512),(2468,8529765377337492),(2469,31870771879),(2470,7755220623109253),(2471,16797136956100),(2472,31871062700),(2473,7754883347613836),(2474,16797136956052),(2475,2198555448270330287631),(2476,14041897310852),(2477,7190004537305741),(2478,8989294401258658),(2479,12047425023121),(2480,14321487258247),(2481,215833),(2482,3419217036325384),(2483,30252806801),(2484,66968779),(2485,16035842445477),(2486,5047132827281795089),(2487,4263154077150216),(2488,8326472806934),(2489,8326479624729),(2490,4257037183014418961),(2491,19252869607958),(2492,9857681303284753),(2493,8989020060222626),(2494,7444104398663094806),(2495,8989225404423842),(2496,30256742553),(2497,6128983214411520585),(2498,17479751463960),(2499,577218187818277337052182),(2500,577218187818277337054742),(2501,16039743163012),(2502,3500503712831706249),(2504,8423450695245967),(2505,4263158238950425),(2506,23380884732441),(2507,29711496882),(2508,7982875949593),(2509,34284598967),(2510,4263158245243418),(2511,8811239547181722),(2512,9997656972077073),(2513,9998691797842457),(2514,3099870775226902),(2515,5119331988141257753),(2516,10915271640109599),(2517,2898338761752725707290),(2518,11548799724179985),(2519,23380884744733),(2520,66974903),(2521,9857677008317457),(2522,19253272785428),(2523,4367839247170372770),(2524,5119331988147550746),(2525,3393298928511825045),(2526,7982875423254),(2527,34146939476),(2528,28501406325),(2529,1894291770786889143430),(2530,11056628142729757),(2531,56512227336),(2532,38258616328),(2534,37620036104),(2535,7048438627709449),(2536,4294054382359633578),(2537,1659437721558722568),(2538,15147331820165),(2539,4265431901944345),(2540,32946874533),(2541,38133316116),(2542,4087720777101844),(2543,161567),(2544,2273371085609177016470),(2545,32676104360),(2546,7367300252774537),(2547,5921439235773062),(2548,8318658069502604),(2549,7048441742037636),(2550,2183831177381321289),(2551,27835835019),(2552,10351428197436934),(2553,1965296500801282052),(2554,2208537054542600690842),(2555,1803166914215944196),(2556,3970782161138690180),(2557,489323741118994167041690756),(2558,17273063564946),(2559,2093475991198667276),(2561,7755433902163608),(2562,19657938711054),(2563,14045259307658),(2564,5138402540597580826),(2565,14041896262276),(2566,139709477060155108477997420683272),(2567,14595962014345),(2568,11757088458445326),(2569,3825393997332639263),(2570,7754883076790411),(2571,14321487286926),(2572,794379633266530567841919496),(2573,5064866169173584910),(2574,32944015572),(2575,12389946037892),(2576,7047339814490758),(2577,25140472974),(2578,12709063000365100),(2579,1025761566907089049640),(2580,16315023723157),(2581,11839786261130),(2582,7514824228755220497),(2583,1116585389422719347036301),(2584,16245767606917),(2585,66958011),(2586,66972859),(2587,12389946035844),(2588,3609223354269110916),(2589,7047339143139972),(2591,8177644761352201),(2592,8847524772546700),(2593,2143865151686605611144),(2594,30256763552),(2595,1117092803933618056209),(2596,34283536543),(2597,7189451021032068),(2598,813100675710062962705),(2599,15147331832453),(2600,15695473642125),(2601,19670831480345),(2602,17555464754318),(2603,19251257944081),(2604,8600133714397829),(2605,6413607321012278),(2606,185157),(2607,38401764895),(2608,3085761198472155640849),(2610,28507736741),(2611,1792492405704369972356),(2612,22967089928777),(2613,14595962014349),(2614,16995225774216),(2615,3811453721503374023194),(2616,16454879106703),(2617,5984022775292516881),(2618,16383207118025),(2619,11839114910340),(2620,8326479100442),(2621,4402844521231054901),(2622,64343732),(2623,32944525492),(2624,222820870163334133048680972),(2625,14041762306697),(2626,8424486197076111),(2627,8597925937834525),(2628,3825679535355226653),(2629,19661701529113),(2630,3536461239548154380),(2631,1163827537165161588665478),(2632,19670830431773),(2633,8527493062551195),(2635,16313948932740),(2636,166693),(2637,8987851014893218),(2638,10068163423644689),(2639,4902701255539038216),(2640,5984586550283089420),(2641,16455819415183),(2642,17548748612762),(2643,8984959291058842),(2644,4602096380721852066),(2645,4367909821669803170),(2646,4422058708693517474),(2647,15692245060237),(2649,38267547167),(2650,34290114223),(2652,45138476),(2653,4060994891174455437),(2654,5922471102454409),(2655,16103756617357),(2656,14818671324571656),(2657,30255718603),(2658,31854778021),(2659,16447085301386),(2661,11841933744778),(2662,55984273940),(2663,58808364),(2664,242097246661044954162793476),(2665,1659439783545677832),(2666,3608941315416666633),(2667,4295672793815668390),(2669,3176173414194881038),(2670,38133316108),(2671,15966585308808),(2672,156459),(2673,6415940951764020),(2674,2236207379969595496098),(2675,8316454338644108),(2676,8809037428513434),(2677,10488935200347663),(2678,12528182637079),(2679,10315903189158404),(2680,12006270256068668),(2681,16103756617349),(2682,16933634019990),(2683,1749511779584326164),(2684,19253279076884),(2685,8177439543233672),(2686,10278584881795109),(2687,32946903764),(2688,8213862748890262),(2689,4439755275993715350),(2691,25279151761),(2692,185125),(2693,16860476164740),(2694,16860475116164),(2695,4401504215877573157),(2696,6626779440683053),(2697,8809037427979403),(2698,8316453904472613),(2699,4403688128114876458),(2700,17484860682810),(2701,7189454645172868),(2702,66972893),(2703,150285),(2704,1071571583011992658964),(2705,4060605176832922758),(2707,2003297547340237325),(2708,8987851014889122),(2709,8595168697018909),(2710,16310720350852),(2711,159519),(2712,6626901952850463),(2713,14248461811354),(2714,9859949053882897),(2715,30252810385),(2716,66974937),(2717,19662099986969),(2720,1154492871116856560265362),(2722,30251761809),(2723,15491464511633),(2724,4264467271268889),(2725,47235636),(2726,496791068624948602080260),(2727,14041762306692),(2728,13353363513988),(2729,16311526185131),(2730,4263158111562269),(2731,34129113616),(2732,34143793736),(2733,17478937788980),(2734,7467409060409878),(2735,23529862289),(2737,25144941216),(2738,8326479101469),(2739,7259957204163206),(2740,38156924445),(2741,28642218644),(2742,4041781941739218973),(2743,7895964702025872),(2744,31998188233),(2745,29711496874),(2746,4403268670215762066),(2747,4403268670215775896),(2748,8529490094680212),(2749,7894171539812496),(2750,30256771261),(2751,32946903732),(2752,7931145443436184),(2753,27417975433),(2754,19257700396052),(2755,34279880367),(2756,14045251968653),(2757,17555470255266),(2758,4403688948722071564),(2759,7614145052117161),(2760,7188076619407896),(2762,4602378477791957157),(2763,16310720352421),(2764,4313690213694644879),(2765,1118157804029904972317),(2766,1059528670044518597546015),(2768,63822540),(2769,16448965138603),(2770,16448965925035),(2771,12426413599896588),(2772,2309849960698873192589),(2773,4602378615635663013),(2774,1718686775082345053712),(2775,3357022183539633716),(2776,24474890292),(2777,28501960856),(2778,12392635386509),(2779,4258024414549932077),(2780,3068228997557279244),(2781,16317309627028),(2782,32930621093),(2783,2355930438593145549965),(2784,8811240487490714),(2785,16309645560457),(2786,17556679805063),(2787,31863169677),(2788,8316453928336429),(2789,6133165420781190),(2790,3392910653373043239),(2791,14387649782409),(2792,28494080647),(2793,7297072978272909),(2794,4257390680305859117),(2795,2208609392785905769614),(2796,7048439730082438),(2797,13767024890412),(2798,4185967232828887085),(2799,16447354001037),(2800,14038541081226),(2801,2253679091003568709677),(2802,66968759),(2803,31863166629),(2804,31326309001),(2805,2180937797416389269156),(2806,23441402243084),(2807,24603599502),(2808,13237654827085909),(2809,1071499419310914807825),(2810,31328406153),(2811,4259470416373979850),(2812,32140282060),(2813,16860746704530),(2814,10068163423646225),(2815,16860072462989),(2816,5857215541300956164),(2817,5921439236297348),(2818,32945576116),(2819,5263905602373962253),(2820,10316525698324524),(2821,14321487269511),(2822,10280714513697289),(2823,64345780),(2824,16103487917711),(2825,29975465615),(2826,10277415978813965),(2827,16447352950415),(2828,185127),(2829,10386619027722280),(2831,16448965138063),(2832,64325300),(2833,8104867203993222),(2834,3500680253165605508),(2835,10351839440555535),(2836,20218434833935),(2837,12674015933009960),(2838,10492576929961482),(2839,31870785736),(2840,10351222039006729),(2841,10492235614279183),(2842,16447352950406),(2843,20149715357199),(2844,16105367754383),(2845,10351839440555529),(2846,31869474987),(2847,16310719302276),(2848,17479218785320),(2849,5279945964522577421),(2851,34150109224),(2852,10699422285438477),(2853,8809037422996115),(2854,32528492181),(2855,16035036089990),(2856,17553723324064),(2857,7931148401453188),(2858,12530342776457),(2859,4006810749039628455),(2860,15828877659785),(2862,16655125145237),(2863,16797540657860),(2864,16310720350869),(2865,31327604873),(2866,16866917567125),(2867,30645766805),(2868,5639274757897742),(2869,31863169707),(2870,6132957785692809),(2872,61165731),(2873,61182147),(2874,16860475116173),(2875,4312736524929407112),(2876,64317603),(2877,1951464593711159725300250),(2878,2254762346145781944873),(2879,6626779843336235),(2880,14256553936849412),(2882,34291178727),(2883,31870799048),(2884,15491466895049),(2886,8354461990884038),(2887,974433967462144446370950),(2888,4259468213047351978),(2889,15489718126728),(2890,16455422024878),(2891,34291178707),(2892,6019593968912179726),(2893,1921998830070982023740),(2894,5984022706571452940),(2895,30256766665),(2896,151309),(2898,16315023724741),(2899,7189385120389764),(2900,11971017158466121),(2901,15212150611629),(2902,11422416409),(2903,7261744984531480),(2904,17281526635188),(2905,16798347274957),(2907,49378979),(2908,15146926024837),(2909,3970782161124006538),(2910,12874882309805),(2911,8105005583781510),(2912,6133578140294794),(2913,5119330268141073425),(2914,1447738415061084537103364),(2915,7930873116138550),(2916,10281059185871364),(2917,2032986140179483142276),(2918,8072368135432852),(2919,9997661137811994),(2920,14588969297033),(2921,14596633102989),(2922,3500503231390880388),(2923,3098358543817736),(2924,31869458595),(2925,16311928313499),(2926,31870273708),(2927,28642218677),(2928,2190162296868879030412),(2929,3100283361309204),(2930,17005580499157),(2931,15829951401615),(2932,15146926027397),(2933,10351839844781577),(2934,16448292736655),(2935,1578896606171799883385869),(2936,33065617046),(2938,12392635386517),(2939,188199),(2940,14595424340612),(2941,4257601499295926797),(2942,14592731589266),(2943,10281334062729737),(2944,3392699272799476261),(2945,16315023723140),(2946,8600133716494996),(2947,24201998485),(2948,6128983214411495961),(2949,4205392174315557014),(2950,19661164658205),(2951,5118802021523403796),(2952,17551303479983),(2953,2309849960703853933709),(2954,8390194910039181),(2955,1847850863912619679785),(2956,7260500635446289),(2957,16383207119502),(2958,16383072362129),(2959,2180758780640098328716),(2960,3754291962547092624),(2961,34131198488),(2962,17551303466641),(2963,16247378249356),(2965,1848031001423823249929),(2966,13760026944017),(2967,3100011436192793),(2968,14538715573272081),(2969,1660319603168655897),(2970,1116363161968707930176017),(2971,1588262005237888025),(2972,6556824359492775),(2973,16310720088708),(2974,10488934797694479),(2975,5840366358307803652),(2976,11407241090701833),(2977,3626084677652035414532),(2978,32943220404),(2979,2033040182066650876460),(2980,12390349482628),(2982,17273598859435),(2983,3680994238812662285),(2984,7048372756222596),(2985,10351221367918095),(2986,4830535838628321796),(2987,2473829706062095981060),(2988,13011110677124),(2989,13010976459396),(2990,32927468164),(2991,4830008073718340106),(2992,8529282855940756),(2993,17273598334602),(2994,4263158245243404),(2995,5922057710013572),(2996,10386271933336068),(2997,969825696179090625028),(2998,6489025786398395913),(2999,2180108500527685335080),(3000,1750498388071954961),(3002,41759374),(3003,7049266503930420),(3004,28367202948),(3005,12805221734031),(3006,30112018996),(3007,16035841395332),(3008,16035841395337),(3009,58812468),(3010,34272788020),(3011,17548610459295),(3013,30106251806),(3015,30112543286),(3016,1995876232958808756356),(3017,2189837474263777497224)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38333,get4 s38333 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38333 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x45b918e4ca84460eb92ae6c081fa33b8afe9779aee2b1a4fd293d76e2909af63649152009985a3cb965e0dc928a6c54a4355c802661691524c79b0e3cb965e0dc8ff65db8c566bb8cee29083ae0c5a60e9e69b164a78a4d290d572009985a454931e6c38ff6315976e0fe8f2e597837245aa6c69599316a4e84469859b0207e81fe6c5a54a2f49a129838a42a1080094c7d76e0fe8f2e5978372362832633783ae45a916e9b1a566461a5324c5a93a289a74230da6166c081a66bd89da6c58ad23678bd22d351535db802661683fa3cb965e0dc8ff655c91524c79b0e0c98cde0eb916a45ba566461844609a8a254c7d5723fd8ba2100a65a6c551535db83fa3cb965e0dc811209f82726bb844646791862899b0e1008c566c59af6a30a60d289cd8a0c9842d009e8c6a0c81fa3fd9572a649b1628982426848026100cbc62f0a961009cf2e5978ce630a976e50e943298593124c5931e4a7a6c6454a79a6bd81ae0a3828a1df810a04480fe64280260ffc3220ec40274aa918635f939aa16a74239b89e60ff84020094a273cb965e6c58ff65db95726c0ae32916a6164c5a6c6a5b83162899af6315a8ad289cf2e597976e985931e45493124aa930e4ae81ae2b2a942b4c9dda0a289da2899aee03e8cfa2ac696f3cb965e5dbae3298593169b1929e4c492aa4c392ba6c08ff69e69af6a509dda2769aee33e8c619e6cff63cb965e3158da29e668333fda832a5ba8c5a64c48a95b696f55c9c6e6b89db298383162768d9a33da96e462932a9b19b023cb965e3768bdaa2be8ae6bb696f5dbaad29835c6f1059c6d977cf2e5978a2628d9aee33ba5dd4cad18e4ab918a4a78f2e597976ea509af63159aee33b81122ed9329a50cd9206bad39a31db0e4009b21a0cd5726c5a832a3c9b0ea319ae25db8f2e5978d7e33988aa4c5a6c6a11836e9bb68c75db8f2e597832635f8ce622aa8c64c468336c59572a3c976e3cb965e35f8ce622a93169b1929e3fda9426b8a96ea649af6315a79b6bb81129e6a831a64d76e3cb965e339aee1a5bcf2e5978ce65db8da2bb89af5a50db16a118cc6a5069636bd8c566bb6943a1aa771a3ce8f22f19aed124c49268f692b4339b253cbcf2e6c990ce6c869032369909a3ccbc2b8ca50a6bd68c7a66976da30c3169d04f2f3cb9d3238e687b0fe81ae2eba901a0ae4f66bd4f2f3cb9b165db985a0fe9dea6c388de69ba8f26c868033ed90c17f4c1aa7f467bf19aa0019e5c22a35c58530dc98516c1e7be6c167734349b25976e5da46267572caab119c7ce92b8567033a9acc99bcce66b9f667b105908624c4f373af8f261c58f354d9e5ca971a56a37f936594ec52ab0c8ef593cc3fa080adad933cda227b8b494e6c1aea509399921c39208e645f039874e152645b2ff8c56300645306081e56d8db6269f58438d498418e5d0166ee6393612a3534019016626634781882627df584340098418c1e3068865d8319d8e76760631f194a3158c2ce1ab6e630789686428185fdf7f7900256a4b7f9e09ad24059be92b7e5362df8add87bd1d2ba6ab4642e5e7387baa2a79ca3d187be3328d9863a8c758530438cde93a985186bc5ba9b561ab01884f2a8960ef37090563328d567cf5f9b362a7710fac5aa73343cb0fa83ca3325d470f6809617282aeb015d1f1bf8f9971bc48a11b5bd73d799d16ecc0960d95b5b259ad9d241c406255a9ba24181a6b3f5b5754fad0a1535b4f41088a16cfc98ea45a7be6c252b34ac90a56c2c406253a7556c1d076254a755240d07625584062405af3366a52eb29567b99e93651accdf238286b21375593add8c669aa8b4233ea8a1542c74e3b398c552ed4ba542811a043959152ed4ba59e5aab3a38a1d6a6caea29889e1284ca8e2845a3f3418de95dfce76021977e5de594b3a1a675651ce3e3dc502f30b830e40b90192f2cb6a2f248b332888b25e6593f206882288e591f5eca2b623c88fe898588347aa596486ad890e3c38e34290595ecc8f223ea2655e6c16a15580ee332577f4708c2eb40577b20c93095d8e59a137554b0fe88a1136ec6e136482f09d8b6a552482b00f802e05648178a08562892480f20597625de882a203a1f1205c81620ba36e208a34520bc81220ba351205e1aa86b881686e577b5d8a1ee207a2015d8c832209881a914575f62890ce62955af5ae90ce5ad538300f802e054523b48eab6d4b4d8b6bb79d3648eebaa19e864e82352330fb8aaa05843370bd83352a7ca9e3c4517b3f587d9439ce7e20c8086136509300f802e15485fe1434f8339a84d93ced1de47d8f3714a801217b4dcfac4ab062ac4d7b3598475338ccee9bc4cbb35d8bc23734c73035aacd2f7c4969c0489f0ca92d2780485f4aea5660fea8c1119cbe211944ff0528d0a36889eeab58beab748ab20d080ea073a8290ccc2f60cc445728e8ab9108c05600e81e90f0cea2a28434f217a4bd096ce8a4094227010804e09341cb29b959502ec48e1edaac602e413b00b889d) (packedGroup 6 0x967a26a29aa29a3d5a17a93a965e8178af6ba0927a972aeb200c8862560850a89e8e2230b9a8614bc82289787fe22388a688f80c63ae857614b5a876a29a864c4cda24c464eb029abfe141a27a21890a2898629b6c3a2163d5862a50da25a50c8666029a262bac862a6c3a2163d5943650c80a68968666898943a89e8e6e6c59f7a93aa63621e8e923aaa26e89aa29a93fc07629a89e69bc8c2a2b8836601384c993ac62a6c3a2163d5943650c80a689686668989b167dea17a776a26a975adf22cf8862b655ddb18a9b0e8858f5650d9432029a25a199a26250ea27a39b9dda8a6e61e4cf9fa9812ce92a575fab157858e170a23e89b8eba29a8ef9776c06e18a9b0e8858f5650d9432029a25a199a26250ea27a39b830e29a85c289b5b176c3a2166c5a25a199a26216f9dd97d1c29aa3b5ddb18a809abac5b176c3a21618a809a3d59e1216d9b1675cc8625975b170b09b15036c0da0f381516eec1566c9c03e0785b230249b1720a81e1685c2f66855b0f3d59aee197864626ca2596c0c17e9625af718a95823a9a95e6bd85b250d5af716c9431597d65e81aa05e193a07d6bce21688d864e8885aef6bb8672b805aef89c863e8b15ae34cd933eba191160495a6f3aea539684c09a75c590b56781b6534585b616a21619ba261616c64a190a2215a2caf630b96895dbc5b2967565f597a272192a2c5597c67a194a26150fd43e817862e815543f1968636885528755c943e18aa25a818864a190a282886928602d965d4a1c62a192a282190a21a3a7a63685f807a3df976e8a78f328a68f1a8a28c2e61695aa06a81b29939286458990a6a590066ee590b20288520ce82f689f585b8a7a28a190a21a192a28218a8e9e98da17e01e81723188ca259788620269f7e39e8e9e98da17eacb897e15788ee934985a17d91ea98fa5bab1d830e8908a6a165a291616c02e00a86e21c88246849576f21fac1d597c862a96557318a81ed50fc62a50d81ee50c543b21faa1550dd43619a8652896543789c86368a55433818a07e18ea05d4e6cd022f6a986a3a532b3a089e64c7e9321354bcf2f39f054c4c0b6a2c530f9308d6643a52a308a9fa94a7c1122ed8289485ca2a2b2adde9454f2f2b2a8e530dc32630d4e3b38e9b22a4a80266c3976e3cb965e4009d329cc98592f3d2ce4aea8d1100c37297a40270098e3a0ffc49a95b434708a9aba9eaa52e0b8402750d943e55c83fe2e880269969b16a3c8bc62f0ae321009aee6bd8ad228daae227b8cfaab58da29338bce2ac8b4e3a58f323b0a52e035817e395a8b60d18fda0bfa7c1009db0e38e976e55c8f2e5978026804985a6c890ce74c9b252bfcd8ab844a4f0c8a79210a43ff38e976e3cb965e55c83fe4a78a4e6c0a4f66bb81122bf848a93c98592bfd76e0098f2e597957295b9b0e6c88d8ab8492da4a88c829d69909293cd9e2f4802655c8f2e597976e9968de66c3848a80498590ffd76e0ff9ae21018e3a0098f2e59795726bd81ae2909b0e2938afe460918e959914e0a2a99207e985a485a916a299b026849b264a2cfb645ce6d2a2a4aff5db81aea6e4a4f5db8f2e597957200983fe6b884066bd8a426c381ae38e81126bb8a4e0c59cd6276a9ba46392aea50ad8e9964a4f38e95723cb965e0449aee5db80260ff9ae21019af62909b0ea64985a2bf8a4d290c326337abe50ffc3fe38e8f2e5978a4261683724a7928a93a91714a2d5723cb965e04492894a7cf2e5978cee4a2e4f66bb517338e976e55c8f2e59780268049b0e3668cf60fe8372a4e84466c081fa07f8bd2942a54aa069a110ffd76e55c8f2e5978026290985a8049b0e0fe837238e9af606b83fe6bb8cee044928a4a691723668cf60c5a60e7359af2a5d8ea26c8909e4339f466c9abf293e529b06b8d9a33d9ee2462a6c60eb83166bca9767ce528b5db8f2e597893e25b9ee269b918a0c8a9810ffca4261695726bd976e3cb965e009a0126c38e3a3668cf60ff9216b449b01485c1ae2179142a4f51533668cf6b4443ff290985a2bf95723cb965e5db810e64283fe293cf2e5979572043990a03e9af65db80268049b0e38e8a4e06b83fa9d091822179b022f69216b498a3679781e6314a0492bfd5725db9af606b8f2e59783fa0dc81fa111919e4699186453a7420a28322043a90269b4a4338e80265db8f2e597848a934836e290a77a6c34a43a648e3910bc03e07940275db8f2e59795723fd802661683720fe915229081126bb8afe6c58d7e985930e4c4a56646192aaa4e84466c081fa098a50a289842e10d9af66c3831633e8c6227690a22c04aff55c8f2e5978a420449aee03e9152009985a3fda82a5db83fa3cb965e06b8a4e6c3832633793a228989da460ad262179b01293d76e06b8d920fe8f2e597837276ca60e2768316a16a742467918e4ca84464ab9b0207e8afe2b1a501290d1525db802661683fa3cb965e0dc8ff655c931e6c38a426bd8d9206b8a4e76ca60e2768316a16a742467929a)) (q (packedGroup 6 0x8298b65c98cf274c8026605952e41083fa043a4f2228adae672997a29fc1fa4a24a7b67b90ce67a4a73043a7a5227c49aaa3420b67a88d24df820a65e962633c83f662d90ce67ba7364159d32669a96a60599ca29f952e0438202560420b23496264df88d223083f662d820a29c8a7a6629532673810e1df8b7622799d52dde56e45489be0588f12aed9fe529ec20a29c86e24df88d223083f662d8cf25c8981629ea736415a76287b90c634f8b76549999a54696292ddc6e262d87be2dda52a99691522e081627d3961e5474b771b887be62da56e3798de2a22902a2e08a9e05899b67d3a2ee5879fdd29ec37233c83f662d953604381fe7b4adae45a83fa95984525cb4a734df88c21268b7695b8a7229f980e4338be26078a7a3794a7f126aa8a95b88c20fd98b667490029cc9716046970a0ca9e027d78b8529cd98a675981a405a7325ca420b4df88c20fd98b6082849a95baa8a2dd8a7266299d666e981a0ca9e02337811a0dca67d29cc8c24df8b76126aa8aa9ba56e0fd98b629c8a7d2ddc49aaf79622808897e9364a73126a56e23083f662d8a726744a7b34fa76129cc372aa2aa6e400a7325c5811a3bb8a722e9971929cca2a33c8a7a29c997d29fd812610980a6018d862e989de0468eee29f420b4df88c20fd98b654a976e2dd820a537576f1b89723122962225f87be2704b772d886e20fd82522dd981662d952e33c810e93c95825c4562b04395812ddc8c24748b76433981d2ddc3f662d95361df962a2dd553743395352dde56eb3483722dd562b26d89be854a14e269998e258972d54acb621b895321df820654a91d267c9622094981a269a12e26fa151588c48a803552b230998a1b899aa252962267c8992230998a66a894a54a981a122897e8ad552b110825254a56231b89d32094981a263952b84b89b6855537f23488c20fd98b667891d24dfa9726609622668952a252810e5c88d960c8a9a5560c40ab6b537f67790567cf8d664dd91d223488c2436962a662981a66a8ce60dc840a9d297294ddc48293043f723383f54a1cd8ab9943f723983f540bd72654b99c2672901b364a8793bcc7c69c443f767a83f643399ed0fdd9eaa6783b22368c8274ca56e26dab025898cf20fd970e41897fd0fdccf25c9ae5e0fd83fa101a94a6004d230fe937d304cc769c348ab35d88a92ddd9da7ba998d272cb2a9c547cf02aa655177ce8ea28452f1d1ac690c7c2d2177408b022852e194863a1939b0e3d5862a0c79af28ae976e8a0431f0c787ce81ca51296747cf218a95e9318eaa88a45df2ca81ed0a3ccca22d91e5022c52e194863a6c3862a022828e0c78862177a062812a291177c86216ca1ae931a0790cdc4aa05d80c2437431f26ca2190a3c08a14b865218e9b0e18a828e2928a6a2978336218831e93185060269f290c7c5b20c74337886a0567dc83361729b2116dccfe9a743370b082d27e2428f022852e194863a6c3828e0cda21a1f2a0610cdc9b2022428f14b9b0e0a380760cd85b61729f7116dc5b20cdc63a886831f16f9f7d0a3c52e18e9b0e0a38eba17785b26c3828e3ae83350a3c52e18e9b0e0c7828e16d85df886858e89045b716c9b0e0c7828e0cdc59a884431f157831e39c852e1949b0e18aa56a16d93364cf927e44589e22b885de0cd80c2048825e1f3858a07ba0551f3c1ee81645df157852e18e9b0e886a2424a1859209799667df45b71578ef10cdc3367dd858a7dc433716785b6884431f39cac350a3c55e0a3833614b865218e9b0e18a831e17785b6815a12202482c2a3b45df18aa21a818a1260269f450a3c55e39c852e1948f2218e84aa6c3862a17787121c5828e0c78efa4cd927e2788ae22ba87ce4a1a0620b1a28d1f3c5b6815a12202482c2a25431f18a9f727df9f2a7d280a66c0428f39c89c60318ef24cc93364cfa5ca38590de49f9116b188c126a6a6f2279812604883761f390462b98cde0c7828e450914e4ae82fa2dd8d222728c8d3bcce723be408b14b863a1939b0e3d59af28a085b202243373ae8a6a39cac364c9408b3d59b0e6bc965e029852e193863a8a08e7218a850670babfe202a2c28b39582861808a211a2a23f58336292906640b43374198fd60228c2e39c8ef24068a6a4dd9f8245982c20cd83a60584ef30228e720c3902e9878e024cf8ef1560c62a0299a8514bdb0e3d5862a885852e597a262199a25a16ca4e914bdd7289a8e725609b0e8858f5618a88626bd852e16f85b21709f7a50da26e77694326c59fa914be27a2188e722928506931850a00a803202b809a8178e1a3888e9285e9f7a2bda26e30b830e49ea5ca45f852e89e98e615da23e155888e2299ca689758e76398c5663a5b174cda17a0299b150c3c08a0c35d736c3a21602d862a3aa851696785b2218a25a199a261560db0e885a29a16c95816c5d27e93f55838a69b0e8858f5618a958289ba1ae70b9d71560db0e885862a5609a8b02b9a8721b8505560db167de9b0e885862a) (packedGroup 6 0x1978025506cdc635a8cae11a5413869a03a86d866a009540fac896b1185eef6185841211b53ff401a3954fbce76b064f2f2eb8f2d4f7c756b0f53d74f5a2561bca23d4f5c6fe1b9a2754f3ce229f153bb9348cc643253b708b8d71348cfb60909171346c3921fda2a5304c9461f18986102837a9648d223468c1107dc1f63bad4a243694810edc7ae27041f73928e2607d90262738eea40841f751b94a207d83b64ee804a1108056764824a2739db240093b64ef820284d84967ed53b752881f64fc83b64ee9d9223490024efa0124f743b72739db207d93f20ed94a200e8e4a01793b612588d24f390ce51e9086b2888de3509dd250683661ffa19a9cba2b224e88e6bad993d4f3d4a207d93f24ed89ce4f38cda12583fa4009c528ba89de237980650453cf33683fa71488de50353b72739db200e805e0d693d64f399ee5158326804a19a12693b54f5c9ce76c99ea4f5505f3908e2641753d74ee803a2739db2017835ab3993de0dc83269b7a20a29aa20d4eec9ce76c94753bac8767354bab3368c0e36b8a2a5c24a532eda8990edcbaa51241f707d8baa52893fe678944674c90ce51441f767e99e24fb9b024f593fe528946e36b803a392805e38981f651c90220d690020c9a72a4b8910a0eda5e250b88c2507896226da2010edc326400a72a4b8910a33c89ce274a00e934942e328836e410aa9229483b63baa87e51641f76789b0267e94a2273803a01781f6b1099f20d590ce3198c9ea8e949907dd3fe52899e267e93ba10589ce3908e36389896e433949a4219f3e24b8c9e07d9af14eed3fe803848267e99e24fb9b024f594a200e805e01293ba230941eb1083566bb8322401945a05581127db59fb4ff962267e5b0f42190e967ed4a26c09b0e0db8ca267e99ea4fc94769de93dd67ec9ce76c99fa67c5b0f4ff848a9345b034ff9de24ff99e22ea94466bdde2e3508bdd6bcc84a31848879a788863165aef33e99f16a1c84a9cb59fb25b89ce01799fa21d8c5967ee6229cb59f3273803a0178356b108c6167bd00251559e343694a1472c9ce76c9cd63928e26472545f126aa89417dda2417945d529c08a8a5545f27389d62fb8d9e2d34bab2ea94a134cc49aa9b4bab436946e27394822ea93f24f7840625590ce5299d324ffa72651d9cd695b8316126a7b64ef918295999c92eac4963419dea2f79a3e3678d322e893f251d94624ff8aca2178baa678945d417c1da3dc4d333508d32a24a4c2417546b433946967ad00251d59674339965250c0262509e71678d3be7649481676c47a0e1a6bd417c386417562b33c9629675dcd677e9db1674d0ea0e78d79673c75a093494f1018d7e98581aa253ab4d5ece2b65eca2a5672c40aafe52a312092a148ec02674d9239663d98e8cda32218da09d600c20260059c3976a7b530ccba62eacd8e30389de335a1824a992ce2be909630c48ab2ea88a966ec3fa998a76966dccfe31659ab735887676c59a706aa069668c5c6bc0599b6bb9af1352cd563528cc9663d98e19686428f5598f836862e831598b4009625661d5be62b82026f75983253ad853e8c97a0094f9f3e78dfe3e8597f35f9cf165ec9723de59674369499568c1b606a95a163ac2ce07b58e73a58e55630d37a49c91f521ec0ae21e8505610ce6229a830d607c5bebae58171a3943958ccf227b04b0736b8aca4a48b0557ec2667ca52c360597394aad2aa57e811263052ab043811658c52977e490967e551030c9832267e4a7736b8ba628a8c0e36089de44092e632392aa4a592c229d5817433973d5e6dfa215ba30146bc482371822a9e5aabe78287ae46b8d5a1048ca2331979a38b8eda188876546bc48208aa796aaf87ae1d7876a104a6492c1d2a62c150af028a6b20d64a7729d80fa4854c7f36483fa36c8aca2eba60aa4e91ae31f919e42b9155604ccee9b6570b4b992ceb544ce30808bb628a8372a0d8ce1217cd8e2b28bae21781aea1e92a65c2580f32790b9601cd9e2f7580306ba02d5ffcbe2124576fa27aa155c8cd8a9d3412f33589de2e98a2a04b5717097ae695c2d09e2c156270fe9975252c37a252434f3f8834d0ebe6460eb538b0dd9389587c096a1c5583265a5914b7e75e251832e4b7553796684d554cc0769bc552f263937d54ac99a4df55278e2a14e1c4a3d1547c9a24df551b0fe8cdeb9b54df0dda765252c7c6102894a9c3537f365896296451ab9d4aa5e79a502f153953e3b790c53c3d1aaa2f4027009a99d2e1c47211b8cc63599f3d2ddc3fa7144a7b41095490fde78a101894649391927e6420b3a2902238c8f0d009d9ea5c980260fd8a7a3de820aaa28d0207b8dea2f699c254b90ce06b99ee74c981640b909e81f420b67a820a0098e3a410a56e67497260fdabb62dd88de3629002acd99852ddc3f6aed802667a820a38e904295b99d25c9a7ae5894a7b62d8d9e93daa6e2f78f12aed8162589a9aa7e340270099626125a99d009d9ea4368a7a67783a694a849a67a83f6))) (q (q (packedGroup 6 0xb59d49049ce8a7938e867908102306abea78c8e8202385ce885862a0498aa6058882a0f69cfe5de8c2e470a61e4d689ea71f8ae287741273a29e4e3a19e4238a8102306abea78c85ce885862a130812672aa0c61b49d467529cfe0f8977e2928161049c102306abea78c8e863a29e4278d812679385ce885862a09a9c7e75283e2829816273f8a4a5df41277939e420408c1a56a8c2e73f9bb24289e21040c1028959e15040dc2a0409e360a1807215ea26a46d9202885862a1e6410370a807215ea26a46d92021dca21613081262f99e3a3c28ec20409caa09b878677284b68a9a20e1b44787885862a1be8785040c1263c28a4a0408b823bf8c01049dc2a01c857a89a91c2445877288584c28549caa0499c7e1b4827a04880c6772a9463c2412770a857a01ca26a47091168549caa04082a6049a90a3c2dc2a8bb9e45049e21618aa299040dc2a01c84c289b9e1615ea26a47091c644592fe8a2810278e8e6a2f9a1520499caa1748f0a673ac567914f0b885862a1309c7e1b4a946a939e452f9e216130a17a89d86d1049dc2a89b810278e8e6a785a28a01c857a89a91c64bf91c2445a15272a81262f99c7e09e95023bfc2b67524be73be8eba3ad9dca6739e45049e26e7859c2a15e807289a91c2445a15272a81028a28ca63248bf22f98aba7648072785857a89a91c2445a5c2885862a1308c1a71f86d209ea852048812a56a9cfe004832606e4103785a2161308d363248102049aafa1b2412701c857a89a91b29728126791a28e77285aa3b391c2445a15272a80e612da28a3078c2605f8062028993273f412715e807289a91c2445a15272aa28a987a21618a8ec22e08f0a77280c60488126097827a0e99c7e8299cfe64c8efe0f4a29b2b88b2a5169e313bfcc223068efe2a39e320c3a1234089e4d64cc07215ea26a470a61e64c8a8e78c830e4999e4d64cc57a64c4f0b16a9451040de163c280c2031810272a9dca8a685aa5149e453c2ca4a785a28a01c857a89a91c644191c244591b2972a21618a8f0a097827a09b811271f9caa8489e323a0a306790a2ee7918ec22e099ce77283d22b88dee3d8852a3c686e23f062ef01c857a89a91b6480a21618aa2ed8c1c07215ea26a46d9202885862a2cd8bfa2e09e468bbe5d278a4f0b785807215ea26a4709116306811e8a69e463b0a2ee3208f098bbe28a88584c21b483a63068d363248de20b3a0a656a94d20c99cfd8a9e21618a99ce72a9e2a1c087858a6c07215ea26a46d920246ca5ca885862a8a39dca16a8ece1e386e21c298c672a4f0b3a18f098a3c6feb75628b34d8c9237662773068a4a29a9e322c9ad4989bcd3632489be378626b885862a92e84ce39f8e6a2029e4e8909e39896cec28834ab33a38ab185ecc1a85e59bf30b8af666f5bb33068c262199bb17caca6a7ca6217885a25726f9d4980bc86a80b62433088c1a95e623f5d383266af622b0f89d49885de1688589b675262177888656009620f3088c1e3a1a95587bc6ca94a61af1b28025860cf323f0617b2928a6a29b9e32b699e35854c0c209b8121849c6d2009612330680aa6aa89ca2929e360a18129837c0a2bbc60db0af9d490d6c35a75260c70248c1e309817eb6a43d32fe9b8a78d435b3068c260f48359829cc1a30992c5827cc92ae05f7b09c8aea7de608f3afac52b7b8f9981ec632840607381ca07a82e864e835607b19e86528f46073839a3de192a429817e05e196866a18da325817e05e829862e832605f18e865e823605b196866a76d604b975a7029a7602f3a5ae89808ce1a3878fbd804caf27bd5fe701280560915fb7335a7057eac04201382457e4cfbe478a6897e2c4d6512a47d14bc59e14b5f7b6a68a6296e92ca2f25f778a3a28a8a4a21a8188aee29794597dbe462837543f50fa3057d4c416a525f4f400ad517d2ca6a27959cf05f82a62e080e667348b333188b17d1d0869bf5d8301f9d8120bc70a20b41cb0a181c97cac076bb5511b01d911904ec17e04e5e6b336abe1516c08e51657db01a97d9776ccf2a7c4f2f3638f2d04bcd8204b4a5333b8a514cac08e4ca4c373378c356a6ce726a65dd3196ac0d6bcce826bc417718e817576ec696a625a172089a15768cf329a85d930a9a75548cc29ab364aff3378afd39ec5ce48c430f39e830d762c09aba8425b3f682596c1c9d66c15d7376281f5607c09a6075c3b1a7adb53d4c6c270e419f0678f5174dddba07d5cf31d398c638bac210c1c2fe0c15ca736bacf5720e952af25b23368ad956c5c41e7d45b07b9081f56c0cce69da5af302389e96bbc3e217459fb4669ee167bc40a113898e6c159e30fe9fd15d5c092a3b570b59383265d5549b826947551ee1c6190a04151dc6de009547302481860b181e151bc69a07b545b3a0a9de135452f037852d515c0aa7208b42a7da92d514c75ab0b544b39da4b905dc6ee05d9a61511c07e2bc826a06f49ff197866a81549f727f89f63694a073688a0550bc65a009541f) (packedGroup 6 0x5c880a7429cee21a807e74b8e7e13791b29718be60d89d2902dc0b62189d0902dc63605c80b643d91ee17986ea041c8627a640b70bd807a1f0863605c85d612a81a620287de4cb8e12382904617c91ea43b80be068858e07e81a6175888e02f84ee0df84b618d8d5a3558c1e3098caa733854a42e893a02d822208e810628b80d1041c27a04194fd28bc8deb01410709e858653a9c7a7b340d32189c3d02dc0be1468c0a3068c9202d84f60268a3262d999e66b999236c81063358a2e0348c8d068c4b63568d523078c26068806213d802513bc4b63568d523078c263b6843e15581a213b4be7971917e17c85e6a758e0a1b987d61f7888e0bd9c9610f9cf521fddde783887e75f4b3b0698d362768d522d68c1a71799be70346bb18d80251a8c3a60d643631bcac590c3c25e099815a0359c95040c102761830e0d886a221899a11a8c1027618362026830e8959e163548c223068c2634d9e3a1a89e321ae9c7e6079e4e6ec886216f9cfeb1f8c2e7908b5a2bd993a6a585722089dca78788a61ff478702685bebb346bb0409d860c388621ae46bf2b8a64d1aec10276183620c385be93146a30409d860c38eaa1a886ba2ce46a33068102761a5ce0d88a92a32830e3548d362d586be218a6390d8c30e8959e160409d863548c223068d3670a88620d883a61e19e3a1a885862f986be71f9e4209e8efe78ca8ca9738b562fa99e656e956256a900e7934eff2bd91191e1c102761830e2189c2a8959e163548c1a34d8e920f485c21e19e4e931a6d643facce00a9c7e1af9e322d69cfe7908af630b993a6a5856e2089dca78788a60fa43630409d860c3886270aa2567858d523068d360d88e920f485c21e19e4e931a6d643facce0199c7e18a86be78c8b5a73f827a7908af630b968a9939a964a3832244c81c50d8c102761830e2189c2a8959e1678e85862f99c7e09e86a218a86be7908e5e0d89e3229aae822bda61e4d4933e37b8ef90d8c1027618d523068c2634da8ca97380b62d583622fa9cfe52f95620ca95a91a8de3a2f98102761830e2189c2a3298c9298e9e322ae8a6a1a8a02eb309e4e3bf9cfd1a8de3271fa2567858d5234d9e422d6866a1a84eff70a8102761830e218a63a78c8a6a8959e161618c1a30b8c8264b4be78959e1670a85860409d860c3886202986ba85ea4c6837851650ea63a1639cfe3969e4e78c9dca6108ebaa2e8ef9287c96600947e31f8932d0c3c30e788810276188724269e4d20ad0025ed48133068c810d6c2aab01430f3558d5a24c9e223088c262009e1e78a88f2204830e70a810276180a68959e16306878678e835a161a17a3209915204cc260409d86306adfa71f9e223088c262009e1e78a88f273f842620497411e1c5c2bbf435b3068ca63248aba2af8b2aa32430f0409d8641e9e427888102761981e4289e4d0b5cc1a309adf9040c1020d69cfd040dd4a26f8101049d0b2661410304083e21e19caa0b59e4e021812678ea2161309e160c3857e02482be89a91b2972882677285a671648273aeaea51e1c2d679380860499e3a040a216130878675283e226f9e1615fa26a47192fe0c38092831a87612d8a4a0cf9dc91e1c2ae0a6830f1b2a02e1b442d704082d60c382aa752430f0b5a21618a80860499e3a39a883213791c298781021e1882678c830e2979e360b69d49209c1028858d5a3548c1e309809e2879dca12d80de955a7f51e1c2d61e181010b5e21618a80860499e3a39a883213791b297281020b59e3220a9dca28785ca2094a1f0499e3a3ae856a040809e47192fe46ca5ca88584c23069e16ba99caa2f98a1e292833d2f9ce2a3a6a0c61b448270499e3a3ae856a2099caa032852a1c99e29209c102027882520ac10202785a6037a22a054433f39a856a0ceceba3be42d7885862a021812678e8e6a20c84de470a61e46f916246ca5ca04084c23088c1a3098c2e993830e56a8a4a0b5855e17285a67859dca3aeaea672a833ea1d809271f81ae0ce80160bda7e2787888e1ff88421b2433f04085a617281261309aee75242d72b88c1a0cf95a9049c102885862a30685ceafa9e320238e820b5835a73f81260f49e4e30b95aa20c84de470a61e459a64e0c38ae2292833f058882a0e9833e06ba1de71f43d321aa2410d6c1020258359049c2d604085ce0499e362a9a22a05841270b581260408c1aafa9e3288584c230883d278586ca2f99caa09d95aa30ba1212f9c10202482d6173882788aac050f4cba2885862a0408c1aafa9e320238e82788882613791c2987a5c20b58d5234d83d22f99c7e2d384262bb979d2f9cd5234d80921ad817e2d281e50f4cba278c862a3548ca634d9caa2e48be671f86b67908b4a2ba89e229283d12f9c26a05baebd0b5c1022f98c1aafa9e3275284c288581023bf9cfe71f825e023862a0b682d60aa9e361b486ca72a8aee80b816e79381be96fa64d3bfcc1a30983dab684be78368101049c1023a18126836810288584c21b48787)) (q (packedGroup 6 0x21a9cd24259ce1178c6fa98b459306e862a02f80b600581021dc81a6164869e25d8f4a21a85d675f9e0e7289dfe05b82665de91c246da5c2445920206f94462b88af677c9dee178802e027862670886e215ea62d178cc1a9c58a1677d8a4a2a4857e8549c21175ceda1d48fca00fac46154459318a8f4a12e880a3088c1e7659dde1b78eda1d4a25a3958be67a981c23a6888a7b191c27a888a6987984215385a670f41bb02f801604081ba151942e75f45473b68752a638b5e00fad7d06ec0be02d801604084ba0698d523068d3606e856215b85727659dae706886a896abea770a05a1519db506ecf4a12e81ba164942e76545930698d523088c1e3068d3621a942e7709dae3b0a25a395a05a76d8e8e151cb5a66f9da506ec80a3068eba151884221a81ba7268c8266c41bb06e8ebaba991ce46d9dd27639dc20bd859276745477659cba19684ce6eaaea512ad0a27c240bf2188872211801604084ba3d285462028d5a3558caa32b892e4f785e222f85d619884aa7799cf67759ca201e842623c80be54844ab1988d56356892e1ae85f212a46bb7309ece0f48572b50882517cc42617c9cb623c88925d645f31bd842601e8662548912a970925a482896a98b88f215c9e89175de767b19d0a7a99e9a72e85d677745e33d284ba3088c1e3b6875239584faad145d70bd85932248572209911e45e45473088c1e3b08e9239544ab725836274643d37a69d0e7249cc10d8c2667be43377488af6745431b196866276541c3b6484de39f9f1102dc07e01e9ced005c01621080b506ece6a3989dc1041caee80440b700586360698026175877221186c9005c0162029d0602d810679d936e79e410701e863605c81a62189d8e04191c2471a5c24bf831a54881c206e9cb62b8825e0a0827a7a19c362e083622fea9462928aa6775833e7a2431b18d807a05c8106470a5c23068ca6324831a0cd9e860a081be2b88af27a3ae06b528036027a25a2af43370c6863621881a60cd83623a6abf10d8c5d61dca1250cdc63617587720698b26849431b18d8862763807a2029e823a084de46c91c298791160c6886a7a5431b2719d5201e8c1a30ba64e06b8aee56a9e860b682b670d9cb615e83360c697d902dc3d221883d202d801618d817212a9e927419e76775836201e842647a91f298fa5c28a3aebe5489c36754825e72d80d61e144ab21183d302d801618d85d61dc81a620283d2210a1ad0f4c63605c9e927759d8e0d8856270040b70f480b6005863605c880a01e84aa211884e2109ebe7659ec60d88e7e72b453321688527b144ab18d81727a49e760d891ea9658107202886221a9d8e0419e950f4c01618d81722029d0674a8362211884e47a9cee74ba596151410739f84dd02dc01618d81720f48ece02d9d0674a9d1a1bc836297191fe1e2857e2119ced02dc80a4db810623b80b5041c42601e893e18d8172175880a3568d5625a81064ec9256494925e24d87e61b886f21bba596971a5c273685f2baf9cb237c827a1379c661649dbd0f4cd5a24f8016175880a35583d212a88ee24d87e64ec86e21bc86ee15680e673644ab202936e02dc0b679e43d324f83d21758d5a35589310f4c01674180b73088c262298805005c0b623e8d5a24f8d5617587c224d810612a9c96099863605c801673d83d224485e512ac0b623e8d5a24f8d5617587c224d810618d81720059cf60f485e6739a5c647f80e618d85d61dc81a63068792097827a70387860f8a1ed0dfc75a0df43d31b886f21bb9d2a0df9c95041c93e18d81721758772069880a10997121b284e25bb93b21dfaebe02fd21e25a401702d88fa20286e64ec880a18d80b623e81721b985e647a921a98f80162249d0d005c7d21f58016380853102dc0b623f9d0e041807e18d817212a880a0bd83d20d891ea47ca59648684ce137855e15f856237d8dfa39f87da43e888e02f86ba21a85e11aeddde7339ea5178df120fa9e0d0f4c10602d88fe1789ede23f83d21f784c217587720698c0a1b286b9302c86a7b9807e18d8172202ac2a47192fe46ca5c60bd84aa77996327b08e0e37f90de0319cc27599ed671183e21499ece173a25a00d83591f7c56277943d301f863620287de157857e1589df677783d27838e7e13791b297181767949dfd1f7c6ee18d880ab21ac29178c2f6041807e02d88fe18d817220284b67b79e9a21a9ee639f84de46c91b6971917e480917a22387de1bb817617b9ed68969ece15f826618d85e21e34be73088c1ea564a33164acb11f7dcc210f9edd1acd2723e544ef355ad2d041c0b623f8106767422315c9dad041c0b623f8105068c4fa00940b718d817202d81a2088886221c9d0a7779ec61b99a1696985e5088dd7e7659cee1b9886a1799dc247a921a68541a318d817220284c201f82220bd81a102dc0b618d817220281a201e82f608884ee76591ea21a921a6859dc113bc5e6a7586e2726837e0d89dbd0dfcedab7698c5088c6b262085f1068c636) (packedGroup 6 0x34d81ba070a8ca97385d62d59df62a4858670841c300881ba77f81061309cf601e80be781855e069880a3548d3677b8b5a39c8af6027934e4d4a5ba457a5c2993887e78384262169522071971a7759ca209e84f60cc9c221a89d4106ec1060058102068c69600941070089cf601e80be781855e00581022028c1a75f865a15f857a77d9c22afa9dee3a084de47191060279dfe3cf81062b8a5a1041c80a75f9cf601e8e8213791c29878c1a278a64e292820a783409f3c78af63d8402315780be00581022028c1a070807a068809e0bd950a3b381ba816802215e831a40fabea223837e4c281064709cda7bfa5c205b82662bd81bd0dfc80a7bd884221a8e827a39a2a7c74107306abea2028e764c28f1e47191063d88af60419eee2328aa69f29d690c6dc5e21a909671a40233b381ba816855e5429dbe72682661c28022482879106ec4ba3088c1e06e4023099816e01e84ba3088c1e970a61e0c69da6008a64e06f9dc28168e963cf8e55008cae22bd9db63cf869e008431b44fa5c21c2826605b84ba3088c1e306abea3a39c1a39580c23cf820e8168b6a06f9daa2b88a110bdc1a202782f615f89b675b42f726d9d39027c1a207080be0058102202831a0bd8e1a3b385f2109837e01e855e3558caa12ba45eb2a86e242e809e72682665d19521027ccae157a45e356acaa11d8c22309857e7329ece54885e24499c12965809e1378e827bc45f3765857e7a944af22385f22299d8e12b9d9d17cc88e15f88a67a29ece12bc8f21f8437f0df857e15e9c550dfdc1a1619dad0bdc55e70281a20c68d5a06981c215780be00581021dc8d5632a8cae1d390ba11d88c215580de12b82f617884260df9d950bdcc2230985fa0bdaa81178d70e5cb89a25b344af767857a711437f15e9c3d0bdc4ba3088c1e18098e61b741a3070855e005810212e81a63548c1a34d837e15181a20bd8a3217c85fe424a59e3a98b5a2189eb27b19ea219a99bd0bdc1a200581020df854615788720bd9c3e7179c6a1a3866a9678b3a71242f7068887200581020df8546070855e161886201e81a67ac9ec67a9884654285d679d9cba7a884ae0bd816e03089c630b90de49e9359068c016040837e070855e1788872198854612e81a242485f21aedc5e4289c6917ccc1e309809ab1245e3151855e1618872109866201e81a64269f12211950a1759e967389f0212b82f605b80c254889c696c45d73548c1a34da8ca9738a8e2d5454712e8c223078f3e3a78e550dfc1c215780160408c1a3b3837e16188722189f127a9866210984aa1a5a59e5c78c2e7bc44ab7a984aa7c4437f070855e00581020df80d2198842621c9c6a15186964289c5d151cc1a967971e30b9c490dfc55e0058102386809a1438c1e30984ba037806218185fe23090f1070c55e005810220281c20df8e1a3b39d1a1619c0e21c88620269d2e742850e1a585450dfc80a005810207080be15784ba3088c1e0df9c0e1619d1a21c88623a49d2e7428e563cf85474289d210dfc4ba0698d5a3558d523078c2632a8cae34d809a28c80de018874e18385fe42490ba11d9d0e9678e9e74883362d6866a665980a26599c5070c55e12e8c223078c1a02d9cee196857e15e9d1a703950a3b3abea7259d1605b82663a084de470a5c206f833606ecf3e9db40bf005810202f81ba73b81c2157856215e9cf67038eda1d4acb1070c01604080be02d81ba73b865a0709c96069880a3558caa13391b648085e273d8eda1d4854617589767cf9f91070c0be06e9cee19680b6202837e73d856213391b6480859274341bb02f80b6005810212e8772069880a06e9c8e4f7862a25d86de896837e0709dde765822213391b648084ba1dc9c8e06993de25d86de8969dde088862a7a685931bd8789070c01604084ba02f81ba72393de25d877206986de0dfa25a23b862a1d580b63068426070822216486f632096e9164c0be005810212e877272381a64f789761b7a25a02d862a23b837e0708222202896a495a596b0a9d9d088c56208841c320281c275f84ce74991bd070c55e51486b906ec0be005810206e893e198842616485f215781c27269ca215e8eda1d4acb270141c302f80b600581021dc81a6202816e0999522449a59607086de1519d7e7609dfd070c55e12ea25a0708be63b686bb75f857e77d41c3202888a0709d7e2299e4917cc59219880be02d8016040880a17c9522449912a965925ab0a9d7e17588ee25a45f32029c9a72884ce17591be23b9d25164c0be02d8662005810212e8592158880a13391b648085e2069893e1dc8c2230685f21b78c825bd9702400a9fe73845f31988025164c6621dc81a67269522449a63e1649dae15c8825164c93e896947506ec0be02d80160408c1a06e862a16484a617c9c9a7658842763816e09980ca1a782f676d86ba15b85727069daeafa9da62718af697e46bb1be826605ba61203284a697290de381aea517cc62a202856213391b648085e272e869e)))) (q (q (q (packedGroup 6 0x2ac8f1125acd6626c896a26fa4c125ac9be25a49a359199766af496b421907e1fe852215189564208d6611bac7224dd91e8a84337260833524ae8ee00aaacd0c6c31a7fb96624369659240d01665d48ff23f880eabe887e4f096564fe487f218887d23fd3c650993f6662941523ee20687488fe87c48f309b9ef9232c02aa1b487f21aaa56263963e436963521ad5c65ab48630dc90627ba9e6d214c1fe58a48439ce9006365832233c93869e9a74a4628c8a488930241a883e20e85821f088be23385525fa97e603ca54d204c32229c47e3101938e11347d715187d61f88d3e2f78d6678b88d21f647e31f58d6678b85461f887e743698a91f8dfee2348e391f7c4064369ad21a79be91f6dbf238e95ca62747d734f8bdebc147d34649ee11aedfee38e40bf02f9fb91a8c582888469f3349c511a3c02ea0f454742185466d986034369b71151d086151852234f9d322f7986e59b98566dc45474219a79148d08615185225e0908617fd0da5e245d77fb96e1148d74e17585467fb85225dc90da5da45232348521178d0da5ef45d7359852278b85465b690da5b845231488546165d5ce43695d5151c52234f8bde57445235d38a3e1489d325ef4523148853328f97bd148c5225f296de0dcaab9148d7ca5b78d3e41f830e0c58cf29da916a95983724218522111840a5e1452334f907e0c3831633ca76a45aa5660ff908607e9786a4594d267297aa45c8fb65cd44ab41584aaaf244df4158d664dd839e12a8476089a4ed133cd6634f846a0e48ca2aba44af3a38e8a9a741bb26181ba24a44ab0e788be11d88ce514445733d8d5e3558d3e93d8b5a9ea835601082fea4743d33868d5634faaea9a780420bf89faa47437f34fa80667c90b641f90269aeaaea3b582fe352436b5f083225ad43379ed836a24040bf02fa3ad0cce71a0fc431b57c90da57a430f33da6910bdcd3e37842231b2aa22009420b3a7a53d071c6ce79c8025070edc23de41bb3c3924d034dfda15da42502fc5828c040b72f48ad2a17a7d1027ce765d88f6101ec74ebbd402363689a25f5401701e809e1dc81a606e947606e880a008807a02d809e03484ce46d920202f801674aa5d27434017202802201e80b602780d213391b648091be49680be00588ee96b9ebe9749e99005c80a0058102008809e01e80b603484ce46d9202148a55eb24807a02d880a008809e03484ce470a5c246d920202f9cda97483d106ec09e3e841a32a4a81d041c70a1e340d31dc807a02780d23e881a651d40d301e80be73b809e008801604081c276584262049dbe3558caa42e970642c9d9d027c07a005810218aa05a0418016040807a81680be1969cee18a8022204809e7699dbe3cf84ba3558c223078c1a32a90ba76780d23958e967708c2e42c9959034cf3e3868f71027cf3e76f84ba3568d563548c223078ca632a8cae3a68e563b99cf22e79c9a1c2809e15090ba76784760348b6a76a8b263df40d3640994e26897e1027dcf27268c1a4c698cab818b6a2c99da901ec86201e802200581023568d563068c9202781a218a8662034a59e7429ea63a785467a8850e00b809a3459c3e1158a6a24b992e30b8531068c09e2188022005810262d86960689eb274884265bf41a3008809e2188872068909e7b141a33069f59027c862138809e00980d3198866a7ac409f01e80be00581023298caa151858e3b9407b21881a601e85d600880be0348662027833610996fe1389725027c0be008807a03486620698d3635485d62d681a2027842606e9c0d034c1a634d8d521758b5a7ac9ea20348af61719941027d82218a85c602681a634d807a35485d62d6802202f81a21099d2a7489d167398e7202780824d3935296ea5c22788a4a0c3950606f82aa05b9c9506ec6620698d3601e8d521758b5a00880be068842674a9d2206e9d1639c809d06ec06a09e93464d49106972a5c2483a28e06f878e73d816e1b885963b398c672541a35bc84e25c640d37ac9c3e7429ebe7a8866a09e806a39c8af6027934e4d4a5ba444a5c24d681be07180120c9811d01ec01676e8101008c01604080d201e81a201e80d20088562005810206e9d96070c69e00941bb01e802208885623a18c2230690224269dc101ec0d2008856e15880be1dc81a63548c1a34d807a73b822276f9c1a76dabea2d69da639c8af6027934e96ea64e770886a1b7ae9e765407b06e893e034802215c856e02f8016040884621c84aa1ae81a634d8d521758b5a026982201e909a7c7407b129807a74a9d167419d2e3af8f1e2718e720278fd6961407b12e8c1e309807a10990a27c99f021bf8e722bd809e5cc935217fa5c201895220359ce106ec02215c84a602f81a62189d0a7ac9ebe7a9884621c8f1e3af85d679d9ec67a88fd639b8c2e27192f69879359034c66219a80d281688627ac40d3198862a008856e157801604080d208881073a18f59034eb860344023008810606e86622189ddd06ec10600881a63548c1a) (packedGroup 6 0x20487de654439f41f8312abf805e0e7874a1d6833607da5f242d8d66aaf87d64218dc2b2e835e0f484aa33e88ea5878209117c9561018d961f04313017907e0cd81f697c8d66aaf830e0df87d614885462558406365831211787c310c918a48884ce4019bf26f68bba56e44cf20e9fd61f084aa38e445f2e883220cb96aa115940d0c4c52215189561f5830e359805eaaf907e0cd81f697c839e1d28236270845e20090864f7837e3578d3e1338bfe27c8b5a069a9ba4629222aaf81c607d84c23a980a6916a8ce0d7831230f87c25aa832220d44cf41f84cd200d0864f790b641f8c0297d8d4a34384566e284cf923a4228fc863a4258026925a7b21b344573578d3eafb4237421839e4f7805e1d2823641f833607da5f225f845626d84cd1fbd0a62a1900665844cf0cd87d641f8d6634f846a1339b3a6b7a7b23a5a69202886d1115c7d635989b6930ab650e7c05e359aabe11ba4de11d839e26d8ca2421907e200833601781f697c830e0df87d614885462558d5e34fab669a484ae45daaea0d58c5202580a22d98b5a3009b8a91287c638e430f74c837e01787d6148854625584063658d3e115889e3eda96a45cabca4e681fa0c3831610c9182462a5669b1884240187ed210c842a76844653c981261f484357c9fee598430f41f8d3e0c388411fbc9561018d9610c918a4889fd638e445714885462558d961fb831610187d60d7a56e10c805e0cd81f61f883fe99688fa3fd8c5241fa7b2462922234f8cf645d84ae421acba0df9fd61158e3a415abca14f88ce7a78b6622f89beabe87521b38941115c5460df852236587ee0c5895610187d60d784324629222017833607d87e20ffa65a23e8ff67f58c5234f8cf645d8e1a3708bfa115905638e48fb76cad6627e8bf91fbc7ee74c837e1f5852241f8d3e0c396aa62598566fa47ef0df87d6148854625584061fb4843415ab651fbd0169ce99765af44df0c98a710dfc52215187d60df84dd1f8d07e420870397c9641137c95610189a10dfc05e151852241f8d3eaa5837e1378cf26b19d320c398460c5adc5137c956365907e4218d3e6b29d320c383fe61283165599fca9edab5e4609a729599056672a96a6ac437f1f596450cdd4221f5ae0e14885460df833614885461f5ae0e0df84de15187d6b8385220dfab6612e8e2a12f907e34f8322409830e23e9006522437f12c84be41f8d6634f9056b7884aa328836e9a4902a203aafa0df93fa4f486eb61594890dfd6564f6405f1f58522151895641f8d6634f805e12f84b2b83837e415ade212a8ca20dba69240a88fd137d3ca4f49d327fb93c10cdcb3a4f6405f017833614887de151405f1f583360d787ee15185220178d96137937e615898e9d1918a4b59e0269344df40a963a5aa898ea95405f1f5805e5ac9d3257b405f1f583360d787ee017852242090860c884de74ca35240aa20687a982e1c086ea847ac7287444df14887ee0c8837e0cd854625584063658d66240989212a87c29d1918a4888ab26f9437f1f5ab660cdc4de0cd837e1f595ed0dfc37e0cd87d614885462558d9641f8d3e58e96b20ff830e52f83161f8437f285833713787ee15185220cd90da62a952e69743370cd84de1fb8546148837e4df98562639a5d0dfd0561f585221518956101907e34f989e33dabca62a830e0df8cf2386a74a0db88410cdc5221fb8322137854638e87c6304833660b44df1fb85221518956101906e74c8a321378b3a6948e3a1f18376260a70e4109bf12cee01e38e44df0c89d322558d96359905612a93760e7abca1f084de9d1a9ea46292222ac9bf265fae5a56e4ab3401883928cdd321f596b2285c7d625ad0da5af47efbc287d61488546255840641f8d3e67f98462638d966b4aefa26896460c383167f2405f26c896a2858b3a1ed805e1ab868a1ad89be1f58522151895641f90868ada22224da26281a87fa93b88a6af2804200c9faa8929e52054a12a1c3a2c27e0856a09894f9017c96a26f805e1488546255a2b621f984628c898ebbe9a01017c9be2ce8522151895601787ee21fe2c6425a2cd1fbc7d641f9082421a7b21b686264d0868e48f405f26f8b3a1ed862a285896a42090861fb86aa1488546255907e421805e2ac8ff61f5852215189561018d9641f8d3e23a902a409a6923a28cfa058893693b88a67ea9d5a757a2628889f828b0a24a84a8f2a1608eba59e405f1f58522151895634f8be61488546255907e4218ab21f588ea14885462558d3e861880e30f832293b804e00c805e079887e3198c562808b2a720ad5e8af487f21f95e52f9e88a95b81620d78c3e52e8b57802909680049a32df89a12cec9be25a87d614885460098b3a57b9086420861a255963a176898e8fa4b3b42190821868522151895641f8d3e2cea2b624d808a8b1898eb2e8f72861ab764404b3b148854641f90866118322255a1862acecba24d4a3395b9029285c9be233908642087b21868522151895641f87fa24d4a13)) (q (packedGroup 6 0x236850d066c08a18a865e19a8666889a06e8ad818625b861e387a95d050c2a28a18142179819a8b7865e19a808a199a22681ba2b60299816425a2e5066c142179862a0a8a2863de819a8899dba899863218da2b681b896e41e419b7599086370865618b865a8ada26681b891a31241430a8a2862fd86e242188ee1578c0a89384b617aa2da3c48f061db9dce2928e923a38e8a8b7a226066a2d28b9865e184857a5dfa2667e1a18a183903e2aa80de050830601845eb1578bf60a8a286302a24e1619f8603791d215545e70a8a2861b888ee17aa266179a5fd17ac5fa00945e71b8a5ca97185e6b9e85ea004a12e37f8f2614aa2e21d6a24d066e2260a8a2862fd86e223b819a899862e184a2da15f8e6a62d89721b2a2b61b3a68ea7e9262134a2d28b9880a2d0ac09184c62e3c48f061db8e8e2928e5a8b7a2d24c8808e47aa59696e9e7e2789f862baacc68b5419b0a8a2862fd85fa184819a8b6876e507a2dd066dd664218dc215f99b262da06e195865e8ada2de51b819a31242a31e9821ba1aa4fa086879e3ea873e1d18026899a24e022a2de3deab2a768a2268b6864215aa06e1f08b46b28421ba1a905232f91d293e90866d5821a89988be00987be022a2de3cca1820a8ab2a88942a318f86428ada06e65e8b360a88b222e448bf474908625ca2b62498932426841a988a2e5086e86a32fa4fa8938f4a9508c1e08689721a288be8ad421b1ef9e269f7821a3c48be20b78b661f04c1f1a09dba1efa2de4e590963a9a2e5302c56215ca2268b68e923c14bf73ec8be741490c92d9e25215a85767dc4ad7603acad2acc0d6094824e1049e2e4e04a9780893723f1a0227f84a7395b8365296ce3299c4943249a7fa24c4937358841a4ce8b5923dc0aeb2e886b388851116ed7b2647893623da25d0c3c8fe95b894221a89b21e787b61ec85baad9830e1fb996d28cd8fa5fd985658645bb2349a3e2f79af634f80227cf90c2414904e28585ba5fc990e26698d5285eae69cba5421ffa4be2f6804200c815aa3649f347488e9268d7ea2669905250c7b21f0886a95b902a2dfa2e50c3c30e9d849039e7961123fc7b21f048bf427a2dd008d2ea00898b921ac7b21f087b223796122308e3a0dd996a95b99569b896fd218ce1a38b9641210c80a23783b2058483f67ea9211fbd0ce65a47c32a1995d16ec7ee16e87c11fbc7ee63c480343398f91fbc7ee5f796ee0fe98562589606125a56e9ce99191fbce3a40195ca1f196ca4b784065f9a56e12595da1f7ccf2b9747c31f098ed16ed0da16e47c3641ab3a5fa47033688ad516ed7f263d99267fb990d151d08624e4543817a33e8f78642839453f187819e186841e35a452350d9431133e212889889288744c31869b1618744ab065847510ec7560358b820ac839d0f4ce7202089e10e7c192093437f39a858292e436b3708dbe3f143370a8aacd0c6cda29cf43133a485ba3c142ff07d8fc2a948fb908dc63a09b86ee05da9c21e340972559cbd017d01e9aa400b148805e0df830e0028d2202590da0bf87d602590da0c396b1025c05e0028fb60df87d6148854602596beaf28b39025c05e0028d221f5830e3ed837e14885465ad836a6288c12af29b19002c30e0df87d6151852208d800a0c68b3a1f6400b34f907e1f5830e233800a02582360df85220e598aa41896bd0bfd8566274097333a69279b8a5a3348cde5ad400b1f5835e421907eb2e83160c4905608d81f60cd805e14885460028ca23338cfa3108c4622f8f12150a6ba3ab84c2025a7b6425839d025c37e14885462558406365922620f400b1f5835e421907eb2e905607d8336017908234f8dc20bf83d29ec9086151852225587d6017830e08d907eb2e868e34f835e420833607d90560bf84ae12a8dc20f48ea2396853e0c583120df8406365800a02581a610e918a9b1839662a96be6c09bf10e5d0da62798565ac40970c480962a5abc9025d0861b4897e48e400b255868e12a81f622f839601980960288b6600244ab1e789b226faec624d400b3578d3e2d6868e4d2800a25faec64b4400b2fd862a1b789b60bb824a6e2a1327dda22e002a076098a7ed0bfc35e3959026150aaea0bf88bd0c4c1f60cd805e41f90820c48701117eaea0d7431341faafe3d5905608d87d6148854625584063658dc223383120c5835e0f48cce33e84320e7c30e0df87d614885462558406365906e46291969b193ae42987ee40196be9e9811a9da987d0c4cf560c3837e1f585221518956365906e34fab760c491964eb90a640590068e488625aa43130c3837e1f5854614889561019f9a4e1886908dc05e35982364318cc611a852215187d60df830eaaf833607d87e226d8d66431907eaf28c9e25584063658d3ead9a69245d831610c918a48883129168ff6133431336589561018432462922211784ce425a48d08dcd66017aabe07d830e0df83361f5852215189561018d9641f8d3e97c82360c4aafe0e7ab7630f8c8256a96aa) (packedGroup 6 0x97c42533e9825120ec32e4058839065cda606544330dc83fa0c98d8a976843127cc5628d743b70ed97b5267c51e8f043b70ed9209113ea9e1b343b727c844e33088de43d899eb288c82421844e7cfa4fa413905268f83b62ef8a16270873eab94bbf47a9bb656a899e25c997a2ef43b71139a3e267aa8a2f88dce0eda542ab94dcf3208f1226791ea6ed897265e9bd66e49bea40a8b7eb3e9955330c49643d4bbf6f5971527cd20a267a73643d47d723787d5267c99e46f90f5267d19243d9b5e41d895611398966fb899e4598e3a237a825267c4963418de234fa7627cf989a6c4903a237837a2618ef26b0444f11397b5217c8461b3442f00a842d113c44e43d91ea6ed885e74c848a71b9622934839a27c95aa06b96aa6fb8e3a3738cc22ef9a4a267a06eac1ab127e1ad260449b91373dbb63de81ee4694bbf2ef8fc6ab3a081330c972122a4d23308ca20e4962271b8416a999e6217e879e34f89262508c8237788462fe86ca1b39d92ac1af252efdbee4879bcd217d6aa11390f647a9bb627c95aa2ef98966e4885e3409bce28d8bdab4f939a37a8d3a34f8d4247c8b927988972373a65e7e9960ab0186061ec86d6b46abf1489cbda37a4bbf47a9bb627c95aa06b8bbe48981126259a4a07f828aa02522711389f256a91ea6ed98962179bceac3920947cd1ea6ed95aa06b844e3de81ee47c9bd625b835e6af832281349f343d844e47a920a1269bb6a1a89f232787b637a80263de82d206d91a76f5a07d27cc9c225b8c8227c428b469914e0a2521f3e39a49486c946560444f43d844e46fdd32482519342a9209455cd3ea9c444f6d7895648691ea6ed915656a9ee2460a56646491ea6ed8956486915656a9ee2460a56648290763649056af28f8646f9bcea5a844d46fcbae729515748296aa43d91ea6ed849aaa291666e491566fa849a6259bce38e8be2227a8be37a8d3e46791a232790ba461a6c6a6e9b5a30581a600980fa1edaced455cd922b28dae41d8cee28a921e62691be6c4919e2619d62455521f41d989638e8372410898675892ed486c3fa101986547cd1ea6ed95aa06b8f7a07ba52a6f589668404d633578d6224b51ef002a76147ad1ea60190f547ad1ea43d920a74c91ed47ad0f612298965aa90f647c920a12695aaa1a8c9e47a520b9df9be947cdbea43d849a56a848a93d96aa6d797b66259b9247c88c238e9192939aa6947ae4f66e49e3e47a50f743d9be147cd6aa6159abd2afca122af51ef93d8d9e379aa6e2f495aa5aa98966e491eb3389bcd113d8961139a4946fdb12a2f9899464ce3aa2f989545fc406660517b0dd9ed1459d0567cf88c200251632609b09457cb9e07d513f3958f6ab4851332699fc944ac1ce9e1511f2ca86dd25dc97617ea679446c4824ed51039cf8fc143ec1aa10a50f74369be9241d07624150ef0c88a5141fd09241f50b742d90ee8d8867a82850ef19c867683f50df3d79b826f150b7845a37619ba499428c6de1b29176b1e5093975888541fe89e812aa1ab82506f4c79af10f5c05a00d83d60d5506b7358b2a99650471ff880d403c4be12c880d3fde04687f86528724fd73f58ff6195865a8424ff7af1a4313f5e36e8d0866282a4fbb89ea23a18ba29d3e8c8329054be780e8be68694f5b825a0bd209c6fa2094f2b0b3a221209e6662094f0f00a803e07c4f0b0318ebaaa64eff8ff870a8524ee77f3a3fe3b5e28e8e14e7f7cea1068a3a0b139be222898862e8a04b8f27489d62e381f5398c026396de723968e6218c86668c94e638cf864e8c54e5b79caa2a19ca45538fc5c270b4e033808025384d6a65a396b65a7a7da59f49a363389a238447eb1faa5a938cc1861884e1365497ea5be951a5834e0f3609fb5289c3fa0dca5da2894e0b382857215b9f41382df32161a0b5381df3682b85768384e0381c8e02381863681e4e07380a3fa198a0c9380c66619a863a8304dff013803207c4c3f30fa1a537ec6fa8e14df7931850602682e1304c3223044df30cba75e949ae1d36fc04200a8365087c32e362821e9d7423b08e9a6936cc1a627f4d230228d4a348a295352c08a89c4d2318ba23527fcd2227fa236196a07d348e21ab7da061150e05e1504d0f8f8a0ce19aa409334c63a8464c8f5dba69d322c9964a14c430248915150c54231086768c74c43824864682e4c3f184863a86d4c23013803207848abb67a51a22a4c1f00ba3cd302c1861324be718da1a122fcea6a5747f70268505190c7fa1fd8e3e013862118fc6468794613873a1c6197a1a117ac9b695b45e7386a839066c97200941430668141086cf064dc8be5066c97227087b20864143009819a8b7814276e8142066a2de18aa2660c1a06e192a2b6a1aa4fa25bab550c1cf522369079050e226050a26618b863e0c14143889819a8b781420efa06e196866e0c1e28626ca2b5066c62a050808a066a22619da06eaefa4f9066c142066a286022862a26ca2b619ea06e02981861878e1ea5782a3))) (q (q (packedGroup 6 0x177e48e8d9828601c81222928a62177a47d608c6fe0098f1e605cac25cd4f93031949a18a980e908a33290aa42e01c93ee3c78e763af91b247091c642592fa9879116441a4324dd98363a2a41e02a85de95f8a4a99681222f08bae3e490ce6fc580f03197d6929a4928da828601c93ee470a61e4459376048a48229285dd5f5e28e1bf91ce97291b647f878e0a1a35e4fba48d5c6d49a5bc81c6061971a908a33290aa38a5f5862a602c1f25e780aa2baa41d5f5c07290893ee470a61e445937690785de29297de85380c209c81215c6d71a00997e65c9571b18a97d65c697e716a96fd5f8c28609ba15d5f7c5aa54257d752696f25bf85aa8ea8286534977f0a7a2495d8d0ce5f2575b929865e8da56f35bc977e5d697412b0cebe1b8ac762b0a3711acd0b21ac508b12e908abb1575b5d6802619797615ecc0265eca4a68a386fe47792723e790b28dc57b3197a36a4eccf1e4ec577f03189ca18a977e8cca42e01c9f8a46ca5ca686872a906577f18a977e8daa28e1bfa6195dfc62a01c9f8a46c91b697292028a38593164a4715bcd6fe5bc802616a97275c9a3015bcd6f25bf577b499a4315bcd6f216aa3015dbc7068d556f318a89ca01c9f8a46d920216aa38a5bca3b55d8cf2a07b575b07b97570b3a2c55d1c2ce8a0574363aa2815cce14e197a1655cbc2a607b57278e2865e8ec571f01c9f8a47191065c9826e907a42a5c7a42d5c9e15a85aa1665c7ce8260d571b8e2a3028eca3b684f93ee44b81055c5c4d644ba5d15c4e42a5c3d09690c570b859909685b56f7aa781c55bce5d28e856ef3cc868a1cfaaa614f90868088f714f9c6821cf87bd1d2c2de1d28b822ac43370b080921d280d633a9232b0193e60cd8a9a78b8ad23508b495bac73e3d296c95b3ce8202385660318a62bb49a195b2c686a5f52133b68f4a4848752744855a4748fbd5abc5621978e7660d86fe4d1934e972a596686800251256a70f6abb15a7c0de16b93e55a3d532a2eac55399d28254c433f39a8eba0cf93324cda5ca46d852a000a4b92a2c076399a152948ac550a3c0da0568a8a2a8828d4f9c0920b193e55a2caea5164f3b01dac024dd4efb1b98eba3be92fe3ce53b38a3adee4ec410709b810559fce9e1ab9a1159dc846249565b3a6a8a1595cb6a5ea51eb3dba5a247a564306c979d58fd4d25e381125744a773358a7555fc09a0d655472e0a8e1489cd0248954ff55f811a53f54fb551811a53e56375c98f5e5e755e757999dd58ccf5e6f24c3f85fa172197a19118fce22651461330f861218b863d354d13a2d48b4a354ab5134bcc224b14ac73038c362b18d2d587c356ba4ac95583c08a8b155fb358a58d494e2c6494a22157ac0926ee55e73d79bbd576c32686155cf43394f1571c62a25f552f18a952d24cc1e2061818224c55ab3d79359560cf5e5a4552f826aa2245da5b5548cf5e9ff538f4e3a809541c77e657531b3069319540c97259d54eb0c983b54f0d08a4f054bb1ed8972a8354773e39aad51bc5fa0e7544741c90766de510312289c111eeafe11e44ab94d910237184a950dc00a7cf543328983b51b4cad22f5a6c21b4542f7f6a422298a41d509e3f691a870e8eb542307f82026f4541f7f682628535417350a699503cf260318ebe1c593f714aadee3e553db07b8da283453cb07d822e11c53c712b8f05364cd8a3649bb5487c32648753c3a7289314edc1120459605252c98625253b33af9d1d2b7cd522b753af39798354e6c0767de4caf3999f4922cccae22c4c0b15daed923dc69a302485721588f50dfc0720df43d32bd83d14e5c29a5d5485b216ab7930dcd8a30d537701d9a994bbccfe4bb49cb02a89c94dbc74a0aea7214a6cae24a652172e992154d6cae25c552a30219ae1252d0762524adf34e8add46bd2a246b534312ea4854ceceb6a13532f36599e14c8e9b68d1826e57e531f3668cf61b786ce061ad754c6c18ab5d4883ab58882315472f33cadc5093cb6a1cba08d089c68e0899c9e093530b21ca60d4c0e63a67542076909832081988d0d1c22a49e83450d4c35228146d344a82e511ee7aaa2786d10ccc38611ea01a0cc47e327489d645747ab1f8a6fd11bc22a1ea846e35083454bde27e8a7881e88652ef0d28a054bac4f2018860615152df249a92624c4227089a4dd4b4cc1a45da6294a3cb9207d49fb27e8c6149ec4b612e875d498da6667d851e638525f9898f71487cd8a4874ac72768ac536bcdaea374ac72b18b49496c3fa1019871495caf68e9525319da06902dcd9e02d50372f49035493c416a74523f0cb9709487dc4e7c150eb00290e93d9cf6a3d9520b28a8ba67b251f3a1aa4fa414a54147ace9a2ad414705185d146fcd8a9bb9f5e30d51a7187802e1435193861a2ba30ba2cd43dd0c2420ac713e9cec293893713bce14e9aba3d135ed0c64308cc635e4e63a1a8cc6a114b672d9a249377cb162cc8d69373c6ceb3a86d5369c6ce3984cc3150a1252efebd60714a173ed81f6) (packedGroup 6 0x7ff84a2ac49ff5128ca5e5a2448739d8f1e1288ebe1bf96ae9a38aea51284d27fd800200380866869f6647386a64bc8ffa802406701e949a0198ae22ca8486929a36a5d6a00692084d6516906e46c91c62928c2a972910637b909692b88e285aaea68ed85a65bf48e352682c6024a87633a88e240a4487526807a071848618a89c651c9fa1271c62a52681c61979472800448752680662ca8ae22a280665268b2a2b8807a27196fe169848691f84d646d9202974a46d121c4864d1934e972a596135944a8e98002279c6fe68649c78009ff654d8485019c07a071949a061806680189af02482c6079406701e949a01982ce0b19f81019c07a071949a061893218a81e6019809202a9fa27e291b648089ab9749ff124cc026a8d809224adfa2197a001189d27248344db1bf870a84f41073ad8ebe8eb40c38e997168e8407b526810601e80c2908a42e136a2820a7851b853ae3659544db2b8a33290aa42e9088f1e146862a52684da189a8ee24a80aaab8a41e298978d189e42a3c781c61d38ac28e244db90ba422853827213640c301e810652680c2924975a0a1802607694d1030c07a041949a07180c2009862624ca3663c796fe16aa3021bf981524cc1c6526810601e80c200986262b88072197a48e0a1893207596fe16aa3b2031a28e1bf96ce476973691f9116b8e81225ea8a4a2ec9aaa99697bd24cc07a52681060308026197a48e0a194d1136d732b8d83b9030cae218a81da53482868d7a48e3c7851901ec1062b8949a2ca80c28cca42a90ba41e39d807a9098a6a5a3407b030949a0418b162cca42e2b8a33290a8f1e146807a8538b2a90789c639d807212889328e28ebeb1484da473880a49f92f227a8fd23ff8c2a95ea43124cc0c25269746071949a0418b162cc80c22b8a33290aa42e3c7851a18a8ece01e85922caa41e39d80720618c22a15a1da24c91c298789ea9938c2a90c8e8a422a37243090b2320970524cedfe439880a206a43290388a6afd489742390c25cf4593274915d01ec62a90a8f1e7959e5a071949a06182a601ea38a2b0908e70c8d6a24c8416997451b39dac124fb40c3041949a2cc8b162ca8ae2030859200988965d689aa8d8a35a146a13926ac65e5cca49a146a47d164d49a2ca8ae218a89e6927a36a920832b29a9459030c1065268b322c58b2a2b88592009975a22580c284e826e1c297e68c0811f999a28d030c0265268b2a2b88072197973291f80c209b8e8226aa3b28a384da47391da202927e44589ea0478c2a0e9832a0d7a1fd26ad49a009865e5d5826e39a4897009975a7108ba2071949a06182a62259d968d9807a3c7a3022b097b22d88929225c0265d69c42071949a06180721979eb27ad9eae91f8e8201ea3b28a397b24738b6249f89e22958a6624aa28e475926e1bf81fa009949a0618ac28dc8f1a2b38f8a188a82223b92be26b89aa0de8896443407b01eac223bd841699b4593041949a2ca8ae218a81da279a4a68da93ee46d9202164a3b638b971e39ac5aa5324e2f5f781c5279c62a2798a8b8d9a35a3c78e723d89106483a5d28d549e718a80727e291c646d9106480a5d291b848739d9835041d49a0718f9204180261218b8e189a4228cca42a90ba42629b807239dac564cd933e49f91164dda41e02aaa360978f0a048972603089e685346272e3975a189a3668d8a35e3c78e5e3ad8a6eb1593324cda5ca4be927e8a393765c9a35a02a89e684e870a2da8f99279c4ba01eac224da80e613c8f4e229892d189c072197a48e926828629b8e6ab158f0a4cd933e5c991b64458f82854880a5ccac224da88a6913ac1e207a4a9121d49a5d08026071949a5d684868d8972e84e851a8d680aa3caaa35121c02652681c6197a49a121a166146a47e02a9756a8d451b29a8a89121ce6a19780720a9aa3602880aa87fa47e29aac564cd92a249f80c6279972630a8c8273c41073e4949a071862a44b851a041a4a6924a36a39d828601ca7ed041c62a5f58106121a3668d8a35e397828629bac564bf920e1e6448718a8486923a49a29b8e6a0dfaa12b15448718a818639d93ee47192fe58f874e03997625f384861568e2e3b790ca189563f8eba3aa29bac553bdc74eb60451b3e4862a44b80fa3bd851a17496fd44bd49a8cca42a90ba42639d93ee42591c690c92feb158a4a29a83c29074ef718a8f92526963e041a16a09ba2ca0b394d1041cef68d9a166926810644b837d3bdcf1e5bca36284e8e5e3ad870a041920647f90e24be8ef64338f955bcce764fb91c646d92fe4808106858970ab158a4a29a83c2856563f18a8f92526963e927a36a76496fe9208a6a4ca8c2a320563f18a8f9252696f258fa49a39a8eb60df91c64bfac561498a4a29aa4aa0f0a47d5bcc1c68c0874e5db973558fd49a0a9862a39d93ee47191b64bf920297496fe239963e292ac5691a4f93071949a06196f25c68f92608a422602a429608d49a5bc971a3e48026031975a8a391da4459822)) (q (packedGroup 5 0x55a3668d79fa284e939a8d68e8e3c14157157950a15e9f567fe870a09d8b6a7fc90b23e781071898791032c0ca7e885868d840cb15f857a7ff407b0008006157807a8d99fa2161a3623b39096499a36d01ec02601e8002071857a7d5870a7fc90b25cd97ce17e8d7aaf297865b780872618e3901ec00200181c652682a61d394d21df9735001d79a15e85627ee400301e800290b9fda001862a02180ca908810614640cb18a949a51c81c5021d49a02481c6a8d80670afa281001c00290aa42e8cc8e763c7807a7f6949a0018b8e90880662b88f624d3a596135944a134a41e021880a2c78b3e876851a52680927959e5a07184ba035818e9068d6a42c800a5f3406790aa42e3c7a332526ab06853824e8e28066909abd216ba41e2ba9941019e42a90b8e763ad84a290780664cd8526b15a43229283c1019e42a46d944a5c480861a9a1d9001d49a01e80027f6809290aa42e3c7a33207181860b181e639d8ae22ca8f6254da41d000c07a019800603280025d681568d78106b8d965684e4157000975a01e806600180ca197a48e041ae365959731041c62a4e59499000d49a01e806600180ca0248ae200981da5bf94d2000a3668daa35e09da22284e80d617383e28d881562929339000c066001949a00981da53496fe01e80ca024800292482768b2a16a035a47216985ce0f8a3b692781561bd88e1000c066001949a00981da53496fe01e80ca2b881060cf8e7660d93464d3a5ca965944a00089e6169a13e09da3a90cfe48e09da165041d49a00981da5bf80922b885a617381068eca49a1bf833e8b18a4a6bba875041ce7660d93464d39106972a596483944a9748002279a3a1032cae27e8a002801892a39d9836441920e26a400701e81c6526800618a893224a82be888865e8b14007019807a52681c6001a3668daa35e7e88f1ea41829a84e96fe09385a68c04007019949a00189c6032a4a6924a16a04182be8b2410709d950e5678aea920abd29279efa169a3b5032c06600189c627a825e5e796fe053978e16985ce13681061e3920647fa63e4be80ca8ecac4e85940cb1368f1e0328ba63e649eb526820f02496f5032ce76136a3aa85780ca9a384d6512a476021abd208349c7ac19499238ca4a0cf420f922a3aa87e9a6e1a990669254007019807a7fea00280188e27d5870a09d8b6a1e3920647fa59644d944a000800608348e301e949a238829e7e048e301e80667fea00280184867ee949a07197de) (packedGroup 4 0x53681165e5407b853a42e90882722da95be45c95a5018c06201e862a52681c60558c41093c65e926415752682be270407b00080621dd975a18a855e071949a061892a001857a73ca13a8dc90b201e8156225ae3a06396568d7418f0b389c1055c0620008782534407b018975a0718002001892a15e855e18a9cf284ea366526818655ca2220b3a35e4e6a80e8d640635268002009806207681de01e818e05594d21df876a5cd418f15780de05483e2270415701e8026526806207781da000855e07181860358ceab01aae207d839e09283e24d040630098002071949a061807a018a366055a302ae6a362af4a35a26b824e8d74157009807a018a36a7659d9a5268092000855e03781568d7ab0684e8b6a09d818e0a3c2be888406300081c6526818615f8562018a3ae8ecabd28e989ae8ea824f2ba979d018d49a000ab0615f809215780de018a49e85885f27aaa49a055a48a2da979e5ea8aea2e68b96941a47a3268d3aa3596a69fc418f056a506569415703780920b1828d018c0de5268092000855e071818612eabd25a7903e3b38b8eb2c806217ea4deaf2979e5f397865b789968c3407b000807a8da857a801407b00080060328ece15781c6542807a))))) (q (q (packedGroup 3 0xb1809e18a807a225a282b8e82ce595a42101ec002018a332027862a90b81c67f685668e28582909a41a42c855e7968ece22c950a795949a061807a05581e1027c2c62b8806290b81c68cc80027f685668e28582909a41a42c855e542807290a8f1e39d949a009809e3d881da202934e01ea5ba2caa41e2788116536833f00290c10b1c0627f6806290b81c68cc8002159a38a160a42690690b2157950a853949a0b1a2820b3a4225f38b6a45c97a90b1c06290b81c68cc8002159a38a160a42690690b21579e5a3b388b25429e56526818601e81e6055c02a73388b6af2aa06) (packedGroup 2 0x278066054a38aae6a42639e8156908a5e653497be2f18bba5e3aae25ea41572a98156058406701e80620199499054c07a037949a0248062000855e05481570f8a281027c07a018949a019949a083807b018a42e8cc800215781c652681867f68566160a38a909950a906a14e42c8732)) (packedGroup 0 0x19cefe1bc86ee85a40638fd9ffe92682368584003000855e018807a)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,4295743299996645404),(1,3392558813812908585),(2,66975412),(5,14524141822477),(8,4582072756907572776),(9,88108),(23,8072368540183188),(24,571710312943526944120529448),(25,4294053208595128879),(33,24444171807),(34,22859012653),(37,8326480673305),(45,4259435575464794824),(46,27023192721),(47,2143214871364120891942),(48,474788259269184917726055461),(50,4185966404416070185),(52,2143215221273492738599),(54,11565176787588),(64,55399466),(65,25226636711952),(71,2001325435259723785),(73,4582916079092530703),(75,4088545417140809),(78,3393052224650288779),(80,34274623550),(81,4186424630343977093),(93,20493046666767),(99,14387649782413),(101,1182800049685013090874511),(102,49641004),(103,27291900075),(104,14596634151561),(110,4296555239849501),(112,4277660736071227532),(113,8316454741559356),(114,7046784136536585),(125,105667),(129,7259959077118479),(130,8354456611933320),(134,17554799163048),(135,2182737021564630028),(136,12942928595084),(137,1903263364351371059343),(141,3838469593898505),(142,3500961730026873988),(147,2180901762968771123749),(148,617697189192352748854124687),(150,33216123572),(162,10103414633011208),(163,3392487140089952292),(168,15692379277956),(181,28367211157),(189,33747742880),(191,8425176216738978),(193,62212749),(195,23801970728),(196,31333114533),(198,8810758510844570),(199,14388858017933),(202,1894190603334339081),(204,1995748864086720455825),(205,1130826509786377854196361),(206,12673602937704487),(207,66968756),(209,1040916718496051441516177),(211,32931145365),(212,14872049183365),(214,5922058785329796),(216,3697732239498765),(218,62766766),(223,20080191621641),(227,8142873914863257),(229,7892177458063901),(235,10033596720490504),(237,108628),(242,8670639495398041),(244,22279759104525),(245,24202003093),(250,31320526470),(253,4474264344095261),(255,59091601),(256,2995972833294873),(264,14044990873741),(267,27418237575),(268,5849216727577),(270,16452051345033),(275,1116363450764034433948292),(277,8847525982609613),(279,4403268665779235474),(281,30253334161),(283,1021999239505904765320849),(286,593518497340487600275018885),(289,66321112731482866716028331766860296),(292,30253593233),(298,605593680779240394607899798),(299,16042431721685),(304,2356182993667414907051),(307,6274247718628900),(310,3392557298628977199),(311,850083565147668361745),(315,66968787),(319,7508385767961233),(328,8315629299898413),(331,32124522121),(332,114716),(335,2310066204542032763051),(336,8315629300946989),(337,17548612031642),(356,31996872334),(357,30104631320),(365,16797136160921),(366,12943197028411),(373,5567385060534812),(375,43941258178846198327909225827590476294),(376,58782236),(377,64343764),(378,59091645),(383,24989955100),(384,48808506),(388,4257602202086955540),(389,6556273527832735),(399,63822508),(400,6556824359491755),(419,24199113355),(423,6677211658778),(424,3392488166030070281),(428,14327681555922478),(430,24443120159),(431,22292655802901),(436,979424154218484304518280),(442,4040966922965891609),(448,8318176627595403),(459,4261367640240660),(466,8423451100520073),(481,11360360534662),(490,17554119155362),(496,58806312),(499,2309849960702234670221),(500,15099395086496785),(501,66975385),(502,7893827524261429),(503,4261095715124249),(504,62490254),(505,41468446),(506,17205151230611),(507,44105256),(509,12392635386505),(512,8949222596700200),(515,8597929985124405),(516,849632958894326690321),(517,3392910798193971749),(521,3697731702628367),(522,28485937692),(523,3717098084220822031),(526,10842635825865757),(527,1172757472211851555857),(528,26891067529),(532,2181821332927033873),(533,12805891771029),(534,64317093),(535,4258025172486937258),(536,17555471041698),(538,16723036162692),(542,13011110677141),(543,16799277072444),(544,14664815966901),(545,7755433906367141),(551,30256766609),(554,896255139508607269402),(559,16860476164749),(562,24199113351),(572,3697732239498761),(573,14044185307789),(574,4403585948047482000),(575,30111259176),(576,7048439728721929),(577,1485445906190815121143325),(586,2180108287208447040008),(589,1159160474497103910742668),(592,3393298928511825042),(594,8116831545887),(595,1750215465683399185),(602,39895576),(605,8984889764174495),(615,4401361821875592745),(616,1059768731788789327904808),(626,31327619725),(636,1921853866328222618151),(637,15422877698693),(638,8600752596816532),(639,8315628494592045),(641,14872049166469),(644,4205426945293897864),(645,8988677133917858),(647,45120029),(649,5845323887116),(651,6379935585079940),(652,1201144325604066430570525),(656,2092666194026312209),(659,2114708356470792),(660,2784586084132881),(662,34155126446),(668,7928874739770500),(669,832614856756345882055190),(670,4261094912966173),(671,34279874063),(677,2347049869684561501352),(679,31329723048),(684,7259960425651849),(687,4132911403723477128),(689,140407808469239922169534277672514585),(693,1206513591393204647317671),(695,4313266564174263434),(703,23380213643801),(705,577126495305366597022732),(718,6410229442165273),(725,8601229854799880),(729,2143214871367362050089),(733,6058736369181),(735,55666805),(737,34267545230),(739,62496963),(746,1118157802722487996950),(751,2180937797416389265468),(754,6056748940984852495),(755,3876132708717076),(759,59095193),(761,1626381706659359901716),(765,34286171823),(770,12673878489058825),(772,2079664646142489),(775,28501420683),(776,23124058253),(780,1534008740051973663),(781,23376048437785),(783,4257601789233224212),(796,7259957204163209),(799,2290613471667301393),(802,2290823413427354137),(803,3970782160059717797),(811,11406963394220548),(814,24202295128593),(816,16241463478412),(820,2254759108830943270412),(824,5438644695569),(835,2254760379191422638634),(838,3357094069506178098),(840,8315629300957229),(843,7470927073058957),(844,59087505),(850,16240655489578),(852,1116530049049553355745936),(856,27295577778),(862,34287992462),(868,28507683357),(873,16243075667108),(875,7444245411029359130),(876,8315628494543373),(879,28501420679),(883,2263984174132784092328),(887,4511425017169654925),(892,2182738189799930394),(893,894190648826413533176462),(894,1737062235410834150415),(895,27425580685),(896,8316454742086796),(897,2142998696932736520716),(898,4185190698959786508),(899,23380213668425),(900,542601812578346458448183320),(908,16105367230093),(910,93238),(911,31317904013),(918,8316454741559341),(920,34274623118),(921,1007260779500411312137),(923,3392911073634973741),(927,1390574301065611674935820),(949,1390112808202592697209865),(953,1390574301208135869686314),(954,114883),(956,2198555455842092605487),(958,501541105224551053938727),(962,970258039749507813892),(963,27425577607),(971,22825489685009),(973,5378642594998538279),(974,1006809256318245802502),(980,31853726349),(982,3212767088534905901),(985,4367838968524921506),(1000,2253715536025596480021),(1001,16455281761448),(1006,4401717390165993517),(1013,4402140014942677037),(1021,2180108499150053595668),(1027,16792828061749),(1030,2784864855931409),(1035,17547939893415),(1037,16385488820934),(1041,1154492870975979347059765),(1047,30252828305),(1050,15490524457101),(1051,2960719208271909),(1055,3970782161138700453),(1060,3970782161138707109),(1064,1040916718848719933753484),(1067,7473128781458061),(1069,4259573763872444461),(1079,7191378378674733),(1082,34273585311),(1083,1425709587712193041),(1085,8988395128313487),(1086,9996490889242641),(1088,30248362143),(1094,27832172177),(1095,2180488036345503111844),(1098,3699788614818142854),(1100,1173027687639737971220),(1103,300148354829225420987663996066),(1108,30254931657),(1109,66960089),(1112,5660817687215626781),(1113,130743),(1116,34288017038),(1118,9859946634293777),(1119,9998691795745297),(1124,4402422314018318908),(1129,4223403268374352037),(1130,4155541796699665),(1131,12049037999761),(1135,5850289943062),(1138,59091651),(1146,8354804513477256),(1147,66940596),(1148,17551164529835),(1154,3665026476184084),(1156,1130825698117685691357830),(1157,414275532480398515733928383044),(1158,2291069634507192857),(1159,1533938094539289625),(1161,30253355680),(1164,11978432912009),(1166,8316454204688524),(1167,4582000870678608405),(1171,8809037428513439),(1172,4258024001696200749),(1173,1811173474249858894861),(1174,12803060546075),(1175,4277449768890357914),(1176,1718832164550442772519),(1182,23668278926),(1185,2994940296313369),(1186,34279874190),(1187,14320815146638),(1189,16799269720072),(1190,73151927405050564740650467059048968),(1191,4902700979855825932),(1194,3609013347925107209),(1196,11724795279358012),(1200,34136939548),(1204,4277238524682803354),(1207,4512127189824137386),(1210,1205996162274159112031364),(1211,28642194053),(1213,4401788171226999344),(1216,15490517915813),(1218,15490518174356),(1219,34273575071),(1220,16796194523781),(1222,2309849961116707397773),(1223,1116557592922965950154896),(1224,6203463699599377),(1226,2960444330364965),(1227,19522379332113),(1238,4257460769869019665),(1241,13689750181400079),(1243,16452052925583),(1245,22279761463817),(1247,4267729238553),(1248,11565311006345),(1250,10915890115400217),(1251,849632184013104097294),(1253,23123008137),(1259,12814753959548972),(1260,3912966206672393),(1261,3356599552448143881),(1262,17555459489951),(1264,1144938178544503493051546),(1265,8213793760979624),(1266,13421814557841),(1267,63820456),(1269,8385585190298159),(1270,4511425430014730381),(1271,32126883471),(1273,8421251271969424),(1275,10281332988987913),(1277,1164148211437266816518),(1279,14595940194357),(1283,4440864526978569),(1284,2179892397837290326036),(1285,7505287215131781),(1286,8811238461095578),(1287,1737169482601117786637),(1288,4602096090902962703),(1289,4185966820771002415),(1291,1921998832548505221168),(1292,14572697432588),(1293,66972852),(1294,16861684124292),(1295,6204153852401709),(1297,34140124792),(1300,32122162831),(1301,4277589541349825160),(1303,59085457),(1306,17482178687564),(1307,3717557481992429190),(1309,7260367230887983),(1310,1626381143147302636052),(1318,16243075664012),(1321,8315629299851309),(1326,25144147601),(1335,9857678891561489),(1338,28461773333),(1342,1847814833587901177865),(1343,1848031006371625574409),(1344,4582318976636843032),(1345,7892857117761041),(1346,16034633436815),(1350,5849485163033),(1351,4472201948183065),(1352,2092666406639524364),(1353,1737170469836129591343),(1354,1938788913527321),(1355,1040916718848719931381805),(1356,22279223282185),(1361,16454879893135),(1362,4155541796699677),(1372,27418237485),(1375,5922334873558665),(1376,14039202945560),(1380,8601302889474189),(1384,4582844745842440717),(1386,4257460765699881489),(1387,17484851757080),(1393,25416001581),(1395,10877037984784),(1398,3392346601223633433),(1401,15420588350048),(1402,7048714606680713),(1406,13975333460139),(1411,8316453933578285),(1415,4510227164064459396),(1416,30248103583),(1417,4087236379032089),(1418,2181820919266419214),(1420,17482160593453),(1421,27425561116),(1424,14024820400653),(1430,16313948932749),(1431,8316453933619245),(1437,12944407876773),(1438,1913118077396995599),(1439,31856085641),(1442,1966424328747634725),(1458,16104159794829),(1466,32124524173),(1467,4313795225258123947),(1475,8597929702225968),(1480,9998210889430041),(1481,2180108711496457935398),(1484,2180108709833227913742),(1494,2199420568766400979501),(1495,17484853329950),(1496,65052),(1502,2153195623023503243312),(1503,3392557509103613990),(1526,9291426235685385),(1528,3753619318156567049),(1535,30253331089),(1536,1478302501736384576017),(1537,59087513),(1539,39621267192545221740970163275233775113),(1540,9856644067895313),(1543,64309897),(1556,1533409364335669777),(1558,6626366317419021),(1584,10527769371115054),(1602,14038112411661),(1615,8596278272615957),(1618,31871062573),(1625,34150123129),(1630,31863175867),(1634,4263158239476249),(1635,6204153847118893),(1638,8316453934678061),(1641,3392346048108444177),(1642,30254926005),(1645,15146924716692),(1646,1660425014953128468),(1648,2994729975557140),(1652,34273574542),(1654,23529861777),(1658,28505338485),(1659,4060769173009),(1660,14872046561432),(1679,30253596825),(1697,15212286405269),(1698,23129574037),(1725,59063961),(1729,14319869312144),(1731,34274635423),(1736,3844292071432464516),(1737,11839114382980),(1743,2199835731973388825),(1747,4261094912966170),(1749,8989219225161895),(1752,7471892896213562),(1806,31859234459),(1819,30248091278),(1869,31734471363),(1884,34150385297),(1890,13766353039497),(1892,28103220877),(1896,32140284588),(1902,62215845),(1910,19257708261908),(1946,25854794584149),(1994,3699591022661129),(2001,8987709010697890),(2003,23380884757065),(2004,17548748612767),(2011,2254039801739206746124),(2036,9998689912501265),(2039,14592726067728),(2041,13423693340815),(2056,34154072750),(2059,32945579709),(2087,17209454072986),(2097,14521590422153),(2103,28367202957),(2107,17552509595286),(2132,4758337853920645636),(2144,16455824940206),(2154,1182384348190868744244356),(2191,14592701903381),(2211,20218437193225),(2242,62246572),(2324,14039614823044),(2326,8600408595733648),(2355,8318177032639689),(2364,1588048768432087560),(2462,17548748608671),(2503,4205180654949845654),(2524,34139062838),(2543,2180107296821870860808),(2560,34291162799),(2660,59091615)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x439d0e684f870e85250e71c9871a8e150d77e8a0021919fcd1c4e1568e887128fa4f838faa356191a46d3c6c54e1528e1a00a850d22de10682c871683044773e088b611da3b12bccaf29238f1a84050cb91fa0f6194a3ed22dcf8222d85769268af683f508f42385828019f561cc9ff1423e36a84e87328d54f8b43c854a153860a4328e1aae240bf3e280bd422e4fa43d4677859a03219da13941fe35691b867683c503f93eae9a4304eff3bfa3b1218ebca21885553ffe362191a3f53e2cf8a15a85767e84fd326f960d3e7e13a191a1493e6dfce9a19f551c8dfce80187227d54f931c59fb93e2e3627ff85668eb4f8391e9ff615da3a53cdcf823cda3b61c3a3fd3e0e3ea91c87168e84f4f13b8dc2af290c6327acad3cdc72a1c7a3853caeec64304f1b2bba47d3bfe0b219da3011b6c6da48e4af3b4d8af22baa0f53bed0da5104ef78d686468fb49af8fc86468d7409f0299e1a07b81e68f4862a05f8f2259ea14d000c002027a42a425a4323a993f2238870a21c800ab079765000c5323bda4f6027a42a0008efa909978e1c297ca956980607495d23ed89ad3bee4f63b0a4d65c34ef7027a42a3bda42614c963607180025f28efa51783fe320a5593bed49a06181e64c7802a0248c82484934a5bf4ef70008ec21c281c63d2809e90a88e23bd81f63f087aa3a2970d3bdc0023b0809e90a8fb642581d25de4ebf33d907d3add7a243397a53a0d81e5c34e7b1599fd939ad41e8354e2f09ca14d332db7e4369b850f1c3e60f18cc9238c4b212e81c511dcaf682c409f00084760278b1e5bf97ca1c2853223894d212683fea9baa8a5eda5ce5e7978e95689de91e48e312c87821df80265cd8fb23ed8faa27082fe1258e2d027c8e211d84b214c809e2368c824c084ea4fc87aa1c2409f14c8476000870a5cd9d3223385be320a65a5348e3a5b7a722266809d38bc4fa326d1ee23a48b353690ce53544ab27988b111dc002071949a061870a11d96fe12a87522708bb20018f120af809207997ca93d85e112ad49a07181863d28bbea1a91d22708ed254fa54200182be3268bb200181e63c483e2b01a50911dc70a37080020718f4a12e949a0748fb23ed875623682fe270800a3888c822399f3e3278cc611d849a14c447730693da12a8476127a65a366ae264c744ab4f6862a350a6924c6ae8eba441d352681c60618f4a2efabbea1a908627088da3278cbe3b4904e32088e695084aa0b381d20a7961e2e48d3a9a444ab32784aa78f931d12aced232a8cc64218dc2127aaf67d484aa7ec8da2af04e035c090da5be4dfb36884ad326c02a02485520014c435c090ce5c14bb32ec856215ca3612ece30215fa3ad2e5e3aa2baa3a52dad1d24f74b33b239a5a1df84a12c7ce924dc4acf91ea15a7bea3a52b0e0f6099a1592a9d60e0094a8b8b085728924a67bc88d0a23a46ef1bba14a1b9a13d295e162852a16684f8f223978ef928fc2661bea0b11bbc6ee37e49eb7d586ee7f349e70a1827a83e485b5f89ffa09d9f55054c15284a41570269c59000c15690a80025f29096433a4325f3885aaf2a4fa9038e3a5e187c621c974d271dbc64369bbd24ccebe4fd415705597ca43697be93d98065e395d224c89af5ea89c2126848a53489ab33896dd24cd0363269e3d092c5be0f0839e083819217140e309280e296045c712ca4fa430ab1613aaec50f4d556436954d055c00205585c65e783d2534981e28f97be0ff849aa3283b6aa29dc65e39096277a47d0f4c3d2000815617189325bf86d61e0877e009973617e97866078a3e5ef91025b797caac6826658a887e0f895d124cc00216f85c717188e328f97be1bcc49a27045c717183d205586d65bf94d21df820e5cd874e1bc45c71e485c5048c06a048482b84186fe82c45c705594d25f2820e07e90da43397be5f39d32af2a4fa5b78e3a5e196d60ec43d305580020f4abd25e785c63a48f125f28aaa607acce7718c6220a43d300081563a488e25e796fe3c48f065f28a4a3b383d224c85e10f4c3d215ba0b2495a3b1005c01672144db136a3b61bea1691acc20e09e950a841a10282c8f1e1bfa28e3af91de1aca0f124ce8ca2a3a6590f4df3a800a00617c9ff60f48f1e2bd8e724a048e3170800122ddf3a8008af67fd48b37ce8282006489709ea10684093b282c420f0839f3a0999f551b5c6d638045f39ef9f39083c26e09ea031055c00217c820e0a69e1a055470b5d897cd17cc002029820e17c87925bfaeba1c28b56161a4a11e4cc820ff85311e3dfce18ea0011c2cb56425858692645f300080a617096fe17c80021708e9246e46f31899ffe15c9fb9189c58615ba3ad038c0e209245f315785f2bae8b5517cc55e15ba3b216beeba146d0968ee44d369490da69744a356c95ba43595bd0f0dbf671d439f56c90da56e42c77f3a0067ee86e61e2920647fa63e9718f35083c002029ad4e079817e055c0661d99735054c26e7e0409f855826e7fc407b7f3a00205d9f55) (packedGroup 6 0x157802637fa6b607c892a2d480aa0318af21be975a1bf811d004c72a023855e0cf85d202780a617c8c8223988da2b88a9a18a80120728b2a27841cb2b8836227b8a3614a86e68fd81ca8fc4a3790aa426908a3d23978c0a3c8a8490d8cae20ae852a0d8839d0cfc08e170872a023855e0718c8223988ce23683b23068aea18a8b9636881de28d8b160cf83c2370800a0748d6a3edae92ab74bcb8cc906e907433f0cf83c128dcda20718bca3b0825628d8b4a2b4a8e2216839d095c9ee0954bcb3688bca2d2a4ce0958ec60f0800a42e4bcb35790c20f04b970718aea18a8186079803202a80a22d48b963018bfeb5c8cfa34f8c620f0825a42ea8020744b9702880aa1578a362bc84852d4ce223a290452bccec23c09e5eb5c83c232faa39121d80e801a0027fe84867e84aeb06181ee078a85636880aab5ca8fe3194a9b0298c220d59b211bee42a908a41e50b8f3917cc1861a4a9950d8c2860d8409f78680a607b81e618a817e02743c70a789c10d8c6e68fc40830f185f22b3879a0209206480911244883620488a6a926aeae85843637ff83627d545f317c866a06da49a859a47e1be9f290f1e0fe8409f3a0f1a0f520ac82a9999f3a8a3a105298c08e295c5c2526401b8009fce7fd801a3c88e722ba8f61177ca361e69206965a5ba44486ee03185de4fba35e4dda3591bbc6ee7e84a3790aa3327f6a4229078a625a249e30ae852a1bd86e68fa452b031878a481920298f93064c9852a37ba4990aee42a8f4a4269078e5e3c88e65027c0a60048566018a42a853a3d2909809e39793663c8a651018c2ba018409f027a42923cc06223c8a55027c09e3aea4251e3c78e7f640137f6a0027f386e61e2920647f920298fa5c64c1807a698817e00481e614a8ae237b493338ba421054c1528a0492b24a9fd91cac08e1ca893216c87b247649331ec818646e83c11d2c6aaa65472b02385b21ec91151c9df3a1949fcd0b2c2ca8b147073b08b8295046ef1359ff519de06a098a129159c6ee54943377969e560cd447790a9fda909a41e0f1ce5e29a80763c242bb9869325041e38a8ec9726041a3010a3e42a7f6a42e031828d023c08e1f0428f9068f1e42c872a24c410701ca7e5023c2ba041828e8e2808e2ec981e475408f0a3a3b204182ba3c4acc62a68b968e984768ec8e723c48a4a5c9a30202389e2987935260da3b64258ec2499a3b90a3c1060ae828e15985720f18bb1159e42a9098e82ae6428f0ae867604182ba52681c67c5818615985620a3acc68d78f122aa9d9602481e6036aa02499839e8db8c5609d8b7e888a13a2378359159d49a8cca42a159970d1acc62a07845673c48a4a2a6a41e90a8e76023acc69088aea278a5ba4b2a61e4d48aaa79580923a292664dcaa0290b80da60d825e0a68bca5cc41070ae87268e29fba001862615986d68e8a3b282c866a3a49fba2c78f068ed8eb23c786b242c87060418f95159c5668ec47270ae82de19d80d3034857215b9ffd19dce922388b1e16bddce15aeb160f0456702985ad146e3c69c6447760785190f1e49a607909692843370f1a2810b7c00639ea331048c0c604842bb1f0833615a86761eda59e0ae82de2d48af227142bb15a86761eda59e00987ae0f089be0cd84d20ae903e4838b1e21c856647542bb43287123cd82ba2c78b5211d467715a867626f83360e785323bf809a26f87261e784d21c48f361d280d6b018ab22c7815a23783ee28d90fe2ab467715a89be0cd839e14c86763bfc682669802519dc9be19d84d23cd8b1e48e467726f879e1c9456b0f083361b6856a1eb87b60098efe19d84d115ad12e0cd89be0e7853215aa06ab318f1206b8a9a2d489c548ec56689251c368381b647052334709a0e06b84a1476d1da009520f1428506387a9e5476c9be4944c7334fa60515dcd3ea2045678b085767e043370cd81861a191ba31c82ca0b087ae5b28e1e7078566b234c730cd868606191bab23833695180920618686a65912d0cdc3362a9c2ca1ed8aa50cdd1da1aa879e483809248e8ceaac18c72b019232ab8847e0c3833615a523b476879e1c484d1484c9be15a520f47686aa44b91df26f830d476cfd200951d7146a3b1445d116009467740f9c8e19d51c73b69e4a4718551473c52eaf2aca9471c03e4748fc91c9d65e00946771c98675470dbbe4349bc946ed6ea3ca51b35af90da5ac4f2b93e8f29164ce4a2758a161644ad7af28ad53d1cf463d0ceda514953e154905603c9f3e3578f42aeb508f696908eb23515f3d383c144dc2c2024a7d53d1cec23f18fbe8088f46a0ba57144bc9be159e24a7e08566888511726f9999332cad2b054a5f2978cc93e4dfce3e4a005191e36a191a3fd443ce1a154508f423a49e858873291a50e74aa94fa52c4f9b3e6a0053bdcef691f507f297a47a332ca6e7fd4713439871111dcab611d8cca297907e9224a5f2978a627ff507f00685768ea47271c9907d43de48a8d785827fe456b888a24a15aa2c1)) (q (packedGroup 6 0x8fe802a018a10205ca49a18aa4a60308106800858a04741077ac9eba162acaab2c87b602680de055838e05640c33c986e217b98c291b402b000801a1b6858a00a802600680021b6858a020a3fa92980c23c6abca696871eae440c3020a3fa9298f26018802600680021b6858a96790ca926a10205c86e2ae4937a4d8935e96ea5ee17d88ee8f988ba4d58856431a4aa3fd86be4704083000808200686da1628eda1d1953e15480c201284b60f0a9364159f3e13e8009030c00200686da162808200ac7463b6855200a812654f408302087b6000801a1b6858a03087ae020c00200686da1628082041879e047c11e01ac06a72c411f000801a1b6858a04a8f4e1284107020800200686da16281061e780c5041c08218a8062000801a1b6858a7ff9f3a047816e72cabca0419a5905be0063e6872247d95525cd910605b411f1b88742047416f06b93ad020c00200686da162802602087261ef87420e7812b26f8675030cf1a030855200a81272308505030c6da38688c2142408316284b60379d7605d406300686da0008ece0c4401b00682ca000859a00680821aaa36618a80020188eda14b8746154a00210b80c22b8817e9268b2a160832a91f406300680821aaa366000806292688fe1e785828009c62048c8d2b2a4063020879e0184083000800e0208eda1d1855a23387bd020c002166800200384b61ef87421f88175006c0020068eda1d180821ee82d21ed855205f8f0d020c0020068746020858a1aa8129020c00200687463b6808205b87b2154842e2b880021ec945218a812647789be048417f3b685523d08cca3f1416f000801a1d1816d006caa600084b6006858a1d2803e015817721883c1031d1ce0f0401b0008082006879e1ec915d006c4b600981ee191801a4359c62037859e44d9396ab887e23e7aeea21880c5006c0263ff801a05bc59a1ef401b00986463c781ee2b886e21d08f82006937a0c793623bda5ba54c412b1d29c1e00f910d049c52e7f39fa27d58f2239d8f624d1a5c6b199ff1041dfce041a005048c6a28b0411f7f39ffe3e6a0067fc8f2263041071c79ff1020c0020308081031c1263e040c3168a6821d1953eb2783a203c8f460b4842e0238a9e83b408f8088fc6942a571020c0021688fd2009879e01cda4601aebca0f0406300085a2457401b1918f9e26bae3609c83b9003c02a6c940031ca808e006949a16f800e023872a0068a568eba3b28e2a0b219a949a000855e7ee827a32088e60ec879a481920296e9112448ae828e9806284f91d6314a1be0c8a24a52f812a0ad8a6e8ea406301a827a19aaeaa8548a4a018401b006800e8ec872a8e2808e1579fba03085d28eb8c822368c2a01c80c61a4977e02040c722f91d501cc0728ea82860e740c3003872a02385c27eea3b28e2855e071a30204197264fb826e0a191b684fa3aa4809d921e280c21b887068ed40838e2a38618ea13e159a60205d407339780a617ca38618e8f2208da13e05f9d92079a3a62b880764a08cad018cae22bda5d68e9400f1ca800e526808e16f811e1ca806201c82b62704073023872a003806201c83b223688e652686d600080821d59c8e4f784e60f091b213490860c886f6587a1f5020c72a023800e01886d6064949a2e385c60f0407352681221b54063023872a003811e01c83b2236825e52686d600088e215782e60188ae22f580c607d80823aaa63a18a879a481a63e05b8f4a0bf8eb2ba99f5685586f614a416f1daab161369a59047c72a003949a02385be047872a003949a1b5808e32088da048816e0e78da212aae4e0f0824a0029f3e414954505bc08e1ca800e1b5949a04788e604889c2127839e12a8bfea428b62090889642292327ce41232338e3a0ec88da2398002157828e72393de139a41a224a40e248961e876832246c411f1ca800e526808e16f806e0e740c701b949a7f6a42683584768538eba01aa63a05b862a06f9126438911214997da90c83221fca1d9018c55e01b88da0318082975a63a292862a1e692064389112018812280c9efa83f40c790a9fda909a0d611d8e5e01aa5d62928f0901cc72a0038a6101bc20e39a400f003801b1ca80fa000808e23983b2004c1a629391b1003c72a004818e023872a01c88da32085d2004800e0768da2a5788be98e83c2115aa729a7400f023872a01c83b21748012097855e78680c618a84ea006a8a2292800e1e6920643880620f188f1018e0027ff8e5e0ce400f129a42a7f6a426908a3d23978eba3028f223c29332003806e385a1da3fe86a690c401b1ca807202385d2031862a7868012097855e11d879a480930600689c20a7856601840c778680a61caa816159809f1d784d101cc0121ca818e02385c2004825e1ca88e202381c632088e623388da0ec80720768da20f0800a5fe82562d289d6067a58e7d1a86a3278df901cc8e2157809e18a85de2738e8ea288a4a01c84860f087aa074407390aa3327f680724fb80c63fc409f0718186) (packedGroup 6 0xa0800200183c2083828e3eb82ca09c80020ad80050b2c2b6ae785d10adcf323a78f6d0a3cf323b0ad0e3f08b82942a5a10a1cf76af3907a07c428395d8fc1083c3c200080063ed8fb20ae820e1e9879e76892121f0420f00080060f08fb63ec82ba27082860a3827223388da23983b232085d238e91b203e820e36882820e782b606982c729385310adc2221d5818d0a0cfb63ec82ba3cc8282002927a7cfadca0bf420f3ec827217480fa23991b20ec86e23cc8f7a3dbac0a271862a3a682b60e7820e305a6c64c58cba6f48baea3d42b701c825e0a082be01f428f2708fb607d8e861ea9e5223683b2b3c83d640342870f089c200080063ed8fb20ae828e0a18b2e0b68c0209c8aa20ad42bb3cc84b23a782fd0adc1f62368c8245da45ab3c87a90a1c00200183c23ed828607d80d21f0820aa6f87a90a3c00200183c20a189c23ed8f323db8bfe3a782da01c820a1f042873ed81f63cc8e86768a5a21ea8b362c342831d5829a08841bfb438b8a33eab1d01fc07e06f427f8eaa3f21c3a465092e362135a479072e0b21bda0f101fc07e1e68ace481a596135a3028d8882684e418f072818e092427701c80d20268511090c2aa2a2a28106fe0d682c81be83f412b04aa0d508dc9d2275928d072c1ca80c400700080063cf83c2090a4faa6b869643190c2327905234f827223688e632099f245d823509cc7c21db807109ac0721f0424b853826a90842430f080020018f3e1a2a6a20908e9e93e862218687a61eb90c21f080be1f59381090ca821f8823712eab15083dbf25af8d762f0a6c9072e0d609da0f9071c9be00a41bf209a03101fe33204aa14e907807e135aa3ebaa418f0a08266857417f05f818e90889e67fe418f09f82827f6417f83589e67ce40d3034820e8e2412b9078aee90840ef29aa489001c18e04a80061d884d215981be03b400704a800616f817d067c1ae14c417f0638762134839e03b95061df8a8504ac18e0018002090812a42a81ca08381c6097830605f819d071c242063812a42a81ca0838006000876209288da41e81c608d84d1092c18e04a824242a81ca08387c1072e38a8f4a42e7f680d2503419f08381ca067420f034820d090c00604a824217087c1090c0023a784b21579dceac542373e4827a0e7420f1899fb907cc56601b83d1072c79a0b1920698f81ca8eda3fe92786e64c9412b0638129074e04683d8c2e84241cb32d8ed505fc17e1e5920698f8e7e18d8ee504ac76204a41c7841a0b2830940e7ce41bf0aa93d505fc0ee22d863605f419f835882a82c418f00185b200080061ab8e9e12c850e00e856903cc5661344007001808203c417f8e186fe8ff40f304a876203c8f36134412b3cd9a5903cc7a6001c0061f0408f26f8171001c12a088800603c812a08880060248002036876201c80067c5ace21dbacc605f8eca023a0c672e9e567af8b9a20b417f1db8f122aaaa0105cd85a81a412b48480023a1ace216b40f30af881688840ef8e2a3d21c5a42d023e42227ca3a901ccbb28e2ab9a90940070b780068e2401b03783ce23483ee479400302380020f0801a163807101ecfda9ec407337084b603c80eeaf2874e04a84ee1f890c6002ab163278cc613e91e600f8f29006c08e000858e023801a1b583c201c825e00084b61f089c212382be0a782ce46c81723b68f422c78faa3ed82fe3aa8ab605d811a1e3807905ddb9e4369b9505cc7663d3416b54f8065023c01a52681c601c80020f0808e23988ce23683b2002812a07481c6002812a93e90ba2efae723b7904e387855a2329026203412b1d490c1023c4b603c80eeaf2874e1f089c243190c205a87e20af82ce3278ede9ae8a120324073006800201c86d652683c2023858e03cc0ee93eabca43c408f000801a01c86d6526808e0e740ef1d491c5023c74e01b89c2037878501cc00201c858e0f0808e01c801a00081c61d481d1019c0663bc408f01c83c2020d0c2236800901cc01a00080723b6945205c953e0da855203c80ee02099d2415a0ee270849e32483c9020c00201c8eda05c855210b817e2ca8ae2003862a020acb2514801a0238b3204a417300080725148eda00684b61d481c6270816e0f08faa3ed82fe0e7817223499d212741733aa8b1e029945205a93e2003842e18a84fa2b88a6604a8c022164073000915e01c85f200680020f0abca43187663b7adcd01cc01a00081c605d80720638172048c0de048a7cd063e4faaf28f8a70c407305d8072000417700681c6000874e27081260f04173032ac8d05bc3e2a5e40cb032a3327f68582909412735e8126430412b0ae9fd9049c7d6127411fb2384a2696877e90ba14e1cca419041c85a24c9fd901edfda27a9fda2448079030cb6a10f402b19d9f81006c01a1668001006c002006873600a80833b6806347191e100ac0020068736457401b00a87b60208002018852e800801a84086da162945285982621d1a3fa554871a91b406300a87b6020800200686da))) (q (q (packedGroup 6 0x4381165a14013566811a530400764d9615000c00600480021d08066000859a00140030018012000801a012806a6318e1a72c945203989c20aa9e9eae5801604888d222982222ac8162b09a55eab8892e9cb8d5698a40173b78ee23868f520269542055ac7e9f580da0f983360858016416406b0128006004801a1d380e627082aa1e1816e088404b00180120069452039800201a804a3d483c21f0abca73380c901ac006004801a019d45201a404b0018012006945212d80021d382223a783c2af287aa38dadcd006c006169804a0018012039801a019aace00088ce1568ee210fae2a95d4067004804a0a782a6097801a00083be01c855e00180e616a88ce320855a30a8ee25158e6e01d92061e6a33250b932a907404b01c801a0048006000822295783c2030a4f9006c00614e8536004875a12d800223688e63208c1a0f08dc243190c23278cc632f8d3e3578d6667c91763f940130128006006801216780c5004c006012801a019acb23b6acaa004abca047406700185a6012c01a0128006457804a006801200080660e787be1ad807d019de520e780821f0404b001859a0068012000806e0ef804a01983d26968126054404b000806e0048f320e781062cd804a3dba5a23a6a88633e8c8101bc06e004839d01fc1c601b401b034807e004879e1e980d6023800644d9c62342800207b8b422cd8aae3298cb2006408f00180d2035800259f879e009873602340d703487a61e7807e0008f7a0358f522d08b362ad87c243d907e05d40d70348012071839d034c0d600480060f080d2270816e04980de1d493e208888d205540d700185a6034c012000839e0f0810601b8b364a28bfd020c06e3d480c901fc00201f982a001407f16a8005012cb3630140130008006012807e00482c2034a6963d48082035908d034c7ae004c00201f80120ef80d201984d1034c012000804a01f8f520018edab2c80d203287c1004c002012807e0f0801293e9c89004c0023d4801227087c20af80c9034ceda1db407f01f804a001800203483c2035c4ee37087b61ebabca2b5854e34f8d66386925d034c07e0128006457807e1f8804a00184b600083c2af287aa3868e9e3a187c215580de032407f0018002012807e020ceda3cc87463efa1821ed8f422f58f7901fc00601280620888eda000807e27082ba942848e2f59d8a0b940633b68752018407f00082b6088404b001859a0124077965a5ba1bb824a0dfa35a01d8cad012c3c2020800600083c2169858e16a8eda3cc84b623688e60ec88ce01f8fc2156804201286d2ad0ac0a1ff88ca203407f0008f32001875201f82222708e9a06982ce2ad817614c91b241f8a4e03ba47501fceda12d8fb60bf40731638005004cf3296881da76840070008006083801201c807e5ba86b6ae38b421ef9da22cd84d2172942609f8ab6297817501fc072004820e001800201f87be1ab87c2794921101fc01208383c200080063cc87b23de8f72386a1822b484d201f81c23688c8102fc98238e407f3708b822cb87125bbab4a32aa86901cc01208380020018f321ee87b601c807e3de9da23dc8e1a8608ad203481c20b080be1f040d300487b60008f7a001820e3cc8f72386a1822b49da201f83c201c87ba34f87c27cf80be32f82ae2e4407f00487b608380020018f323de8f722f5ad2901cc7b63cca631004c006000801201c807e004814608380060008e9e3d49dba794813e0e7817e1f0809a28b827501fc07e004800600080731f09e5201c407f004820e000800679480f21f08242034401301f814608383c20018002134812a0e7814e06388e60ec8c823068da20358b4206485d203e801214c41933cc8ec206f8fc1035c22205f93de7238192035908651b960a270845a9cf418f0008f323a78f721b085be05f412b3cc812a2368c823068da206384ba0ef819e27081ca3da84c1072d4360aa82369bd419f36885d20b98ec2095a6a6a38418f15982220a681da76885d104acf3212c8e9e3dc84e22398c8250d8c9e67ca6f501fc0020018f3201f9e523db87c23a7807101fc07e051820e00080063cc8f6e134839e3a6820a271814eac1812a06781c9053c5660ef818d04fc56606383d101fc006000807e79481f209a407f09781460838002001855e08981f2174813e053a92e3de84d218a9c2615983be01f422700080063cca5a1051c20e00080060a3814627087c201c80d203c83e255f41f30ad8001051c27200080060f0820e0a38f3215781462b88b262cd8b2e3208c2a30681f2174822210e84d20e784c218a8bca2b08a3e41ba13907ccc8223988da16f9dba07c8b829c88226ab740f376e80f1051c2720008006083828e3cc8c06a4288da2398c8233e828217481462a48f6ead084d2abf91761598c6234f868e5878fc90a0c5be0a142730008006083828e09c826a09c8006000820e0a39dba13485660ac80d21f042730f080060008f3208382722f58fc23b488da50d427300080060838f32) (packedGroup 6 0x4008019031c11e031801601a83fe0ed945e002a76274c81525ff979e5e396de38e97ca2df97aa410837a2ea41530ff8121047c016047815206780c6002a76274c97525b8978a7fb9771067c9725ca41530318016002a76274c815238e9042067978625296dd067c0c65d3419b77a83b5054c19a047c62a031897e067806a18a81ee534801693e8f8601a862a58d997a031800a9d89d3206ca10e5b78e3a047899aac39735047c11e5ea8202054411f2eb97a9031c9b6071aa8a95b81be067801601a893e25b897a0ed9636031889e2f88d3ea9c8de9031c0c6400978e5ea97862778aca2e9907604741cb4558de5071c06a25e89b606796363de81ee00981c681f40c7031978904fcdb65ee95d65eb97923038d823378372277813d071c1b253441c332f8c9e2af40c75e480c65eb41bf5b79d32005419f01a979d064c3fa487418f0fe938d053d07605341533cba51e60e414f101929104fcaca28a8ba64b992a62be412f4ad8b01047cd8e4ac8af9005c12e1c280160ff83b6303806a364945e047814e05496be12497fe2e88b7e6e78e0e4b3816e009897204f416f06d9521054c14e04788de5af414f04b870a00583fe0ed8c0e01a8d92047893e0e981522df8afe58992ce62a8466053813f5119bda04f9b71054c12e01a870a00583fe36483b6517811e24f896e25e802606d832605b89de0549f0634992da4ab8f5e2c2416f0c98c0e6e99b3641c8406322927661f9182119818d04bc06a0479bc5005c11e00595b9047c06a05b945e0ff83b6433811e5ff80ee4009bca6e8812e3bb88e665b411f43396c21c2816e0ff83b624f806a51790ce6f28d920649f4e4b593a64b692ae4b392ba27790021268326047802625e87b640a835e882a8d6a0782ee4858be203b411f3d7811e05441935179ba105fc406054416f005aaad055c32266e4153277832630da52649d414f122a56e588ab65031caca30c406f41da9e27d3401717a806a24f814e00581520ed8c0e01b8496031817e40a816e25c944606481561b1a8d66bd925a2dfa2f28ba9ee275e8ae6a044157064814e054817e03181ae01b84960ed806a40a8156425a085064c15224f80c601b849605392266bd98aa4069bd905bc152031806e125806a05b418f36b9b8d031c14e01a9bc501bc1520ed806a053817e0d7902a063806e03196be0c9a19a80d90961b1a191031c16e063406f054806a053817e06381ae40a835e0ed825e24f848a26e80c607b89724969ee246292d6064964a01baa55064d25a2909e026d88d123229ad9031d02a0d780c659290160cba051031d02a0c9842a814a0424608d1295980c609ba809063d02a0d783b65a59aa24ff83263378b76866848a622417f054806a053897a6f189b605bc25e07b80263de8f5e9ba415740aa08681f9016b52a91a6a441535f2814f05383b6336870a05490ce6bd98ae2dd9ad5054c8de053c14e097806a24f870a36483b606b90ce400812a054964e40a835e48f821e814840654081ed054c93e06b812a400896e25e80263d7a70a41d840642987d24ea414f053806a6ed825e24f90ce5a6809604a9b4a5688199053c06a3ad41470fe883d04fc40636b412b0c9abda9ca406b6018d3201a41275d4ad5a5b840e703996bd041c10662a411f34a90a5037c37601c406b01a8d9e2f489b6379406b01a96be037806a52f40df17a811e0378123002a762ad940df0479d3203783b6362806a367a4f625b897a400ad5e0498de2327802657b932e0489181049e52a59b95ee4e7917e38e918241581232de96a1047c06a039d0ce5b0406b037893e0399d32047806a53c85ea10c83b501ac5ea04780e674c80de93d83b601a832693d893e25b925a5c8918a9b181226e3988e0dc9811048c93e25b925a5c89182959abfa62a411f17a80de03983b674c8d9e24f89b6b2880f39c980960fe986d039c0e603c9bd9031c3fa0dc80c503cc0e6037a4f603c95ba95b848a047896e25e925a365802606a9fd26e7a562451929d047db9e62a90ee6b440f303995ba03783b60c980e693d80f240a835e01a848a2dfa19901ac32624f806903cc3b60c9893e25e802606a842a460918e959914e03ca562a0298a903cdb9e4a781fa03c406b01a9e024b891965c8842a0fe925a06a897260640e703780e603bd0ce6f740e7aab80ee33880e60eda56e122810743398ad039cbb60448a2a24f8326039918a4af972210a8d2610181aa2dc81fa03c819a338986d03cc48a80940ef93daab1039c3269e340df57480de1c294d25ea9d3226a40df93d978d036d0ce5b940173618015035cf5e62140d352f96923cb96a1031ccde5c883260eb40c30c9a19242ba07d026c1de282408f33783260eba7b5020d93e8ac8832887407f7dfa292160a21901bc06e57c40770e48239012c93e22083b6362804901cc326670404b012a74d01bd6c6265967101ad5666129a922949ab1019cf8e5a8404b46291964b58ac5006d3fe6a840173639bb5004c012)) (q (packedGroup 6 0x7cf904e201847e0e1847243093de10f8d5a3718dca16e801abc288e626c87c238e87c689fa2461588572887828e8aa422f11f838611c9e2e35990c210f9f3e4149b3a104840e77899da08b88e64f2ab321f08fa63878e469c68332b33822a1ed9349095c1de77882564368dca077847e77888de10182760e1a77209c87c678b8d1a35089822629a5a52b94aa1a7828201d42c35058075095cdca09542b356290ce56342af6b990ce6ba428f3c48d0a9c742839a683b508ac1c608e41df08a81de372896a088800a0ab82b20c8839e9d8828e0a080260aec9720adc96200042b3077aa950abc1de0a9c222002896a9d8829e4368b3a6dc429f002a762ad8429b327904e9a4428f339918a9b19eda38e428718189410a0c95a43e427f306831908ac1de088800a120839209da8927cf8b866ce90c2414822a08b8fc2b07aaeaad9427707790ea0884257a8c825509cd0daaad426f51d99fd05ac16a159426b06a896610a42574349b79090da2662f917a68241df088801a202824209284167d4a67a07783b2213825625daf0d095ce3a4218416372a4ca0008a8613490be426877e14789be8e642430928dca09094ba0e7424b0068dca00090da2559b71090c01a372823b2878001089c956000422337283c1053cd96053421f28681a101ac68601a42173668ebd083c01a571420b005910107ccd462b741df006a94d076c01a22241c7006897d06fcb42596419f006a0dd05fc0164a64177350893505bc01a37d4153258883904ace0a381412323ea459047cd967f4411b2598001034c01668340c72cf87cd006c01a02fc0160f0401b2378019023e1e690e8c2e910408b067a7b501bc65a88e404ba59932d006c01a5f290da00597bd006c97a009801a25a80165ac401b006804a436897a25b806e6dc907669785da6cf98aa120930e18580be899406f25b9b720228ce625e893e101949e6f688aa6f188da230806e46ba9da01c83b5022c2324a2404b25b80166d9804a006840606d801624fad9e4609bf224f812a0ed907625e801626d88c2034af1d012c96e0059b6600680160319bc2005948a524907626d804a0ed806e6959b3e04798a101bc1222198089012c9b641d8406005893e5c89182490804a6959b3e458806e628404b25e801601288da46b98a1012c01652281220dc8db641d840624f9722023928646280fa26192d66c68c3641589da7cf8d3e0129b9a04688c61f0404b2fa804a3a18ab5047eaa26ce8351031c11e0314123b9281f61ea411f101893e9c983b6220907625e801605d89b62308e3a034916a305811a03cc8da65740d351f94829599242a2f91626279a5246b9b3a11b40c70059bbd006c97a009897a0068ae23de81b607b8f5e07640c333e89f9022cda2b66406f4c39b19006c97a00989b6006801646c80160e781aa25e896e24f8d9601b90da6dc894e45f8bba2f1918e6f69b9e47eaae2b889a5ead185da1de808a19f406f365801625b9b666fc809645f83b6460918a220a5669b19b96a9a8e3a4c3abca6279422a02406b06191b9006c9c6005c0c603483fe0ed945e0059d3201a893e01b800a9d8801a03c80c25ff800a30398aa6b48b7e6e78e3a6f68db60cb8cd6383837a28a8bce4b3a6424b940f303480c21248ba200597fe24f806a031806e006800a9d883fe0ed945e1269d3238e80f200987b625c81f2410837a6cc8a766ab95ca6d440f3400816e03c9a8e0fe8df1030c016034806e054401b002a7620ff83b63038d925179d320069aa26229b866be93fe0cb8cd60de962630e96964b397fe6eba6fa40e9f3d006c00a9d883fe0ed945e74c80c22399b82364801a6a78e3a0cb8d1d030c122047406f03180d20ff83b6126806a25e81be01b88de0098f5e00981b63de80c25af406f06f897a25b80c6034806a005893e23783fe0ed8d925179d3200990023d7806e589986e05f987901bd00259b806e5a041bf03180d20ff83b60059d3201a893e06f988a10c88de5a541bf23780c603483fe0ed801674c806a24f9886048d98a5a440d300580d2234812206f81c625c9d3262a9ad21ae9b7106fc1be0349dea048801623480c60ed806a3649d320718972077956238e958657294ed077c972336801674c80c624f81ae38e81de07cd846aaa986d077c3fa2dd8436a599a79071c1be04880c60349dea125806a07b802606d902a2dfa08506fc06a6f1812200580d20319dea0ed9d3201a8cda6a78b76621412323780d103cd87a400816d034c5ea005812203183b60059d3201a893e25b897a06f80d207780f207141df01a80c607b8f7a00981b656081db26da07d03ccd92064832606381fa45ca50e3ed959607f80f268c40d30059d3203495ee071c0c625b83b60059d3262a809661b40d303183fa06f806a25e81ee24f81c6076a52ab67918e4ab80d1076cf7a00981b6560a07d071c0c60ed893e10c41bf25b80c60ed806a0059d3224f969203c9bc5067e646776411f57883a630aab65006dbb6) (packedGroup 6 0xab98c9e414a622b358dea551a5429438f120868b6500acf12534802a086d09a427a38292d858280a41a3026aac695b83b601088de25cad6e01e884293d9226a228d0207d8d3e9cbaae637a82ca9888846182acd6b3181a23ab804e3f1810603983721c291be0c98a26546a1928658af642c8319013e6f6a1a40430268dba01e897223a8d06010804eab1830e77a8bde60183b634d8d3a9cbaae6b2b86861a0821a0f68dbe091810608d902a2df9f96821826284d421b40a9a3e341827e7f183f20e2838209187fe4f38a5a73e8b9e041823608f974e09b821909fc1a240a823e5d39192426833108fe90e1c2423740a9fdeaab95760309555013c41e013421b6ad984e6009aa5013c04e0a1415b38887fd010cd0601e8972421aca2a1a89c24309a3e34ea72eab98cc64149fb2081936e0fc804200ca5429408159081cfeab2641971df95b1050c30e270413fbc79b19030c99a267409b02683c102cecaa7ef409b01e897242180b200f91d204f9de21059f5249382a60b794ba93288ea213884a211809a0308205026e86a04f84164218e6232a90c2370819642191d201e813e77888ea0b289727d488462128416493a4ca39894ba02c82dea1a8cc693482a699e905232f8caa32790c247c954608fa73e026821a4d2413fa1a904e414903a32f8c9e42190c2474897200f80b2b5b807a05085fa1e78fb63ea8a164b789c207d9cc613e88de063830606982ba1e883b60b38f56b4682365b8813e5e8423703398a228996b5050e86a413905232f8c9e42190c24748972b5b807a6d5827e05087b6270848e23a80c20ad82fe0aa82be0b686ca1b782369508f662e48d3a42842b721b8872211a72e9aa4143a1a903a47480b201e82b6237849e05083120cd97c10c4c07a02c91d20ad88de1278142a1a903a0c784d238e954a1f942b701e87c225c80b247482b6a1a903a0c442b75f082b66b2431313483120e7427f474807aa1a903a02c827e5f280ce0cdd8a26c6954a695431f5dc94d65b891aa5ce431338e91aa1f942df65881de5c0427f65880ce5c0403f015803e00b804e0b741435fc98d6050990d02cc27e105a86a32a908643080b23708e6206590be4148cbe32794ba25c9f526c3807a77888ea211884a0b2924e93282a699e91f2551823e9cf809a08682ff4d287c1086c8420bf8359026d08625c9dce086809a0b742ff27d8aad09fc0b20ed8972b5b908609f85fa1e78bf6798892610690c2a1aa8022708f863ea904e7ec81f60bf88de2118306731849e1b381a60b382be47a90da178af16289900238442f301f857e15e9f8d0aec42e4f8ad1d09fc0b201e827e02c83b6336807a0ae90da63b97ea2dd96f90aed1d20ae427f23788c209f82bba1a903a178af1e134954abc5427f43689a106fc48e27040b325c908601e80b27789f526c388ea0b2884e212884606f82a6a1a8c9e318a67a1819086493841647c827e02a42a726f90bd081c9724d2884233eadbe02a8c6106fc97299e860a421924eb5b84821ed911a93493ba07d8fc2328839a3868c5e95582a502cd1d2421807a25c820623782ba17e879e02c8336ab980ba0bc85b61b281be1b342bb01e87c2178af1ebc58a7a134420701e88ea1f085e2a1a903abc7af1655284d2063c79e0c740c30308f11050c99a050407b0818c8206388e623688ce25cab0224985fa182807a1c2420714c818f06387b223983b223688ce320897227082baac0848a24985fa182810601eccf667c8d9a25cad6e1ec90860c490c2a1aa8fa3f0807a0cea6f5063c3fa11088e60ec88da2338c8225c833e0f080e60ffab020c8892635885fa36589624189386615818e33b918207e9b9e959a50208182e50cfc972b5b87b242190c2a1a8c9e414904e67c92de17e860a9508e5613a82b60cecd9a0ff9e3e45d931d0cdc97217e9e62249841a9884333866a2ce109a0850c4eaee96aaae9095ed7642840ab0958a0e02a82a5095c1e60958e9a0a942f333f90fe16d8c629cb834a21aa4bd02cccfe0bc85faab9892602c834e3f8abf69ec8dce316841a1b28b424b440b3ab98cfe16da6aa43f80b29dd86ca0c486cd0caeeee6b4431f00685fab5ead56213884a211a6aa31986ce1b28cfa06f431b68e899a6bf43132d0a45103ac0ea4f18ab90b7ed6e86a40c333e88da006821a38684ae6a1821a49980c10a9c6ca1b7860a3db423307d82320b7424b6a89fee6be41bb43682a609281deaa5860262a907623481ba38e42a709282a50c1c01a44f40cf03383b607787e60fe869d033c0ceaa542e755da01655542df389859109dd57a8059559033c2760ed82de237801a372800235f80ce4748e3a46c8326426a7b9033c1de1f98d7e6ff96c20c983722308e3a033900a7da42df37290aa0f042cb00687e90a3d0da2db42771808222092800a9d883b60778e3a09d9846aaa98a909dea9638e832e251a9ed026cf6aa188099095c44e1b741df09581de7788601095c1de0959e2e10382767788d66)))) (q (q (q (packedGroup 6 0x21809690681fe01c83b5025c8de02189561018d9674c801636e855e07980720ed8c1a33da65a66aacae57b810e9e983169838872b8b8a922a380c901cd5ee025a9da01c41e75398982538408725588de005808690681fe0ed9286079818d07fc0167a68dba1578cf699699aab2ba3a215b9ff22a48841063d28652f416700589c1054dd3261b83fa054958638e855e11291a29b1923605982425378c76228416759c9f0e58b41530fe81520599a0a6b9965207f8cf2043adad059c99a6884153ad6956d049ce3a05483fa049816659c9b4e58b415361ca6e65774127266837a689a6e258b40e3157802a03888e902ad83e69f926267d955e40081fe851407700a802201d89be1e7870a95b83b60059d325e180aa535973a5b8898e61495d623788d25d48feea98977102ac0aa15788de234800a40a9b569e0973638e80c25b7407701d8709038c01612589c101dc02a005855e0089d32270849632688c25e197ca53495d238e80765b740ab53495d25b788525cd40770dea88d00ac02200a89b202a82365ef402b00880aa063802a23088d245984a2038840656b821a6b1402b06380aa00a855e008821601d801a08980e101dc8ea02689b603882468d39aca6c694925229bfa9e2904a226924a252836e48898a211a81520498075091d9666c790ce5259ace572aaaa62983b60e182c278b421706380aa0088216006823700089566d9421700a818e02a802201e813e00089b6008855e23a9bf2065c00a7cf8cc6a0081f6bbe9b6651f87daaaa8076a248281063c0aa5ef413b427a02902ac02202a4127350828100ac02200a88c2234812604e818e26d91ee1289a5a03884061dfa2862649ace08696b9063c126230809904ec02200a812623097c247b97c5049c1ba03dd16668340e36db90ce6da402b00880aa00a855e0f084d204f851e038902e8e340e304f84d22609b6502ac1ba14c409b01e800101fd6da5da97825d295ca5f0407b258aad900fc07e0bc9f72161a23100ac196694402300a80221e7809a082803e25c802217e89261e7809a01e80aa03d88c29e888ae229875e07e813a03883b606380e633781260108326612a76a939a809063d0ce6b580425f340f702a803e25c802217e89261e7807a23a818e21183b61b281a603d80e662a8a265f240f7008818e1e7897217e892621186ca06983b643380e60418a265f340e336e8c1a33da65a2e080e102ac97200885faab98bde026403f008897217eaae61e7ad6e026807a74c90862fda8029cd8bdea1a90c200f88ea07d904e3ea8a160c182ba7314023008809a12289720508022026848a934839a0db8ca271b807a74c9de225c80aa1eda56e3788dea9cbaae60c2868a51b8bda05880e603d80124a540f70ed90ce400a77a5f340ab008809a122aac5008c02200ac97202687b61bc4023026807a00888c2234a73602a81a2310802a03d880263d40f7615937e65c89a663540ab00880aa03d821608d809a9cd810508dc09a0fe810e9cd88c208682360fe821a23090ce6b442376819ada07f8cf2b6b421b3658962204421703d80aa00894ee230809a9cd812a085953a6159555085c9a64df956104ad56a61595c103dc0aa008809a9cd88c222c80f65b990ce5b840f703d83b69968ba24b08372043877e07f8292450914a959a6c61149ed25f440f70dc9eea5d340ab0268022234a73603940430ed835ea44402b5fc90ce5fd402303d809a00a849601e88ea02a83b604a8022010412b00a809a125807a23a80aa0ed80f604a870a085810e0c983aa45ba5322bf82360414217026849603941e71df963904ad4be04a88b102ac9be0268dba25c8cf6366a65a66a82b606b80aa4c7841e4b441af2c9911d04ac32633794ee0fea76a45aa5660b98276a489f1903dc21a00aa86a4148c9e25c908600f90c2026849601e88ea26f826e78f80f6584812a0ed8d9a0959152085412b5fb8c2a7d6a73103de86a32788ea42190c2414826e78f904e32f8cc60b2803e6d5ad6e091a7222f681623c480f64d2886e21184f64ba81e6502812a4ef877e06ba1e26e09465086c07a5bf897200a89be026849601e88ea42190c2a1a905209b9b5657496d2534904e40e8cbe327803e5f29ed244293920868246374ad3e0588f12098934a42483b509be5423f089263cc885d098e55a79a4247b5b8dda6c18d3a350a72eab993c2211a5422e4960a2849349086e4f678f81623c4a54259d9349068d6164339619010cc42041951a039402b026807a25c8042237aac60c3a56e0ed821a068884a21daba29cb8926a22aca237986061a1868aa91802a04180e608fe73208dd09a10c402b0588029086c8461a08925068c1a2026aac695b83b60c38042237807a25c821a54f9a4693e823603983267d8a172160a18d08de56e15385e603988b20439f824269f95086c1a2026aac695b83b60c38042237821a1c280e60c99cde85d421b068809aab1830e010807a25c9086b28a86a43082ca367a72e) (packedGroup 6 0x5ac81de57440430119fe6094402b0e5aef9008c02a0108c820ff802201789b612083b223688ce0258071017c02a0108c820ff88e60ec88da233855e1ed8022017808a06e807a0f09b3aa248b8600299f2a01834608483924309f3eaa88fcaaba904e11e407b01e8322365807e0268cf266e989d026db1a30498a101fc3966da407301f85fe01c85d65dc409706e8099022c02a1e48041021cbf27f08a96a3a404300a80421ed80771268165010c3c21f08042006802214c81ba08d404347b853201088ea08b8029010c02214c81ba00a804223a813e123800a0659f3e6b29b6a628903a2524043008853206e813e002802214c81ba00a88ea02e9b567cf80421f69ac5010db2e69d986a6879b6a3bb9006266851e8ef825a030402b01d802a320a65a23983b223688ce02580da008810a0aba56e12280860c88042433985e3659219010db2a1cb986100ac09600a80e201088c2b20404300a807603680960388042022a56e12283a61fb8a3265c408b03880da01d802a0088096037895601083a60ed835e0c98432005902a88080fe344404301088de2309601010c0160109dea068404302a8042234808a4339911038c0964598e39037d8fe459810d025c0760258c8299688e60ec88da22380da0058022ac0810a037840625187c6911898a261a56e12295f61f798b1037e70a037a992433951e61c40dfa6480e1025c0da01d802a03c809604a88de03783b61fb8d9a33d88de005951637889be12281225fd40df03781a104ac88e23a819a04a98f60fd997104aeaaa200409701d802a74c97ee04a81420e980f20368076005802a261951a0eda56e26f80960489511025c07605080f226180da54683b695b89be04aa8be468a6c6467924646180160259dd9050c02a04a88de584412b01d888e005802a23a8496050410f64a90ce64940f3008802a64840db01d80f203688e623397720088c8299688da04290ce5dd40db01d80f2320a65a23983b223688ce0058022ac09786042a56e12280daa9896e1036d5ca036410b33d8d9aa0199f2306801636e9d320029f3e430829a1a38daa35aa53607c8b129bd8b1613aa9cd03fc48a0c3820903cc02a5bf40ab57f88d2637408b234990d01dc02a008862a14c81ba03c81ba017807623383b204f832201e8376022948652395b66daa34e1018d9641da7b6b97a7a6460918a31b8c6a04280fe49082fa488814e2429fd620d817a404a9a1022c3220229b6501dc1ba6574073436807d017c05e01c81ba5ac407306e88e6657405f16588e6380402b01d802a01789be95b83b6362879e005802201c88de23080aa74c810e101895604984de039412756f90ce56e410f0aca70a0c9810e38e83aa0dd916a9b7922e689938a6de40ab3628126101895602a84de57b89568ad898e58e40ab52f843253b4073157802a01d805e01c802226f812a255a56e0ed801602a835e57680e502ac9be95b902a255801600888d260180aa21fab421fe412b95b83b6005812a234818d04ac2b2ad99af660181fd01cc9be95b83b61e780160089d320028c9a459902a6d590c268f8fee9c8807225580ab21f868a16e407302a8962405a2cd017c07201d802a005855e0088d9601788c2234812a05184062558152043a7a60c583260eda65a735a60e43f81aeb02931d054c8d2039414723488c2082815104acd9652f82b2082812a433956648694f1017c076365807200a8016008814607982161018956086810e9e983160c983b633d8d9a99699aa983805e21c81ae087931e0328a8eb17421b23780e5085c02201c9b764339b71079c02200a807601c81460ac820a08595ce25588de36580160089c7a43394c25469fca079aa75085c95610188de0058022570957a53194f69c9808aa2f9c7a079c3b60c5919e983918649188722414147365801615788ea12581e608589566019dea08283b640a821a4338146617984a344a412226832e31eaa41051c9568b3824a4058146a71421b25580168b390166b542176019dea08283b607fc2ae07f90ce69f98726d1896205141ff6de9a82ab29875079c49600582b22559dea40a9fde8b3412b04a94f5063c0420639a81054e70a03881520fe821a063d0ce69f41534339871038db7a6a0985661d408759990ce598407300a916601c855e00589c21258c9a74c80760088d96021986e10189560388152043a7a60c594ea0058cf6366a65a66aa60e01789ce21c87aa06b8052095415300589c212595ed038dd3253b408701d802a459855e00589c21258c9a02180e238e81232558986a2fa41a4679186491a9ba241827a09984f67fc835a85540e34598e3a0218076255802a157801627084963268986a2f818e46783b646192469ed809724183164c24087008802a4598072157801627084963268076561808608f83b633da65a66a89ce025944e1ea84fa407833a048409704383fa33ca4f2b6b8a7e6d4408700589c2125966d01cc0e200a807600888de74c80160548956)) (q (packedGroup 6 0x27df22808850202d403f239809e00f8a85027c03e5bf88de02783fe40a83b6008a6ce3de945e005848e009812e3c4895a405a4aa437a4a1027c03e657405738aadb100fc03e0088f7a9b3805500fc03e015c056027403f02e805600f848e008802612482d202b40bb015803e1eb855e123802200980ba02988deacb920e59740bb008855e2378505027c02208e8531015c9b200fc1be00583c200e803e23781be005802e24f801e00290c27cf8f32327a6f602283b60518532008802613180ce48a9bf100fc1be00588de0f0800a008802606f848e23788d200f805605184c600583c2150802e04d855e4309f3e018904e4d283da504aec20ed832e14c405712388de06f803e008801600b855e967887a1fd8576a36817900fc03a157803e0528cea04c81be00b81ce07587ca00888de23480160078026071814613c84c603c890e01580ba027403f12388de06f802e15787ca00888d2005803e04dc03a007855e9b58f12342814a2fa84fe0bb8136059912a0fa8c260e09826a808f063a381c2042817b7cf83c105cc1728d8824e909417305c865619ca43d05ce376199a339059c76e3f38f1228e8b422cd9d01015c0564f8876503cc03a0f68519037cd72506846293440af03c925100bc0de006801602b8ea600b83c2053c03a007ac1e013402f26d80de02b807e008801a22f802626c8522008943a00b801ab07862102bc0da02b89b60378022006a63a005814e32083c2a198c61053c01a00580221fd83c2a1aa8da32640af26d80de0068016008a63621e8e2203683c247b800aa1aa4fa92f8c9e02b893a23d9c8e26c85be4c882e20e740af02b8d4210680960d940df03781470068016bc140df26d80da03780be051a4fa00691ee008802613189b201f814d037c01603783c1055ee4656b40df00587c205580da005853236589b201f893e008802626d88e642f8db205995e656080de1f9416703689b201f8022009a07e34888f62438c3e206a2ad055c0da051a4fa00691ee26c807e26d814f0088026348890e2d784cd051c01a47b8e39050cf5e6d0413f008802626c89b634840e326d89fd036c022071407f0088f79016c9b6014c022038403764281aa590401f04a80220098e4e12e84b212d8e2a12f813e036801e6638f5a05188922079026a87a399007c14204f807e39380360148e2a2398c82409805a007ae0e564414712e84b212d84be6638f5a224a2fa8bd86368224143036807e008802612c84b612f940213189b613340db01f80160368efa50a40db01f88d226d801600881c6036a00e4f493ea1ba93f9016c02200984ba12c805a00d84be8c6a32a2088356184413f26c807f39384b2016803638a84be04a813e01f89be95b8a7240c880d04fc022009812a257800101fc0220098e4612e84b200d805238aaa22396807e3df412b04a9846aa59ac6122a56eaa59ac604a98461228022009812f04b9646aa59ac6005974e0d7a23e259a18504bc12a611aa966bd9ac504ac12a6b5aa966b1974e0fe813e591837205095620518d9a04b9a8eb4fa4f66ab8c7e6a7412f051aa966b1814e0c5a60e7358ea2276974e9968ba233d8d9a008809600983fa04f9646050956206a83720058a4a33b81120549aae78f9a9e07b821e05f952e7cb877219c812e0a54153080828aafe414faa59ac60518cf65d383fa04f96460509562053a7426a7a4f678f9a8e3389aad053c372aa59ac6460918a959a6c6111a93a60481fa6aba50e6a341475d3802200983fa04f9646050956206a8a266af41435d38022009aa966b183fe126945e6afa23ea9b9a8e3379a9e27781b64e8413f0fe8022009812a6b5aa966b184962f79a3e77a98063de8d6e2e89abe6a78f5e41c8c0e06d935a2c195625ff9aad04aea966b1812a5588022009974e0a784966018f7a56a9a9d04aea966b1801600880260ff849a5179abea9b9a8e6a789de3de902a2df83b23d7a4b20ca8f12a35a5ce42d4123386a4e1042cd3e44e40572398549010cae206c8f5e3de81ee840403b52890da52091ca048803a01594623ba905e74c8041015ceea3908e2601580223dc9d3501fcd32078405751a946500ece262b88e423db8eea0058e4a40881f600e89d627480560088026501a4aa01f861e9028632192a442846aba607a407f3898ae23908f6e3ba8e5201f823275c407f0088ae23ba8016389803a108810a01f412367a94a1010c1f63928e522748e2640da54a2858041043c6128c688228ca410b0a88515030c0c2583407f0098e4201586da826807e18740ff8cba342208a1a503dc69aa5f40f303c867219ba07d03ce05619ea235038c02626c943d036c02200980da06e91d223088d2038895a09c40e335f81de0a38272b9180df3398155036cdca03d40c3529863235240bb1dda3368c5870e8be40ab8268916396409b9678885025e63a323408b3689175021d85aadc817101fc73e1ce87e101ecda216d40739548d3a02140670199639017de3e5a84047) (packedGroup 6 0xc40473678056008801626f81fe95b8de2b28818a3208c9e1b69f3e0498575004c0862fb8d9e0158022005804626f806ab28999a601a4f695b8c820588022005815a02a813a21185ba00440470218e1e3868d9e01580220058dc202e8046b28821603040470268c8200880a603b88c22fb980693d8162071815a2ca8bd23678016375800e1ac85f20598a46155818204e8046040875e08c90e69fa816a85080f102ec0862fb8e1e93d980601580220058dc2369821606189c2421a4fa05d8dd60798202320820eb8b8901021cd9e0158022005a5e63798c9232789bea1a9f3e359810a31c8eaa0638da5015c022005807e6018d9e93d80ba07c808612689be01591663a68e9eb59ab663208842032a5e6327a86a7cf8d5e2d381be20192c607640cb008811201f8b360788fd642680ca65a408701f80223678016378aca23798c9e2cd822e3a790c6270818a02140bb3a58057008805608480b908ccaba001813908be676084908242e422ba1a802206290c5089c2d255c401300494fe4edae55088c07e55c8cc1078c1e20084117821a056207a065041c02204588da041421f87a862e874420b3a5aafe3f78c4a082421b5978021072c1ca37a41ff43190c232782f501dc02201d9571078cfd6419abb9026c02233d8d9a07888da026415b008887208681e2320411307fad0d00cc0ee0448032056409b026809507dc1f6008419b0668021081c8ae0814103040821e18c864e799421f795863a7ac413b2d5909a04e420f08782220839f9d088c65e1999fa1087dfea7eb8656800420f19c9fd9053c01a3a9820e0538035033c14600580cd074c5be07441bb0139571068c91e06841b7311902903fc0fe04bc12e875881e87a412f2068fa1020c0822b6a199047dd3e73a881a75540b7006890e06e40678c4a19e208a2fd017dd3e753865a71c404b01c9f3d011c046012a43618ca401012c66604b404791ba3ea18ea419010cd0e910865283a400300095ee08796c274c8045000c00252f8022574896646c80160ff849aa9b945e5aa969202d95825a081b6277a102a35a47d000c21e5b0825e25a800200580220128e3a41591d2af2966e3e1840a25495d2010811e5a499ee460a4f658ea5664aea96a5a8ad5e321404b0de821e5b0896a000802200595d20fe8066047804a5a4918259ba566a1aa93a327805d087d0aa00dc22200d406718a8065013c62a013421b18a88d5085c62a38c404318a8041084c62a140420b18a9159015c62a01540ab18aab69026c62a026409718a8095009c62a02a40230088025031c62a031420318a95e907fc62a8c2400f18a800d07dc62a57e41f318a863d07bc62ab7a41eb18aa855079c62a4f641e318a9301077c62a46941d318a87f5073c62a37f41c718a8e3d05bc62a05b41c318a853d06fc62a30841bb18a864106cc62a34541af18a9a8906ac62a98e41a318aaec5066c62a49a419718aaa59064c62ab30418f18aab7d062c62aad2417f18a9c8d05dc62aa63416718aa8ed054c62a784414b18aab2d04dc62a77e412b18a84c9049c62a967411718a8515044c62a142410718a850d03bc62a14140e718a87bd02dc62a3de406709780b60094037000802b019802200a81ee005802600d80e63dea1023d796324339bc5039c02200989661c240b7259804100ad806039870a008802600a81aa02d83fa50ca4f633da65a78f8ba203b9b9e6f6811205440ef03b8ce2aac40b700880261c2802a06a98060198016041848a95b83b60c989668618d2e81a402b0198125000c02a38e802200983c24749b6625481c6000404fa15819e3078da2062402b5ef888e013811604d801a00b83c2694947ea1aa4fa02d9bf23319bd204a803e782802904ae4fa3e1a86a4138c9e6fc9086370812a008802625995b206aaeca6f88da20228a024f6829a354a69e0c5a4be2e8817609a8546460af0eb98989d04dc02208e404f008822a008823a05181366279de25ac837605295b212090be013414b0c88022009826a462a6c6ac29bf104dc022009ae1a54a919e5ac918600f932e56c4117008822903cc0f2a8b9066193a441004d4b6581811659a4007004800504bc64e8f540f303c812e90f40f318c8666901408f0ed80f202386621998133844a11a30ba04d023c08e19e9f6d04bc64e8f640f38de81d219aa1fe91f8c2e92a40cf6838322055404f01983c100ec03a01340bb00eab1502dc03a1ea40af00e9ab9027c03a69a407300ea6f5019c0720199bde4339bd9019c70a0ff83b600f80761eb807202780660c9945e1ee80ae3e39ba265b9bfe3bb8d324829bc902bda2e69798d23bb8d324829a35019c0665b0409f1c28022009896601d87ae01c8fc6005849a8b2407301d87ba0ff849a027a66a01c409f12684661c280761eb83fe0ed803e008802602780ae62b96c26e89bca259819102bc022009803e0ff83b601d870a12687ae027846602b90ce36296be62a89660c9913102bda3658e9a2e100982d))) (q (packedGroup 6 0x36a86a327803601140130068002008802e1f280da320a86a3278035003c14a0178195002cd0e0108636334400326d802600889b2348807e26d8002002801a034800e00483a60128052ad98b362d18b22564ad6203780d9004c07e002801624f800e0168b422d180120ed843200e4013051800200280163168cce4188039003c9b200889b6000800a00581562398032b23400326d8012008800e002801a00589b201f804e01480a20678b4200786b21a3807223988d20f7800200aac8e02c9825007c01201f80522cd81a626c801e0c5800e00282ea07e803e005893e683803a055842a466a809013c01201f89b2008802650f83023598d4e0068056013401f26d801e014c026014401f008801a00780a226d80ae01d4013009813d003c00e0f6805a06980fa0028146005893e004405b0098059003c9b2009802226d806226d80220098d2226d8022009943e006800e40a8da203e800a051801624f81a62d099b6004c1562939a0d003c9b20088012002804600380ce0fb8c5e019400f26c80220098146184807e36895920038be5018c07e348401326d802600889b23ee400b00889b201a8026006801e051801600280da7cf8c9e413806e01f8012abf85320228086011806101bc01a0029f3e4138c9e47b89b201a8dc20098146330806e06f81e67ec902a043406f006803e00baaf2ad9406b009801a00289b27cf80da327904e0818546350841a01a803e1178a22abf8cc101ac026006800a26d89b237081ba50f4067009803e0884063087a1b9017c07e4c48c81012e00e036402b006a02e082402700889b20099c3a01f802a06183be2c88b462d08066068a09e017804a0008c59012c02601f802a2c88b4670e81860688066017a02e35a801a41e814601289b6047405f01f8b222d1a09e2d0801a41ea69e026804b01a81e900ac026006814626d802a064804a307806640a80464bd806e045404b009801a00a819226d805e009807e3688c1a00a807a70e8f3e0058b1a07080029a78c9e05e402b26d802601e802a23988ce32080b602080620124083009807e006814e4c4ae7501ec91e03640630478145012cf3e01f8da2add804a30689b670e81460058b1a3168ca2333846a683803a4188155012c01a007800a012402b26d8026006801e051814a036890e247802a01880123a58081018c016b23402b036802a009403305184c6886814613180161e084a200f80ce85c402b243801a0528f3e0518016652802a00c8062023403b0a3975d009c0da00e802605380e100ec026053801ab07902a247818603d89b6000803a1ac95724bb8a063278c3ea1a80cd00ec01a00b8da200e829a7cf403b00f80ce30f402700e817e009403b01e80e201e890e0518096061803a247891a00680a204a819e07a803e232835e3688c5626d80920ba8dde272acbd024c5ce057403b26d809e01e89fe246891e01e80923d2801a0078016061812a06783c2370803a0318ead027c07a243809b051809726d808101ec022009817e26d89b20068022074809605b8079025c096006802206a8c823198da200b409726d89b20068022074891e24681ee0b58c8201e809205f82e20ba88f63778c9600d4093005808d01ec02200585f201e932205f808f93e83c101ec0160e7402b3a58f3e99d4007001802901dc16602740731a3807a307406724381b100cc0fe00c806615c807100cc12e15f856201d400f0038031021c32e0ed4077870a39e208a3c901ce37e86c88228d2406b00f835d015c03e288404705190160ed4037368809500cc83251e400f196862e20ca03d000c876b07819a000802226d89b205389fd000c00e21d8a2200081be008400321d800e028ae92288ac1e40a8c1a008813607389b626c80da069819a3489c162478dde00987560ba80fa051801624f82c6000402793e8035003c87640a8c4ea3e87f2b0781b600783da0d0834a036819a009802226c800d009c01600b803e239870203aae3d003c03e23488e607a800e059860e155875d004e4fa7cf8f3201c40070088006004809a320802626f81fe00c8b1e089802200989be07f8056005806a0118f4a597406b004809a0088c8206b83b6459802626f81fe00c8006a32815a0159d3200580e64f98fb6ae48bfa340a88a34faae67cf8cbe2ae8152211806a8f994ce04c406b0508e3a26180d5011c0120268022320803200989be07f87ae2f881220778056005802626f821900cc02626f81c9009c022004809a32081ae001a8ca0568056005808e0018075004c006015801600480765264013015802200589be07fa56e320806a1b6822a1cf8c9e4148dea9508be203940070159d3200c801201180860018025021c032004804601ac056008801626f806a666402734c8032004804601580220058025001c1a693d980600880160758092028820e41a83b63208f1200181729568f162898001011c0a6041403393d8d9e0158022005804652686d6026a5ce3208b5a15d81f69d88846) (packedGroup 1 0x6008853204680be0008022053801a003801200689b20008022053802e009800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s24557 : Store4 := (N (N (N (N (N (L 5639 206149 5639 5639) (L 42286737 66672684 42286737 42286737) (L 8202774059 16799283079276 8202774059 8202774059) (L 59095757 8389845516341284 59095757 59095757)) (N (L 27017945737 51210292 27017945737 27017945737) (L 44387977 14519709476872 44387977 44387977) (L 8036632797480068 15964430192652 8036632797480068 8036632797480068) (L 64869095 15968178830396 64869095 64869095)) (N (L 7259957204161670 58794000 7259957204161670 7259957204161670) (L 25412586125 15972888006676 25412586125 25412586125) (L 8317833031813260 21513665556 8317833031813260 8317833031813260) (lf 29151793)) (N (L 8139287 30113559580 8139287 8139287) (L 12186746441872 14523744937002 12186746441872 12186746441872) (L 45651 14317315465264 45651 45651) (lf 206089))) (N (N (L 6836920372497540 210263 6836920372497540 6836920372497540) (L 7125357093 24474840116 7125357093 7125357093) (L 96829 21510519816 96829 96829) (L 58981 8597928361883686 58981 58981)) (N (L 53287563 6414020422152208 53287563 53287563) (L 5372024291182269986 15971274248200 5372024291182269986 5372024291182269986) (L 31327621831 6626363069977612 31327621831 31327621831) (L 31332602024 8601235755161704 31332602024 31332602024)) (N (L 9575653213215756 17477335535640 9575653213215756 9575653213215756) (L 6589009423 41985598 6589009423 6589009423) (L 8389164252632206 8596688995374100 8389164252632206 8389164252632206) (lf 64875251)) (N (L 9857674860046344 24469072926 9857674860046344 9857674860046344) (L 8201201173 29976722480 8201201173 8201201173) (L 114375 27959271486 114375 114375) (lf 215325))) (N (N (L 43330181 213919 43330181 43330181) (L 7394316839 27696602166 7394316839 7394316839) (L 25416001708 6626774849970184 25416001708 25416001708) (L 118435 8316453919946794 118435 118435)) (N (L 27552717451 6414432739015696 27552717451 27552717451) (L 6588487205 14521858541582 6588487205 6588487205) (L 54368971 8386818638116876 54368971 54368971) (lf 8812479994762410)) (N (L 28093784717 17481630519320 28093784717 28093784717) (L 23802500751 29973576740 23802500751 23802500751) (L 30253883081 8390118246766612 30253883081 30253883081) (lf 126583)) (N (L 8141339 17479218785320 8141339 8141339) (L 32930883237 29979868220 32930883237 32930883237) (L 56988313 6274247689784356 56988313 56988313) (lf 200999))) (N (N (L 6977933276680327 83484 6977933276680327 6977933276680327) (L 5513169417 58822728 5513169417 5513169417) (L 5840188786643076100 5991120222297100 5840188786643076100 5840188786643076100) (L 26511909 8597929704060976 26511909 26511909)) (N (L 10615537167 24196966416 10615537167 10615537167) (L 8199096845 16383592684558 8199096845 8199096845) (L 31864494795 6626363338413070 31864494795 31864494795) (lf 34288293551)) (N (L 76309 34135363612 76309 76309) (L 12869165 14525086070822 12869165 12869165) (L 124627 14315973287974 124627 124627) (lf 55869)) (N (L 81439 23398997036 81439 81439) (L 48064167 32804497470 48064167 48064167) (L 114331 7330466055086116 114331 114331) (lf 205107)))) (N (N (N (L 71301 211277 71301 71301) (L 59064985 17479220358190 59064985 59064985) (L 5660817756472759322 5850244757067784 5660817756472759322 5660817756472759322) (L 48671 6626366559638566 48671 48671)) (N (L 7048438653193348 51211318 7048438653193348 7048438653193348) (L 23800924809 15346490689544 23800924809 23800924809) (L 52792967 5992632050796556 52792967 52792967) (L 62770887 8317006091683900 62770887 62770887)) (N (L 74257 5921852599843864 74257 74257) (L 6626779844921484 16795911120916 6626779844921484 6626779844921484) (L 106063 16789066016788 106063 106063) (lf 55913)) (N (L 41759383 54041628 41759383 41759383) (L 5516420955310679586 29975149610 5516420955310679586 5516420955310679586) (L 45591 16791216646192 45591 45591) (lf 211217))) (N (N (L 9705989 218459 9705989 9705989) (L 5263726381305709572 7473129837336628 5263726381305709572 5263726381305709572) (L 8202770973 5851894024521736 8202770973 8202770973) (L 58987 8600952018882598 58987 58987)) (N (L 44906123 7469551592681488 44906123 44906123) (L 23533541003 16383591111688 23533541003 23533541003) (L 31329723081 8596687921632268 31329723081 31329723081) (lf 29152811)) (N (L 21647138445 6345164579691544 21647138445 21647138445) (L 14911036943 31733923948 14911036943 14911036943) (L 10892384841 8174888844025876 10892384841 10892384841) (lf 64874163)) (N (L 21649239689 27421874206 21649239689 21649239689) (L 15717393941 16385212210224 15717393941 15717393941) (L 102039 32791128126 102039 102039) (lf 210207))) (N (N (L 69127 211867 69127 69127) (L 24607806119 26892341306 24607806119 24607806119) (L 8470158879 12937531521032 8470158879 8470158879) (L 124611 8319477576945706 124611 124611)) (N (L 27560059533 6133644954980368 27560059533 27560059533) (L 8199099941 14522663851022 8199099941 8199099941) (L 105037 8319473550413836 105037 105037) (lf 28613165)) (N (L 28097979017 28494047256 28097979017 28097979017) (L 32124526223 15972892200996 32124526223 32124526223) (L 28105347729 12116681580580 28105347729 28105347729) (lf 64868023)) (N (L 41760395 26887622696 41760395 41760395) (L 47532693 16246165788732 47532693 47532693) (L 47643 8596416264948772 47643 47643) (lf 199979))) (N (N (L 5509489161 12528863702046 5509489161 5509489161) (L 14103629321 58824780 14103629321 14103629321) (L 30789702341 5991532539160588 30789702341 30789702341) (L 61196965 8319478382252080 61196965 61196965)) (N (L 21378702983 7049675586696208 21378702983 21378702983) (L 23801976485 29972572180 23801976485 23801976485) (L 31863445133 6909075267811342 31863445133 31863445133) (lf 17486886587598)) (N (L 11422413333 45111324 11422413333 11422413333) (L 6588486161 14526159816742 6588486161 6588486161) (L 15725791765 12254925841450 15725791765 15725791765) (lf 17557085609182)) (N (L 10069198377856014 25009615916 10069198377856014 10069198377856014) (L 16929599868054 16247778498628 16929599868054 16929599868054) (L 128715 6626916047021092 128715 128715) (lf 210235)))) (N (N (N (L 71303 215375 71303 71303) (L 20003 26889195566 20003 20003) (L 25145726619 11014210853896 25145726619 25145726619) (L 114335 8174891259944998 114335 114335)) (N (L 71179 53577292 71179 71179) (L 31317117577 15347295998984 31317117577 31317117577) (L 10890808841 8174063136557068 10890808841 10890808841) (L 8671741968485542 8599305704218684 8671741968485542 8671741968485542)) (N (L 6581132809 15414409051160 6581132809 6581132809) (L 8316454338906252 29974151206 8316454338906252 8316454338906252) (L 6020685853485732878 6274108103346196 6020685853485732878 6020685853485732878) (lf 55857)) (N (L 48049811 130076 48049811 48049811) (L 25146254995 15972893773866 25146254995 25146254995) (L 111315 16791485081650 111315 111315) (lf 210195))) (N (N (L 18106885 207203 18106885 18106885) (L 24338844293 58812468 24338844293 24338844293) (L 16017965 8314800089090056 16017965 16017965) (L 118501 7330466860392490 118501 118501)) (N (L 6047408653 11976528377872 6047408653 6047408653) (L 25144678027 15346760174604 25144678027 25144678027) (L 8177645701663940 8174887770284044 8177645701663940 8177645701663940) (lf 65919723)) (N (L 23794622089 24199063576 23794622089 23794622089) (L 8468059663 14522669618212 8468059663 8468059663) (L 10892382737 12251947361300 10892382737 10892382737) (lf 30722613)) (N (L 42283669 58801182 42283669 42283669) (L 15717386773 29977246770 15717386773 15717386773) (L 23374409 16245755795536 23374409 23374409) (lf 220447))) (N (N (L 37556871 51191824 37556871 37556871) (L 31050256007 58815546 31050256007 31050256007) (L 90785 8386818101245960 90785 90785) (L 117349 8315767530480688 117349 117349)) (N (L 7189451020506244 17477333438480 7189451020506244 7189451020506244) (L 14645746219 14525079779342 14645746219 14645746219) (L 14651005453 12116139991054 14651005453 14651005453) (lf 31871060172)) (N (L 7330465535301768 12803044293660 7330465535301768 7330465535301768) (L 32123997839 16385209064484 32123997839 32123997839) (L 14390073069712 13491071125540 14390073069712 14390073069712) (lf 66975475)) (N (L 12803069781130 27424495656 12803069781130 12803069781130) (L 32932981413 16795921606716 32932981413 32932981413) (L 6237280849675981850 7330053738222628 6237280849675981850 6237280849675981850) (lf 216367))) (N (N (L 4757210232804084740 12392902453294 4757210232804084740 4757210232804084740) (L 14105727497 58825806 14105727497 14105727497) (L 30791801541 8595176093132812 30791801541 30791801541) (L 64342725 8601228238968880 64342725 64342725)) (N (L 27824824975 7191375148781584 27824824975 27824824975) (L 23264578189 14522665423892 23264578189 23264578189) (L 29717011085 8386818906552334 29717011085 29717011085) (lf 17486885526702)) (N (L 28628560517 34136939548 28628560517 28628560517) (L 10699422554935312 16246160021542 10699422554935312 10699422554935312) (L 32940337813 14316510158890 32940337813 32940337813) (lf 17557085609182)) (N (L 21381328527 7262022529488940 21381328527 21381328527) (L 93849 16385220598864 93849 93849) (L 113245 12941289617444 113245 113245) (lf 198973)))) (N (N (N (L 83595 212309 83595 83595) (L 85667 17482441595950 85667 85667) (L 17205151229082 11291504691208 17205151229082 17205151229082) (L 15491736383648 7331290957248550 15491736383648 15491736383648)) (N (L 19682827 114851 19682827 19682827) (L 8174891678910600 14525078206472 8174891678910600 8174891678910600) (L 14114132489 6203875723856908 14114132489 14114132489) (L 31333140648 8390123615475772 31333140648 31333140648)) (N (L 10876099081 6555858496933912 10876099081 10876099081) (L 8468586027 28366684210 8468586027 8468586027) (L 32132404879 8596276678510612 32132404879 32132404879) (lf 27566641)) (N (L 78361 23126890526 78361 78361) (L 8527424074368146 16795916888106 8527424074368146 8527424074368146) (L 111255 15968193531964 111255 111255) (lf 214297))) (N (N (L 51712645 215971 51712645 51712645) (L 8034429471640226 26891292726 8034429471640226 8034429471640226) (L 49641141 8174200038640648 49641141 49641141) (L 117411 8315766725174314 117411 117411)) (N (L 4829408839209325572 14175560022032 4829408839209325572 4829408839209325572) (L 8245123388097674 15972885909516 8245123388097674 8245123388097674) (L 8177645701663880 6909074999375884 8177645701663880 8177645701663880) (lf 62772939)) (N (L 21647137417 25004373016 21647137417 21647137417) (L 14914706983 14523743364132 14914706983 14914706983) (L 21271057 16787446987796 21271057 21271057) (lf 32946899124)) (N (L 29167530633 17478145039400 29167530633 29167530633) (L 47539877 16246163167282 47539877 47539877) (L 56994505 16798732839016 56994505 56994505) (lf 204069))) (N (N (L 43851399 30107578392 43851399 43851399) (L 8104935117636742 27432884296 8104935117636742 8104935117636742) (L 102083 8390116636153864 102083 102083) (L 28625477 7331292299425840 28625477 28625477)) (N (L 73231 7259957187075088 73231 73231) (L 14642600485 15971275821070 14642600485 14642600485) (L 5984585725245949964 16376747580430 5984585725245949964 5984585725245949964) (lf 16317982808236)) (N (L 40708755 12804386476060 40708755 40708755) (L 16378903743630 15347303863334 16378903743630 16378903743630) (L 43603 16789606033444 43603 43603) (lf 65918651)) (N (L 9998691925767188 17483245332520 9998691925767188 9998691925767188) (L 93751 31730751550 93751 93751) (L 128733 8596691142857764 128733 128733) (lf 207153))) (N (N (L 27017941639 12531146714164 27017941639 27017941639) (L 31317118629 130272 31317118629 31317118629) (L 8036632798268098 12253578421260 8036632798268098 8036632798268098) (L 118375 8316454993688626 118375 118375)) (N (L 27824823943 17481628422160 27824823943 27824823943) (L 31855040141 28358769684 31855040141 31855040141) (L 31863442061 11703824700436 31863442061 31863442061) (lf 29153873)) (N (L 14588969297028 12806265531420 14588969297028 14588969297028) (L 46489233 16795915839526 46489233 46489233) (L 7755433910044820 12255731147824 7755433910044820 7755433910044820) (lf 205711)) (N (L 15277240429710 17482172635180 15277240429710 15277240429710) (L 24474898584 16798746208360 24474898584 24474898584) (L 47693 8386821859342372 47693 47693) (lf 209815))))) (N (N (N (N (L 9735 209221 9735 9735) (L 59064991 7471479764576302 59064991 59064991) (L 8471209515 16799286225004 8471209515 8471209515) (L 58043085 8600951750447140 58043085 58043085)) (N (L 27022140041 14592999467062 27022140041 27022140041) (L 61166247 15344343197704 61166247 61166247) (L 20746823 16239308101644 20746823 20746823) (L 61198023 16243057785916 61198023 61198023)) (N (L 7259959083474570 66658320 7259959083474570 7259959083474570) (L 31859235493 16246155302932 31859235493 31859235493) (L 8318658068976780 14315164835860 8318658068976780 8318658068976780) (lf 56913)) (N (L 14430743 48788508 14430743 14430743) (L 91699 14525087119402 91699 91699) (L 48729 15966582919216 48729 48729) (lf 203021))) (N (N (L 3412485 214359 3412485 3412485) (L 5262036981152760836 15418174501940 5262036981152760836 5262036981152760836) (L 8202775085 15964429144072 8202775085 8202775085) (L 51779 16789862906918 51779 51779)) (N (L 40705675 6554757911556112 40705675 40705675) (L 5372023466279846922 15972884860936 5372023466279846922 5372023466279846922) (L 31327621829 8174475453420556 31327621829 31327621829) (L 120427 8601373194116200 120427 120427)) (N (L 9575653213215752 7048714587756568 9575653213215752 9575653213215752) (L 14911036967 55394366 14911036967 14911036967) (L 8389164252630158 6274932737073172 8389164252630158 8389164252630158) (lf 65923827)) (N (L 19253271211016 7471889933956126 19253271211016 19253271211016) (L 15719492147 15972895346736 15719492147 15719492147) (L 126687 31180509246 126687 126687) (lf 217373))) (N (N (L 51718789 215421 51718789 51718789) (L 5299825684777029154 28501911606 5299825684777029154 5299825684777029154) (L 8471211567 12112897794056 8471211567 8471211567) (L 124651 8386822664648746 124651 124651)) (N (L 27560057483 6555170228419600 27560057483 27560057483) (L 8200149547 15346492262414 8200149547 8200149547) (L 53843595 8597924872222732 53843595 53843595) (lf 121453)) (N (L 28097979021 27420301336 28097979021 28097979021) (L 32124526251 14526159292452 32124526251 32124526251) (L 28105872017 8601224480872468 28105872017 28105872017) (lf 66973427)) (N (L 15481371 7049678807921704 15481371 15481371) (L 49638053 14526165583932 49638053 49638053) (L 15422343712920 6626091413294116 15422343712920 15422343712920) (lf 202023))) (N (N (L 70153 99868 70153 70153) (L 14103629349 66687048 14103629349 14103629349) (L 5840189336398889988 6624438924614668 5840189336398889988 5840189336398889988) (L 62247653 16378886650928 62247653 62247653)) (N (L 21378702987 6556819495873552 21378702987 21378702987) (L 14645746213 16385203297294 14645746213 14645746213) (L 28105348749 6626775655276558 28105348749 28105348749) (lf 34288291535)) (N (L 3898878483 12804923349020 3898878483 3898878483) (L 6589010449 15349719791654 6589010449 6589010449) (L 108179 15965240741926 108179 108179) (lf 30726717)) (N (L 10069194215795726 24204306476 10069194215795726 10069194215795726) (L 48064151 32807643198 48064151 48064151) (L 108235 8174890991509540 108235 108235) (lf 214325)))) (N (N (N (L 75397 212301 75397 75397) (L 59064977 25010140206 59064977 59064977) (L 25416263339 6202088480577544 25416263339 25416263339) (L 115423 6626778876502054 115423 115423)) (N (L 7048439726935172 48842298 7048439726935172 7048439726935172) (L 31319216805 14522125405192 31319216805 31319216805) (L 54365831 6203738284902412 54365831 54365831) (L 62770855 8177093236006972 62770855 62770855)) (N (L 2285640201 6132958833949720 2285640201 2285640201) (L 8316454742348964 16797521733652 8316454742348964 8316454742348964) (L 14919441935 5851895635134484 14919441935 14919441935) (lf 28627537)) (N (L 40185479 34145344540 40185479 40185479) (L 5516420680164066322 14526160865322 5516420680164066322 5516420680164066322) (L 42567 12943194355762 42567 42567) (lf 213265))) (N (N (L 18094597 221531 18094597 18094597) (L 24338846373 27427641396 24338846373 24338846373) (L 16021037 6203737748031496 16021037 16021037) (L 54851 6274935689863210 54851 54851)) (N (L 53302923 15413601644560 53302923 53302923) (L 31587130027 16795907975176 31587130027 31587130027) (L 29180138121 6626775386841100 29180138121 29180138121) (lf 32298539)) (N (L 23794622093 6415533324393496 23794622093 23794622093) (L 8468059687 32791128159 8468059687 8468059687) (L 21274189 8315626333429780 21274189 21274189) (lf 65922739)) (N (L 42283671 27690310686 42283671 42283671) (L 8201194005 16797529073712 8201194005 8201194005) (L 126615 15969267273796 126615 126615) (lf 213279))) (N (N (L 3936775 13421542128656 3936775 3936775) (L 31050257063 27429214266 31050257063 31050257063) (L 96945 7331286930716680 96945 96945) (L 124579 8390121199556650 124579 124579)) (N (L 27560057477 6555857423192080 27560057477 27560057477) (L 6051088909 15347297571854 6051088909 6051088909) (L 14649955909 8390117173024780 14649955909 14649955909) (lf 28613165)) (N (L 6203464102779016 58798104 6203464102779016 6203464102779016) (L 23533014671 16246159497252 23533014671 23533014671) (L 30253882001 12254120535076 30253882001 30253882001) (lf 17487962426550)) (N (L 49102491 17481634713640 49102491 49102491) (L 64318117 16247776401468 64318117 64318117) (L 42571 6204153822991396 42571 42571) (lf 203051))) (N (N (L 9804456457 30107581470 9804456457 9804456457) (L 6587435529 66689100 6587435529 6587435529) (L 27567426181 6202638773266444 27567426181 27567426181) (L 64346853 8389847126954032 64346853 64346853)) (N (L 23526186631 7190413076100112 23526186631 23526186631) (L 23801976461 14521860114452 23801976461 23801976461) (L 31864494789 7331287736023054 31864494789 31864494789) (lf 17486886587566)) (N (L 11422415381 34136414236 11422415381 11422415381) (L 12868137 14527770435622 12868137 12868137) (L 6128983214411523140 12942120613930 6128983214411523140 6128983214411523140) (lf 34291182814)) (N (L 5155429569463331854 17479756706860 5155429569463331854 5155429569463331854) (L 93877 16383606840388 93877 93877) (L 104091 8175028430464036 104091 104091) (lf 212283)))) (N (N (N (L 75399 216399 75399 75399) (L 22051 15420588857390 22051 22051) (L 33737762475 6624438387743752 33737762475 33737762475) (L 30255981217 8315628749348902 30255981217 30255981217)) (N (L 3938827 54101582 3938827 3938827) (L 46486153 15348101308424 46486153 46486153) (L 14114132549 8314800625960972 14114132549 14114132549) (L 27562537 8319479992864828 27562537 27562537)) (N (L 10876100105 21246262296 10876100105 10876100105) (L 8316454742345868 28364587050 8316454742345868 8316454742345868) (L 6020685853485730830 6625951826855956 6020685853485730830 6020685853485730830) (lf 28615217)) (N (L 41758343 22590017566 41758343 41758343) (L 6556824359486610 16246161070122 6556824359486610 6556824359486610) (L 114393 25274907708 114393 114393) (lf 206101))) (N (N (L 37032581 205711 37032581 37032581) (L 30783396517 34150115380 30783396517 30783396517) (L 16017949 8385168833792008 16017949 16017949) (L 120549 8174891796815914 120549 120549)) (N (L 10342375949 12388846811152 10342375949 10342375949) (L 31590276779 14522663326732 31590276779 31590276779) (L 7614145052117128 8315625259687948 7614145052117128 7614145052117128) (lf 62248651)) (N (L 28089589385 15417630288920 28089589385 28089589385) (L 14914706987 15347303339044 14914706987 14914706987) (L 21274129 8597238751192084 21274129 21274129) (lf 30714421)) (N (L 40184457 66665502 40184457 40184457) (L 10840916898629652 14526162962482 10840916898629652 10840916898629652) (L 23374361 16383194750032 23374361 23374361) (lf 198949))) (N (N (L 39654023 11222520970264 39654023 39654023) (L 6415535501558918 34150118458 6415535501558918 6415535501558918) (L 49373344 8597924335351816 49373344 49373344) (L 30724709 8597242509288496 30724709 30724709)) (N (L 14041896524426 7189451003418640 14041896524426 14041896524426) (L 14641550861 15349713500174 14641550861 14641550861) (L 14649952781 12940773718030 14649952781 14649952781) (lf 31871060140)) (N (L 13380115 30106205212 13380115 13380115) (L 12118160657550 16795915315236 12118160657550 12118160657550) (L 15421268400272 14315704852516 15421268400272 15421268400272) (lf 66975467)) (N (L 8194894349 17482440023080 8194894349 8194894349) (L 32932981397 16797532219452 32932981397 32932981397) (L 114397 8174478674646052 114397 114397) (lf 198961))) (N (N (L 4758337232222555140 12530341407790 4758337232222555140 4758337232222555140) (L 23800925861 66690126 23800925861 23800925861) (L 28642216581 11291505739788 28642216581 28642216581) (L 64342693 12943168665650 64342693 64342693)) (N (L 27829019279 7261743893483536 27829019279 27829019279) (L 31855040165 15348104454164 31855040165 31855040165) (L 31864494733 8319473818849294 31864494733 31864494733) (lf 8953285932850350)) (N (L 28635902613 12805997094940 28635902613 28635902613) (L 46489261 16247770634278 46489261 46489261) (L 32941386389 16240655521834 32941386389 32941386389) (lf 197891)) (N (L 7821947101064334 7473128763594796 7821947101064334 7821947101064334) (L 92841 16248990390376 92841 92841) (L 24422989 7331290688813092 24422989 24422989) (lf 203069)))) (N (N (N (L 99979 214357 99979 99979) (L 87715 28499814446 87715 87715) (L 17205151224986 11703821554696 17205151224986 17205151224986) (L 15491736379552 8175715893671974 15491736379552 15491736379552)) (N (L 37558923 114755 37558923 37558923) (L 87595 15349711927304 87595 87595) (L 5912387943877872708 6626088192068620 5912387943877872708 5912387943877872708) (L 16042568028328 8601229849581628 16042568028328 16042568028328)) (N (L 10884489741 7189177199251480 10884489741 10884489741) (L 6589011471 29977296946 6589011471 6589011471) (L 32132402831 8174201649253396 32132402831 32132402831) (lf 41521)) (N (L 19244814706696 23395327006 19244814706696 19244814706696) (L 8527424342803602 15348380230704 8527424342803602 8527424342803602) (L 108231 16243071440956 108231 108231) (lf 220441))) (N (N (L 39131781 199555 39131781 39131781) (L 8033879178167428 15420590954550 8033879178167428 8033879178167428) (L 49641133 8314937528044552 49641133 49641133) (L 120551 12942094923818 120551 120551)) (N (L 4830535838627795972 37763088 4830535838627795972 4830535838627795972) (L 8245948021818506 16247763818508 8245948021818506 8245948021818506) (L 8177645701662856 7331287467587596 8177645701662856 8177645701662856) (lf 62772907)) (N (L 23794621065 7261744967225368 23794621065 23794621065) (L 14914706959 14525085546532 14914706959 14914706959) (L 28105874121 8598475701782548 28105874121 28105874121) (lf 32946890932)) (N (L 56967833 7049266491058216 56967833 56967833) (L 47539861 16383602121778 47539861 47539861) (L 56994457 16386952846444 56994457 56994457) (lf 207141))) (N (N (L 52240007 51195928 52240007 52240007) (L 8104935922943110 27701320776 8104935922943110 8104935922943110) (L 104131 8601222870259720 104131 104131) (L 28625445 8175717235849264 28625445 28625445)) (N (L 6316368399 15416554445840 6316368399 6316368399) (L 8200149517 15972886433806 8200149517 8200149517) (L 5984586550283113484 6625951021549582 5984586550283113484 5984586550283113484) (lf 31869474988)) (N (L 47000211 14041341775900 47000211 47000211) (L 16378768215182 15348109172774 16378768215182 16378768215182) (L 42515 11704633152550 42515 42515) (lf 17488499299514)) (N (L 9998691925767180 58806312 9998691925767180 9998691925767180) (L 8470160935 31733897278 8470160935 8470160935) (L 113307 6274934884556836 113307 113307) (lf 197939))) (N (N (L 20573393541 14592731031604 20573393541 20573393541) (L 46486183 15343269451784 46486183 46486183) (L 7473132551373956 12940773193740 7473132551373956 7473132551373956) (L 27577895 8597929972496434 27577895 27577895)) (N (L 27829026447 7262018771392528 27829026447 27829026447) (L 23801973389 29969382420 23801973389 23801973389) (L 31867640461 12116141563924 31867640461 31867640461) (lf 29153841)) (N (L 14592728181394 47737884 14592728181394 14592728181394) (L 46488233 16797526452262 46488233 46488233) (L 8600134121530516 12942925920304 8600134121530516 8600134121530516) (lf 206083)) (N (L 15277104901262 27693980716 15277104901262 15277104901262) (L 95803 16798749354088 95803 95803) (L 24418845 8597928093448228 24418845 24418845) (lf 222127))))) (N (N (N (N (L 4650039322884967428 213321 4650039322884967428 4650039322884967428) (L 42283665 24204830766 42283665 42283665) (L 5660817894048293914 16799551514734 5660817894048293914 5660817894048293914) (L 30122813644 8390120394250276 30122813644 30122813644)) (N (L 5921439234722948 30112564790 5921439234722948 5921439234722948) (L 31317118601 29972566024 31317118601 31317118601) (L 54366919 16376747056140 54366919 54366919) (L 61197991 16380497263676 61197991 61197991)) (N (L 7259959083474566 30104631320 7259959083474566 7259959083474566) (L 31855037069 16247765915668 31855037069 31855037069) (L 8318657665534092 15964432289812 8318657665534092 8318657665534092) (lf 56881)) (N (L 14433815 52465692 14433815 14433815) (L 7933291059 15349720840234 7933291059 7933291059) (L 45639 16241460828208 45639 45639) (lf 204045))) (N (N (L 9703941 210267 9703941 9703941) (L 5263726381306497570 25011713076 5263726381306497570 5263726381306497570) (L 8202775069 16239307053064 8202775069 8202775069) (L 54887 8319477040074790 54887 54887)) (N (L 44899979 7047339124469776 44899979 44899979) (L 5372024290913567754 16246152157192 5372024290913567754 5372024290913567754) (L 28104297097 8315212942824460 28104297097 28104297097) (L 29153899 8601373730987116 29153899 29153899)) (N (L 9575653213214728 7189452077160472 9575653213214728 9575653213214728) (L 8468585999 31193907304 8468585999 8468585999) (L 8389164117101710 6626776460582932 8389164117101710 8389164117101710) (lf 64349875)) (N (L 19253271209992 25005945886 19253271209992 19253271209992) (L 7126927893 16246162642992 7126927893 7126927893) (L 114327 31717382206 114327 114327) (lf 218397))) (N (N (L 51726981 219517 51726981 51726981) (L 5299825134215644166 58813494 5299825134215644166 5299825134215644166) (L 8471211551 8174887233413128 8471211551 8471211551) (L 120515 16240641866794 120515 120515)) (N (L 23257750149 21244165136 23257750149 23257750149) (L 6588487181 14522126978062 6588487181 6588487181) (L 54367883 8316999649232908 54367883 54367883) (lf 55885)) (N (L 23798817417 27688737816 23798817417 23798817417) (L 23802498703 14527769911332 23802498703 23802498703) (L 30253883025 11429486808100 30253883025 30253883025) (lf 66973415)) (N (L 15482395 25008567336 15482395 15482395) (L 49638037 15971287879740 49638037 49638037) (L 47691 8174203796737060 47691 47691) (lf 207143))) (N (N (L 3359904263 11979107884062 3359904263 3359904263) (L 6587436553 27702369356 6587436553 6587436553) (L 5840189336935760900 11015017211916 5840189336935760900 5840189336935760900) (L 64344805 8176266991667248 64344805 64344805)) (N (L 23526186635 24465402896 23526186635 23526186635) (L 14641547789 16795909548046 14641547789 14641547789) (L 31863445189 12113703100430 31863445189 31863445189) (lf 34288291503)) (N (L 7121154581 14041878648860 7121154581 7121154581) (L 12869161 28363488294 12869161 12869161) (L 109141 16377557605414 109141 109141) (lf 13378460767533116)) (N (L 10069198377858070 6556823253969964 10069198377858070 10069198377858070) (L 64843443 15971289976900 64843443 64843443) (L 128723 8315628480913444 128723 128723) (lf 213303)))) (N (N (N (L 83589 216397 83589 83589) (L 15414813339792 17479757231150 15414813339792 15414813339792) (L 25416259227 6624300948789256 25416259227 25416259227) (L 114383 12116924325926 114383 114383)) (N (L 7048439728771718 51213370 7048439728771718 7048439728771718) (L 44386953 15346759126024 44386953 44386953) (L 8106588688450694 6625950753114124 8106588688450694 8106588688450694) (L 64868007 8317830725410876 64868007 64868007)) (N (L 6581132813 6344065068055576 6581132813 6581132813) (L 8315629705185420 28363014180 8315629705185420 8315629705185420) (L 6020685853485732934 5992633124538388 6020685853485732934 6020685853485732934) (lf 28627505)) (N (L 48050839 55617564 48050839 48050839) (L 5516420955041973266 14527771484202 5516420955041973266 5516420955041973266) (L 36375 23932730418 36375 36375) (lf 216337))) (N (N (L 9710085 207763 9710085 9710085) (L 30781297317 27696077876 30781297317 30781297317) (L 16021021 6625950216243208 16021021 16021021) (L 58947 6626779413372970 58947 58947)) (N (L 7118946179815563 20438855696 7118946179815563 7118946179815563) (L 25144153739 16797518587912 25144153739 25144153739) (L 31327621769 6908250365648908 31327621769 31327621769) (lf 28087851)) (N (L 28089589389 15416556543000 28089589389 28089589389) (L 6319525391 14522132745252 6319525391 6319525391) (L 10892384785 8597101312237588 10892384785 10892384785) (lf 8813030826419378)) (N (L 40185481 28495620126 40185481 40185481) (L 15719492133 14525089216562 15719492133 15719492133) (L 8670640303869078 16244145182788 8670640303869078 8670640303869078) (lf 215327))) (N (N (L 10228231 12528860032016 10228231 10228231) (L 24607805063 27697650746 24607805063 24607805063) (L 96929 8175711867140104 96929 96929) (L 100003 8601227433662506 100003 100003)) (N (L 11839114384516 7470651104317456 11839114384516 11839114384516) (L 14641550885 15348102881294 14641550885 14641550885) (L 14651005509 8601223407130636 14651005509 14651005509) (lf 31871310509)) (N (L 7330463521249416 34150101016 7330463521249416 7330463521249416) (L 32123999911 16247770109988 32123999911 32123999911) (L 30253879953 12941315307556 30253879953 30253879953) (lf 128635)) (N (L 49100435 7473128226723880 49100435 49100435) (L 64318101 16383604743228 64318101 64318101) (L 63051 6274522567693348 63051 63051) (lf 204075))) (N (N (L 9808650761 51199006 9808650761 9808650761) (L 14105727525 28508203086 14105727525 14105727525) (L 30791799493 6624851241478156 30791799493 30791799493) (L 62245573 8600953361059888 62245573 62245573)) (N (L 27821153927 25002275856 27821153927 27821153927) (L 31856089771 14522128550932 31856089771 31856089771) (L 28105345677 8175712672446478 28105345677 28105345677) (lf 16455422287022)) (N (L 4974933053049678340 14179586563100 4974933053049678340 4974933053049678340) (L 12868113 15971282112550 12868113 12868113) (L 6128138514200037396 22858988586 6128138514200037396 6128138514200037396) (lf 34291178718)) (N (L 21650814607 7191378906877996 21650814607 21650814607) (L 48065193 16795923703876 48065193 48065193) (L 128667 8315765919867940 128667 128667) (lf 217403)))) (N (N (N (L 99975 221519 99975 99975) (L 26147 17482173159470 26147 26147) (L 12944407090330 11015016163336 12944407090330 12944407090330) (L 15491736383696 8175028698899494 15491736383696 15491736383696)) (N (L 11278859 55674452 11278859 11278859) (L 31319216777 14523736024072 31319216777 31319216777) (L 10890807817 8385169370662924 10890807817 10890807817) (L 31332864681 8389848737566780 31332864681 31332864681)) (N (L 10884489743 6133646028722200 10884489743 10884489743) (L 89647 29975199786 89647 89647) (L 32132931275 8174064210298900 32132931275 32132931275) (lf 53841)) (N (L 48053911 17477337108510 48053911 48053911) (L 8527424343074466 16383600024618 8527424343074466 8527424343074466) (L 111303 13494292351036 111303 111303) (lf 211225))) (N (N (L 39129733 218023 39129733 39129733) (L 30781295237 66676788 30781295237 30781295237) (L 16013853 6203875186985992 16013853 16013853) (L 124645 8315629286219818 124645 124645)) (N (L 10346570253 12801165244432 10346570253 10346570253) (L 6556273527833738 15348102357004 6556273527833738 6556273527833738) (L 8177095005538440 8597100238495756 8177095005538440 8177095005538440) (lf 62248619)) (N (L 28093784719 24467500056 28093784719 28093784719) (L 14910510607 14523474927652 14910510607 14910510607) (L 21273161 8316450967156756 21273161 21273161) (lf 32943483573)) (N (L 56963733 23129511976 56963733 56963733) (L 10844766129644564 14527773581362 10844766129644564 10844766129644564) (L 23368217 16248977021032 23368217 23368217) (lf 199973))) (N (N (L 43848327 12391423174680 43848327 43848327) (L 8104935923207842 66679866 8104935923207842 8104935923207842) (L 35395 8319473013542920 35395 35395) (L 27576869 12942900230192 27576869 27576869)) (N (L 14041895736452 23123220496 14041895736452 14041895736452) (L 8200149541 28357196814 8200149541 8200149541) (L 5984586550283113540 21512092686 5984586550283113540 5984586550283113540) (lf 16317982808236)) (N (L 4938833749578622995 41434140 4938833749578622995 4938833749578622995) (L 16378903745702 16797525927972 16378903745702 16378903745702) (L 15421268398224 15964972306468 15421268398224 15421268398224) (lf 66975419)) (N (L 9996488740972556 15421661030440 9996488740972556 9996488740972556) (L 32930876053 31193878590 32930876053 32930876053) (L 113363 8315216164049956 113363 113363) (lf 201009))) (N (N (L 4758337233296296964 30110467630 4758337233296296964 4758337233296296964) (L 44388005 58828884 44388005 44388005) (L 30789700229 11703822603276 30789700229 30789700229) (L 60132005 7331292567861298 60132005 60132005)) (N (L 23529856651 7472850127589392 23529856651 23529856651) (L 25412589197 14523739169812 25412589197 25412589197) (L 31867640517 11291507836948 31867640517 31867640517) (lf 29153897)) (N (L 28635900549 30111983644 28635900549 28635900549) (L 23802501777 16383598976038 23802501777 23802501777) (L 32939281045 16378094476330 32939281045 32939281045) (lf 201987)) (N (L 15277240431766 15420588333100 15277240431766 15277240431766) (L 92825 16248993536104 92825 92825) (L 47701 8175715625236516 47701 47701) (lf 205117)))) (N (N (N (L 83603 217429 83603 83603) (L 91811 58809390 91811 91811) (L 8809037429298330 12116138418184 8809037429298330 8809037429298330) (L 15491735330976 8316453383075878 15491735330976 15491735330976)) (N (L 40704651 114883 40704651 40704651) (L 7931189803 28355623944 7931189803 7931189803) (L 5911824443228325896 8174200575511564 5911824443228325896 5911824443228325896) (L 16042568028328 8317831799152708 16042568028328 16042568028328)) (N (L 10884489737 7470652178059288 10884489737 10884489737) (L 14911036971 25274918460 14911036971 14911036971) (L 8389164252632262 6204151675507732 8389164252632262 8389164252632262) (lf 124531)) (N (L 9857674860046344 17478142417950 9857674860046344 9857674860046344) (L 92725 14525088692272 92725 92725) (L 126675 16792827258940 126675 126675) (lf 211229))) (N (N (L 43326085 201607 43326085 43326085) (L 8034428933981316 27428165686 8034428933981316 8034428933981316) (L 25416264365 8385306272746504 25416264365 25416264365) (L 124647 7331291494119466 124647 124647)) (N (L 4830535840238408708 34129066000 4830535840238408708 4830535840238408708) (L 8245948290253962 16797519636492 8245948290253962 8245948290253962) (L 104011 8175712404011020 104011 104011) (lf 65918635)) (N (L 28089588361 7472851201331224 28089588361 28089588361) (L 5444222897855681550 15349719267364 5444222897855681550 5444222897855681550) (L 30253883085 8599300335509524 30253883085 30253883085) (lf 16868812368052)) (N (L 56963721 24203257896 56963721 56963721) (L 64318131 16795918985266 64318131 64318131) (L 59093705 16799269709932 59093705 59093705) (lf 208165))) (N (N (L 43855495 27431573532 43855495 43855495) (L 86569 28506630216 86569 86569) (L 100933 11014211902476 100933 100933) (L 30722629 8316454725253168 30722629 30722629)) (N (L 10611335695 23391656976 10611335695 10611335695) (L 14645748269 16246153730062 14645748269 14645748269) (L 5984586549879670796 6626088460504078 5984586549879670796 5984586549879670796) (lf 122479)) (N (L 47001235 14591099686940 47001235 47001235) (L 90673 14523743888422 90673 90673) (L 109267 12941583743014 109267 109267) (lf 60013)) (N (L 5119330265992800268 34150109224 5119330265992800268 5119330265992800268) (L 10915272581735446 31999188030 10915272581735446 10915272581735446) (L 114379 6626778608066596 114379 114379) (lf 199987))) (N (N (L 27015844485 30112040500 27015844485 27015844485) (L 23800925833 14518904167432 23800925833 23800925833) (L 8036082504795268 21511568396 8036082504795268 8036082504795268) (L 29150759 16241715608626 29150759 29150759)) (N (L 6132957785691270 27418204176 6132957785691270 6132957785691270) (L 31856089765 14526155098132 31856089765 31856089765) (L 8318658068976836 12253580518420 8318658068976836 8318658068976836) (lf 56937)) (N (L 14592727393412 14043757704220 14592727393412 14592727393412) (L 46488209 14523476500522 46488209 46488209) (L 8599858840176788 23664294960 8599858840176788 8599858840176788) (lf 207763)) (N (L 21650813585 28499290156 21650813585 21650813585) (L 8471737907 16386966215788 8471737907 8471737907) (L 47645 8317827504185380 47645 47645) (lf 198981))))) (N (N (N (N (L 69253 214345 69253 69253) (L 30241272465 24473267246 30241272465 30241272465) (L 5660817894048289818 11013942417416 5660817894048289818 5660817894048289818) (L 48719 8601226628356132 48719 48719)) (N (L 7047339141565572 47793718 7047339141565572 7047339141565572) (L 46486181 14521856968712 46486181 46486181) (L 60658375 16789063919628 60658375 60658375) (L 64872167 7331843665856572 64872167 64872167)) (N (L 7259959083209862 39860248 7259959083209862 7259959083209862) (L 31859235469 16383594257428 31859235469 31859235469) (L 8318658068973708 16239310198804 8318658068973708 8318658068973708) (lf 29139505)) (N (L 40185491 53516316 40185491 40185491) (L 5514450355327091730 28364536874 5514450355327091730 5514450355327091730) (L 61017 16378899782704 61017 61017) (lf 206093))) (N (N (L 5511685 212315 5511685 5511685) (L 5263725831013024772 26890768436 5263725831013024772 5263725831013024772) (L 16021045 16789062871048 16021045 16021045) (L 58983 8389845784776742 58983 58983)) (N (L 53288587 7258445358575632 53288587 53288587) (L 25144679083 16247762769928 25144679083 25144679083) (L 31325522569 8385581687526412 31325522569 31325522569) (lf 28628523)) (N (L 19499129481 23125317656 19499129481 19499129481) (L 14914708015 31197053032 14914708015 14914708015) (L 107089 7330463907602452 107089 107089) (lf 65924851)) (N (L 40185493 26885001246 40185493 40185493) (L 15717393957 16247773255728 15717393957 15717393957) (L 126663 31985818686 126663 126663) (lf 220445))) (N (N (L 6907426824589445 221565 6907426824589445 6907426824589445) (L 5299825684776764422 66677814 5299825684776764422 5299825684776764422) (L 8471207455 8315624722817032 8471207455 8471207455) (L 120483 8317828309491754 120483 120483)) (N (L 27552717445 17475991256080 27552717445 27552717445) (L 14642600491 15346760698894 14642600491 14642600491) (L 8247326714725514 8317824282959884 8247326714725514 8247326714725514) (lf 55853)) (N (L 28093784713 15421656836120 28093784713 28093784713) (L 32124526247 15971281588260 32124526247 32124526247) (L 30253882057 11704364717092 30253882057 30253882057) (lf 66973367)) (N (L 41760403 7472853348814888 41760403 41760403) (L 64322229 15972898492476 64322229 64322229) (L 63069 8385310030842916 63069 63069) (lf 197931))) (N (N (L 3359904261 12391424747550 3359904261 3359904261) (L 14105727527 28507678796 14105727527 14105727527) (L 28642218693 5780426305054732 28642218693 28642218693) (L 61196997 8317004481071152 61196997 61196997)) (N (L 27821153931 17479212493840 27821153931 27821153931) (L 14645746189 28361959444 14645746189 14645746189) (L 27567950477 12938336827406 27567950477 27567950477) (lf 34288279215)) (N (L 11416121877 14591636559900 11416121877 11416121877) (L 12869137 29974101030 12869137 12869137) (L 12504566293 12117486886954 12504566293 12504566293) (lf 34291445487)) (N (L 10069198377858062 24472742956 10069198377858062 10069198377858062) (L 64843431 16246167885892 64843431 64843431) (L 108187 8597103459721252 108187 108187) (lf 214327)))) (N (N (N (L 99973 210255 99973 99973) (L 18979 7191379175313454 18979 18979) (L 33738290859 8172413332232200 33738290859 33738290859) (L 130783 7330466323521574 130783 130783)) (N (L 7048439728771716 52528712 7048439728771716 7048439728771716) (L 61166245 14522662278152 61166245 61166245) (L 102985 7329638200133644 102985 102985) (L 60657319 8388199470112828 60657319 60657319)) (N (L 10876100109 7469964983286808 10876100109 10876100109) (L 8316454742348940 29973626916 8316454742348940 8316454742348940) (L 6020121941324106766 6203739358644244 6020121941324106766 6020121941324106766) (lf 55889)) (N (L 41758355 114716 41758355 41758355) (L 25146780339 15971283161130 25146780339 25146780339) (L 6165082517612825622 16241729263666 6165082517612825622 6165082517612825622) (lf 220433))) (N (N (L 18098693 220075 18098693 18098693) (L 24337795717 28501387316 24337795717 24337795717) (L 8201198109 8174062599686152 8201198109 8201198109) (L 6381115388755739682 12117461196842 6381115388755739682 6381115388755739682)) (N (L 72205 17475185946640 72205 72205) (L 31590275755 29972568076 31590275755 31590275755) (L 31329718921 7330462833860620 31329718921 31329718921) (lf 62773995)) (N (L 21647138441 23393754136 21647138441 21647138441) (L 14910510631 15346766466084 14910510631 14910510631) (L 21274185 6626913899537428 21274185 21274185) (lf 125557)) (N (L 21649238665 17483242711070 21649238665 21649238665) (L 15719492117 28366634034 15719492117 15719492117) (L 111193 16793901000772 111193 111193) (lf 217375))) (N (N (L 10231303 13424763366416 10231303 10231303) (L 31052357287 28502960186 31052357287 31052357287) (L 49636001 8316449356544008 49636001 49636001) (L 8530729332999330 7330605104653360 8530729332999330 8530729332999330)) (N (L 14038137640068 22586347536 14038137640068 14038137640068) (L 8199099917 14523737596942 8199099917 8199099917) (L 10891856397 6624851509913614 10891856397 10891856397) (lf 31869737645)) (N (L 7330465535302792 66662424 7330465535302792 7330465535302792) (L 32123999887 16383598451748 32123999887 32123999887) (L 15421268400328 22053682212 15421268400328 15421268400328) (lf 63035)) (N (L 49100427 15420587284520 49100427 49100427) (L 25414683285 16385215355964 25414683285 25414683285) (L 38427 6626366291203108 38427 38427) (lf 207147))) (N (N (L 9808654857 14044990838828 9808654857 9808654857) (L 14103628297 17483255294030 14103628297 14103628297) (L 28641168005 8313701114325004 28641168005 28641168005) (L 62245541 8390122004863024 62245541 62245541)) (N (L 23529857679 17479749366800 23529857679 23529857679) (L 25412589221 15346762271764 25412589221 25412589221) (L 31867642573 8316450161850382 31867642573 31867642573) (lf 17486886575278)) (N (L 28628560531 45636636 28628560531 28628560531) (L 12866065 15972892725286 12866065 12866065) (L 6128983214411523092 13491876431914 6128983214411523092 6128983214411523092) (lf 34290130142)) (N (L 21650812559 26888671276 21650812559 21650812559) (L 93865 16797534316612 93865 93865) (L 8811378329097370 8597240898675748 8811378329097370 8811378329097370) (lf 219451)))) (N (N (N (L 75403 211285 75403 75403) (L 84643 27694505006 84643 84643) (L 17205151229098 6624850704607240 17205151229098 17205151229098) (L 7931769028452512 12941558052902 7931769028452512 7931769028452512)) (N (L 11279883 114723 11279883 11279883) (L 61166217 15348369744904 61166217 61166217) (L 14112033289 8596275604768780 14112033289 14112033289) (L 31333140680 8600954971672636 31333140680 31333140680)) (N (L 6581131785 6415121007530008 6581131785 6581131785) (L 6589011495 29976772656 6589011495 6589011495) (L 32132931215 8314801699702804 32132931215 32132931215) (lf 53809)) (N (L 48049799 7189452882466846 48049799 48049799) (L 8527149196461202 16385210637354 8527149196461202 8527149196461202) (L 126681 14318926078012 126681 126681) (lf 213273))) (N (N (L 43324037 203659 43324037 43324037) (L 6345029317903492 25012237366 6345029317903492 6345029317903492) (L 11122461266434076 6626087655197704 11122461266434076 11122461266434076) (L 117443 8597104265027626 117443 117443)) (N (L 10346576397 14038120544272 10346576397 10346576397) (L 8245948290520738 14525079255052 8245948290520738 8245948290520738) (L 8177644761352328 12938068391948 8177644761352328 8177644761352328) (lf 65920747)) (N (L 28097979023 7049676660438040 28097979023 28097979023) (L 8468057615 15348108648484 8468057615 8468057615) (L 21273105 8597925945964564 21273105 21273105) (lf 32946899156)) (N (L 42283657 23397948456 42283657 42283657) (L 49638067 15971285258290 49638067 49638067) (L 59093717 16386415975528 59093717 59093717) (lf 202021))) (N (N (L 39657095 12528862129176 39657095 39657095) (L 8104385361822854 7262026287585352 8104385361822854 8104385361822854) (L 101059 8389841758244872 101059 101059) (L 30726757 6909079831214128 30726757 30726757)) (N (L 14041896524420 6556269740055568 14041896524420 14041896524420) (L 6588484109 29967809550 6588484109 6588484109) (L 5984022775292528652 15964430716942 5984022775292528652 5984022775292528652) (lf 31871047852)) (N (L 39660179 11979749609500 39660179 39660179) (L 16378903745678 14522670142502 16378903745678 16378903745678) (L 15421267873936 16239850215460 15421267873936 15421267873936) (lf 65922747)) (N (L 9998687764228108 28498241576 9998687764228108 9998687764228108) (L 8597930391455892 31197024318 8597930391455892 8597930391455892) (L 113355 8385584908751908 113355 113355) (lf 203057))) (N (N (L 20573393543 51207214 20573393543 20573393543) (L 22726658697 66693204 22726658697 22726658697) (L 30791797381 12116139466764 30791797381 30791797381) (L 8601235784829092 8175717504284722 8601235784829092 8601235784829092)) (N (L 23529856647 26881331216 23529856647 23529856647) (L 31859235499 14525081352212 31859235499 31859235499) (L 29715958413 11428946791444 29715958413 29715958413) (lf 56941)) (N (L 12389946041476 47212572 12389946041476 12389946041476) (L 46489257 16385209588774 46489257 46489257) (L 8600134121530564 16790411339818 8600134121530564 8600134121530564) (lf 203659)) (N (L 15277240431758 27425544236 15277240431758 15277240431758) (L 86681 16386429344872 86681 86681) (L 24422941 8316453114640420 24422941 24422941) (lf 207165)))) (N (N (N (L 99987 221525 99987 99987) (L 84517 34150112302 84517 84517) (L 17205014647962 12940772145160 17205014647962 17205014647962) (L 54885 8386822127777830 54885 54885)) (N (L 44898955 130243 44898955 44898955) (L 5370334616419582986 14526151952392 5370334616419582986 5370334616419582986) (L 5912387943877872648 6204150601765900 5912387943877872648 5912387943877872648) (L 31333126312 8390124689217604 31333126312 31333126312)) (N (L 9575649051678728 22588444696 9575649051678728 9575649051678728) (L 8468586023 25274924604 8468586023 8468586023) (L 7825252091006094 8315214016566292 7825252091006094 7825252091006094) (lf 30729779)) (N (L 19253271211028 24200636446 19253271211028 19253271211028) (L 8201201189 15349722413104 8201201189 8201201189) (L 108183 26348652606 108183 108183) (lf 212253))) (N (N (L 51714693 211325 51714693 51714693) (L 8034429470852228 17482175256630 8034429470852228 8034429470852228) (L 49638061 8315212405953544 49638061 49638061) (L 118467 8175716430542890 118467 118467)) (N (L 23257750155 6132957760207888 23257750155 23257750155) (L 88621 14519711049742 88621 88621) (L 20748875 8316449893414924 20748875 20748875) (lf 61707947)) (N (L 23798817421 26883428376 23798817421 23798817421) (L 23802500775 28362964004 23802500775 23802500775) (L 28105874065 8600949602963476 28105874065 28105874065) (lf 32943220916)) (N (L 7610840062175368 24471694376 7610840062175368 7610840062175368) (L 25414690469 28369255484 25414690469 25414690469) (L 59093657 6203878945082404 59093657 59093657) (lf 197927))) (N (N (L 52252295 28505319452 52252295 52252295) (L 6587436581 17483253721160 6587436581 6587436581) (L 11428729413 5780013988191244 11428729413 11428729413) (L 30722597 8386823469955120 30722597 30722597)) (N (L 10615529999 17478138747920 10615529999 10615529999) (L 14642600461 16247764342798 14642600461 14642600461) (L 5984586550283110412 8385307078052878 5984586550283110412 5984586550283110412) (lf 29138479)) (N (L 7400970914441363 44060700 7400970914441363 7400970914441363) (L 6589012521 15348377609254 6589012521 6589012521) (L 108227 22322117670 108227 108227) (lf 59965)) (N (L 9998691925764108 66670632 9998691925764108 9998691925764108) (L 10915272581729302 32002333758 10915272581729302 10915272581729302) (L 128735 12116655890468 128735 128735) (lf 202035))) (N (N (L 27022135941 47269428 27022135941 27022135941) (L 31319216807 15343537888264 31319216807 31319216807) (L 8036632260609156 13490529011724 8036632260609156 8036632260609156) (L 62771943 14318905097276 62771943 62771943)) (N (L 7258857692533894 28491950096 7258857692533894 7258857692533894) (L 31856089741 15971277393940 31856089741 31856089741) (L 7754883078391948 12940775290900 7754883078391948 7754883078391948) (lf 29151825)) (N (L 14592728181380 14593515615260 14592728181380 14592728181380) (L 46486161 15348110221354 46486161 46486161) (L 8600133718083732 13492681738288 8600133718083732 8600133718083732) (lf 222127)) (N (L 42286745 58808364 42286745 42286745) (L 8471737899 16386969361516 8471737899 8471737899) (L 59095765 8319476771639332 59095765 59095765) (lf 202053))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (q (packedGroup 6 0x2b65fb305983b57ebd3f62a093dd7bac2d67ba4fcf0b583b11efcf5a3f387bd3bdc00a4168ef57eaccc6327433f0c0833d7c2c0d20d15ed33079ed1756cc122249d5961ecb520df58673cf8f153c7cff63c7524762b98661319879407d0924074b1303480da491434b10d9f090cdc34a2c483352bbcaba2bb5fa70598a5a0905edf2ae9edd23ac8ea0235fa331f80417dbcb667db4fa341a8fa17e7c2ce0ec5d9f2fe82ca7d99f260cf4f332fd81663cc9d9e0eb5f9b0e1884a0b283b17e5c9822f75f933059ed1784cbee0b383027bd4f933e49e121b85f8f2ec8bb620c5f073089f057dfcc167df5f8b28b82057c3cbb62e99f0d03dc0f603b80417e1cc3609b88a53f2c38a1eec7ba2028fca3f5d0823f55f832ac88be2b55f7f2df8c317decdc27dc5f77241904342490422c75f733a18e8a327502741a90257dbc2ce0cf5f5b05999053b5cc223aa9f5a3b55d771c29d757dacd0a34d5f670b288660ec5f6303583397d7ccd211c5d633089d617d6cb462d59d617a4caba7a44f633fd8f617d5cc022a58c2d3f3d0723f35f5341c8f317d3ce667bd5f4b30783ea2f68ed57d1cea63a88c9d7d0c02e06a5f3f19a9cbd3b8cc1e3aa8ee12bdcaba3018af57cecaba2bd4aef2338aed7cdc98227f5f333318da57cbcaba2bb5f2b0ec9f273cf8f2d7c8c3820c09ee20f2411f75e833d046c11a003811d7c7cdc23728c9d7c6c2ce7bacab27ba5f173328e797c4cc227c3c32a0fa43e70e481c60f95ef72d98ab27bd5f0b35a85717c1c32a7585f030e28e9e304830a1c2888a2028fd64208f560f25eff24289717bec70a1da500b40c9082402503741c90357bdcade0cf9ef340c90823cb5eef3078ed57bacade40d90723d083b17b9c1ba0914f3f4208f3d7b8c3b23d4cf524248f3936dcc1636d444f018844d7b7cc062338af17b6cd1e3468b597b5cd763755ed33aa9ecf3a38ed5794c4323479e517b2c07606a5ec73428d317b0c13e0665ebf3cd8f653e1cce23e15ebb3318d317adc57e3695eb33358da57abccca34c5eab35a813e17c857506bde123da41530548bdd069c1a600481ad283cd1635d8a0e12d5ea73318d0a13f8d317a8cce239c5e9f35786217a6cd5219a812e15150671a28d0a13f9e153fad0663fa5e9704b865a1515e932ff8af57a0c14a7a05e8f22a89a623249cf2f7814227381a97a2cf8e3d95e8710e877a392872d400d05a4005e831a0857179fccc63685e7b3df8f6579dcc6a3218db179cc9d227d8bdd79bc0760bb5e6b1758575244c9120105e6722a8ad22315e630e99e59797c41e32f875a1125e5b049821a05c5e572dc8b59794c0be12c5e4f3578da5792c39e0e68041791c4261ff9de5752cf963bb9d49790cc863754ee73b9800978fc21a1b85e3b0e6883178dccde3695e330e9886d78bc8aa32e8ad223249eb10b80821e7847d272c9ea2728bdd3edc7861804f3741d8fb53bfcefe3cd5e2b2f48a05789cfbe41b8f95786de1a3ed40b702d8b59240c8ae2405e2333f8d35787ccfe34c5e1b41d8fe1180c42e01e860211b5e1702c84ad784d07a3ea5e0f12984aa0088c7615e5e0b339842e1e584713dfd0763df5e0710b808a33a84793e1caea39f4eef3bb8f85780cd6a3695dff22c80b628d8d122465dfb353854177dcda2359cd623598bdd77cc02e156873177bc42e3398e4a11f80161cb5deb3e0907a3e45ddf139842e19f9dea11d8c623199ddd77ac00e00484ae31d85713f0c2a61c34ef33bc8fc1779c3a604a859e21b853e3e38fe1778c8ae0228cea23e4f2722b808a33a88fd3becefa3c94f8f41d8f8d3eecf8241e8fb9777c4ae283c02215c4a032838bae2804f0f4168f0d776cf063ffd06e3ff5dd710b808a33a84753dbd06e3db5dd332d805a1145dcf35f815615d4db72ff8b6e30b4daf36b8c6636d5d4b109809e196848952bcf12479d0923d4420b3338d2d081c2060088209478d1e629c8a6a47851e752b91e229591e552bca6e29994ad751dd4a7515dcb4708e6647f5d4b7528dee7505d477529d4547dd1c249880d651351e347d8a5e4785dc74da8d264f75d4b3848dfa7525dc30558bdd76fc14a35a857976ecd163578de5350cc162de8a9a30b4d3f3508c6234f585f13384be6175db704f85d60665db31a68eb335d8dd93a5ddae3744e4f2d68bde3938c9e3a98e953abceb23ab8c9d25dc392010496b25d8b2a25a5daf35c8d6e2f75dab4209031769cbee2b683ae768d036767d0723d05d9b2de8c162a09d922eb8c29765cc1a242898229d8a3d764c90a3058a8228f5d8f3aa8ed9762cc162a38c0230a5d871fb9325760ceaa3958731378cd7615e4ddf3788c763775d7f0d19d7b3d490923ca5d770e1884a202482f206815215d482b20b8bda20a5d731bf86f211d801215c5d6f0c7838e0fd5d6b1a884b5759ccca34b5d630e583e9757c3060b48341440d10243f8c9d37fcdfe37c9d25756c30a0f2414304e81422f75d570ad872d754c41e1135d4f01d819d) (packedGroup 6 0x84cd0863b2612f2fa8e667d39ef684ac3024d0612704b863614f61231cf9ab1847c75a6a5611b6c5874e6a6611717c8349844c54e20d60ef1bd86257bec55e3275e0f2139ef9668d2627839441608c3862fe885a0ed4fdf62e982208b99a13d2e0ee25842ff3d28fdd0bdc2fe00582f5830cef63dd9d517d3c3067d35faf4fe92d27eb93fd813ceea3ce603f2d8a0017ebd24e10184164cc8b660b38bee0e0830246a9fae76293de035a04e0ce9f2b3af9f297ebd1aa0c083822fb8dae06993ee0598a6e362a03e8309fae663610f01e8199842c6ce091610735d869a15c610335a9e3583fcbae30a60fb7d4833983dc13e15c60f302a9fe983bc07224060eb3738edd0f4c89206d83d1839c88e0f360e301e847d837ccd6836cd5e32760d73a38dc63fc60d33aa8831833c6a2376606b06ea06a28860cb06e83c53fcdf467bb4f7b3fc8f79831c8be0b59075830ca6e25f81ba0f18f563d7900640989b637b8a2182fc91a2d65fff2b59ffe26f60bb22f98fd82dce9e3ba60b339da0af39982d682ac86669b60a73ce91e6407a07381c83c57e9dfa637d89b5759ccca759a0a331e8e71261c9862824e473918e71827c136066609b2428a39825c69e3ac60932cb8b560df608f01f88f5822c07e33888fd821c90679a60830fda07f07a81ee010501b02c901981ec90675a607733a890181ccb1a287445f117804181bc88a0e283c981acb9e0f160672428aa5774cb6e77460633cf83ad817cb4e292605b01f88f9815c30206e833a7d4a019814cb560fa604f7c68add812cb7a30c60472fa82d23998add810cbd22825d6b06e9d6980fcb6a22f82ce8008b9e41d603b043a03700982ed80cceaa7bb602f01c8066280602b01d8199809c3960fd602300b82ed807cc7a39b500b4028ad5806cf5a4089d6928cddae28c898d805c90a28f601326189fd803c07223d43230cb8321802c3020e083c5801d1e60f1600322f8ada26a9fff40590397f5cbe622f9fd62b65ffb0c780417fdc8be6d64e7f2608a3939dce7e31a8e757fbdebe1c55f873a39eed7d9cb7a30a5f2333388f9286cdea2865f1b7bc83397bacbfe2db8c297a5cd7615d5e8f0228cea11f5e6b25f8a19791cc0230a5e0f0c19f6d77edf527db5df333388f1779c00a3c15dd32ff8c31769c06a01c8af10c8c3220105d7326a8a1a407901175acc0e7fb5d5f3059f85617cbee7ba50933049f21420cbee7c6507b1099de541dcab276950731be9d7141bcbfa7d9506b18c9e45418cb66757444f330844d417c436783505b10d9e69415c4227a54cb332c9e8d283c4362835053132985d413c03277c4fc310a8fc1412c42677e50471079dd10f3cc120f3501b10c9d691c5c42a1c5471310a87111c6c42a1c6470f10a870d122c422122448f108848d121c4221214547109854514fc42614f454b1098549150c42615048c322a88c1231c8aa23148cb22a88c9112c41e11244531078451287cc0e2874adf2ac8add2b5cab22b543d730483d50f1cc120f143d330483d1289cc0e2894a1b3038a19288cc0e288444710784453c8d05e3c84f4b4178f49002d06e0024f6b41e8f69405d06a4064f1b41a8f191f1d0721f14fc741c8fc52c7d0822c7500742090153bad0923ba42ab42482a93f4d0923f44ff33fc90053c0d05a3c04ee741d8ee5317d0623174ba34158ba13c8d0522e84eeb4128ba12c7d04e2e847c74118b1d0aacf220aa400b3ba80090f2c30a30483c90aec77a39282ba1f1872d2bbcb723018aed7d5cc167d55e2f0179e2d7a6c4267a65e8310d9e81785c4327855dbf10d9dbd77bc78277b5db33459db1763cc1e7635d8310e9d81378c436378447f10b847d11ec42e11e48f322b88f123fc8ae23f4e5b2b08e5920bc43620b42bf2b182bd11cc42e11c447710b847511bc42e11b44b310c84b112dc43212d456b10d856930dcc1630d4c333058c3130bcc1630b4c2b3058c2912bc43212b44ab10c84a9129c4321294aff2ae8afd2bccaba2bc4afb2ae8af9263c8b626348f722b88f5753c13a75348fb22b88f928fcc1a28f4c3b3058c39246c8b2246457b10d857915bc43615b457710d857515cc43615c4a433068a4128ecc1a28e4a473068a45292cc1a2924ed33078ed13b6cc1e3b6473310e87311cdc43a1cd472f10e872d1c9c43a1c9472b10e8729755c43a75543f330883f10facc220fa43ef30883ed3b7cc1e3b74a8f2de8a8d7aac4367aa506710c9065773c4367735ddf1749ddd762cb7a7625d6f3089d6d0fdcc220fd5ff32438b597fbc3c62e78a1d7fac0660425fe731e8d317f8cc1a2428b597f7cfd63d543e730883e52a3cc163008a8e30b5fdb2fe838621683b140cd0324208f2e0cd5fd33999fd17f5d00a24d41d307181d20105fd32fe88667ba5fcf7ca83357f2c9827f1cc0229e89f97f0cc120c083c97d7c42e7d75fbf1209c15403ca7e27e4ff741c900d3d3cff63d34fbf41b8fbd7eecf427d483357b3cc227b35fb706380412b6cab2)) (q (packedGroup 6 0x166991988ac5a688a625f65f9bee1659c81896e25a16785c26ea625b65285926496257095828628f625300380260bc624f0a388a5892c4c61339bb9051c3da05181f9891c35e042501b337901a11d624301ba23f337847588ec3fe0fa62371a684a988cca7a30a51d7339847145ad16a05b816247552fb63a8592639516b45a816a4be622f6f9997616b9cb188ac5ca6e7622701e846d888c3421fc621f512888a4cf621b3578cde406847d885c14280a5bb36ec9c0e1639bcd884c686883cd7615b620b1349b7d728c51211b5bdb51894a21c294896e6db9a8829ca21609bd9882c58e1669bb5715c02e0be5b9b71c9c5616c9b99881c14286c8199880e1aa0788dd987fccde11c501b006801e7dc4b932fd816e0ee43bf34590190eac3aa2e483bd87ec96214b896587dceda3b78e8a7d161f301fa1ef04d819d87ac13e067619b10c842e14c61830208afd818c0820228af1801cc720068c960bb8e727ce4b973198dd926bc4b63a28d163b443470d1a1990f4c86a0ed43470d087ee1f987de2ff8b6e87a84061059eea293926251092ee4cf9ef647083820d19d8a2a089ae515945a22e81ba2bc83c60b0a0610d1d1c24cf926251391f62da83468608f2a51291e640783d281e940a51aa1ee51649af0e08a4e7628a82515945a0598bf625f89ae06ea0064044a1f3d790263d68c1206e89061f18b9628761ef3739d8d818cf560598bf681861eb7748341392cb6e2ffa1d63929d5687661e73358e71021df2e0219f39878c89a30c4e571ca8e563949eed877c39610661db39c8ce22bc61d77ce9f2e0ad808702182ed874cbb22ed8835873c54e18561c32aaa1be2a95447216944586fcb727b761b710081d186cc07601f8af1074c31e074619f3318531074c1d225dc31e0fc83ee0c98975850df723b741d707281d6010508b01ea1410d0d08a0d0a19b1f9946185ec13608061777d19f7b7bb9f7a3b6613f10088a584bcbd227e612b0e583ed848cb322d4896d076c9160768a3d7d3df4e85e874a1d09a997d3d9fa6c587566a55f032139f010c7c38e0c783e9422d08a0d0931d69dcf7a230508b0d087ee1f79a76422948a53a8bee7d3508b1f987ee422929269d8e768488e662269a11848d29269da1b182aca2e2a959a3019819d0d0d08a1fb87e61f78342228889a66860030b59a6d7fec2d285d5f2b153882977ccbd23b65a4f0e6872d668c4161019df2498945e4bb99a24cf91c27bd8bee0b38f2a3cb83824798f3e0f183ae06e821e059821a516945629e9a4d77cc4161019df17bdc30684a5df369d8e7677c9ef682a92917bde13e851a12e4d691fe2fe88660e09a4a7f3822e8705df369d931a84b920d69dda764c69a7b0b4920d69dc2ca0b59291418ce561cb49230c99ff90d0c7de1f987ee422a1b677c931a4bb92f6399931a4bb82d22d9834245da18e865930e4c28be6848902e40f901e3bf90622489a762938a8a7f58a1a4c45a7769e8e7669d4923865930a241892286693110d0c3064c692ee0b48b667bd930a03583423ca8f2e4079daa2b7a1222f88b8a4c38c362938a7a4c4890628781ba7ca5ef74c692ee0b49ef57cad32286992a977cc7e61fb908a86d9f2a77c82ce8675a7722f893269d4a1b29a897e286a00177cdf2a1f987ee4229df286d619b2a29a7977cddf25175f2b1f987ee422a1b686f945e0b29f2a2a3a18e52e91fe035a19a60a8e2e14999f57cac7de1f987ee422a1b686f94860c1945e0b294ce2fd9f2a47f816663281a61bd99f6870935a86994ed872c87622961c30e083ae3ce8f424799f520f182220cd5f2b2fda1c20b28a9a52e8b6a53ba1a67ca9359871c1de0fb61c30b28c3630e8bb62cc8b5e7ca83ea4d661bf1f987ee422a1b62fb8b660b38e667ca933e8699469863cc028635f2b0e09f2a0cf61bb05998c9047c2ce2d9838204761b74a49262399920e49892920b5a19d86cce7682ace6682a61af2a28c3569ece7669e5ef78128be27bd61ab07783f1869e05230c9f4b2cb8b327d261a30c0838276760532ed8bb28149eed77cc2ca8675a7769d9df269f619f39d9a117ddcc0e7dd619b682852e60a61972de8a9a30e61932cb9eed863ca9630d618b07d83ed861c70a222884e73961834cf926285191f675fa06d85fce6669c5fff2f988be7ff617b67f873e67a508b1fb87e60bd4f233c8908985dcbea7bd411f0c2811e0f26057241a05585cc20e2a281f985bcf6e3c1616b3629479859cb3230c59bf192864e18f99bd856e15a85aa16671685c264f616b16085ae16a9941859c5921659955856e15a6ee99161679b95856e15a64485b66e7616316085b216a9c81857c5921669cb9856c58a1619919855c082854cce611f614f0c0811e7f0614b2f9897e7f58e128006057035a055851c30a0c19225848cbe62b7494325489422d64d033418d022d6611f1098582113611b848a11a1d1a11d850ccde182847d848db3a8489b2184fd26a84b948584ec8be2b661370048571) (packedGroup 6 0x1fa87d621f820e35684ba2f08b4a59e96c64e0c42e11887721e480aa0af84b256585521284ba74ee817e1f5820e35684ba2e996164e086a61ab80aa57dcd1612c538317885f25aa8ec65a64ba7356817e4ee9572133820e57d8ba64e0869a38096a142ec04e7984ba7083855210d817e2f08b4a2e98b2611887721e485e67ce82be5b990ba8b455f71fa87d621f820e35684ba1ce8bc22d2861210b84621dc87920af9596577956241a96b1565c0aa12c810a34584a207286ad55cc87e1ce96925e397ae1e497ea58085e618295714eec17e21f8d5a13693ba356887e1f5843e136959612f817e12e95863af96f5565c4ba5fd95865e3417f1f5887e35684ba1e5817e5cf97f659e9586565417f1e587ea1f5887e0838d5a05f95f612e8c16308841a09c828e0978612189960a4e0869a38d8e0a5f8560b561a2dd57dc4ba58784be1369622561964d05fc79a2d28bc21de82be1e587ea1f58bbe21f820e8448d5a1ce9736579974212e87fa05f95865ad87b651b417f59b805a12e857e4e0974610c8caa05f845255a8f720e9957b3fa886d55cd72241a957155dc5e68b286a942fc95a04450bb5828ba62ee88ae28290be601957a5f789a60e990b942fc8ae3b195765f483a62b490bd571e16e11444a331f84a201055b759b9526137974505fc06602a810a12c817e7e855a759e8ebe5aa559b34284b1565c4da5e3558f7a28451561cd0a546c0aa12c55133538545083c87e08354ff38f82a67fb8451504c4e2544533b0148451379cd1612a464f3c38fed083cd5a12e8de6504820e19394fe5658b264ca96de34f8cca1e69eba31d8c7a3689ede39b464f3568de650494fe3068c1e3778bc22ef87d6546864e56399be12f933a561877220c551b3068c1e37796ce56697bd193cd5a379941253f8c1a3078dde1938d5a379941253f87d62f08bbe4ce951a20d420f504973e37995a61f5820d56bc0b2129420f3568bc22ef978256b933a20c883615687728ac820e50655af18f86325b1a2b25c2464f18f864e5bb559b191a2f5565d3821e5932953fc4ba53f959656654ff12e95ae53f95b634295bf1f584a953fc4ba13894fe1f5a2e956bc4ba565c0b21f584a5546c14a083a2c2506543350696b654984c259b541b50684be1329511506d51a135965d504cde63068c1e3088dde8bd86fa08195a65718ec256f85da565866656b4de7379941250697823798c1a30795f65c4866a19697be5b39dba50c55f75e085da50ccec25ed541b3798c1a307941a19d8662377979e5cb85da3b097fd506cde6504c6fa50c4de72f08bbe5d488368be8de65049741379d7528be8bc22ef883637994131f5933b3078c224ce941a5044de7356978237996ce12f96821e59761379d7525c49782356857e37997be7a68f963ef95f65d8cebe5f155f712e873a1e596821e6877a13684d657d97628bb82a620087b21c34de75e08d5a3068c1e3799dba5ed8ec61e597c58bee2fa19286365c462fb5d086625bf575306c8d5a8b08de65d4a2f73078c1650f57f759e973e12f96c55b9d6e63b196f55fad7ea3b197f58bcc0aa12b62ef12a84a634280aa55162eb02a84a58b8c80241e62c3179a2c15e9cd0a12b57575d597a63ae97958b0e2c25e58eba1e597a58b0c7965d5cec23af98055b7cec25d3532b4ca973d4eed78e3af97f5379d3ba185a2c237993814eecc1a307a2ca76e93834e093ba59784da5b753bb13384be5a4538359b974613196b54cacebe5d54d5b1f98d59038c21602580e13c8d32a2249381356cc1e30593b9355cd563568f223b241af06b9e3d8b7e2ca1ac57535d4a2de193a2e18b7e2de5d0575357197be192975185be16e05c62e700a8c9d8acc6968ac62c7026a2c58b8c62a19d8672566a2b25ad62df18a865219195ae8ac96cd8b6cd1612b56173068c2204d9615083cc1a30880a208362d73548545585c24e58562d302a8041506c88a50662cf1f684b58b2ccfe3068c1e3578dd18b1ccfa12254333068c1e30891bf4ce943206e91bd366cd9a3274de73068c1e35d8d1637962c33068c1e35d8cfe37962bf0528de1585c0a207f560b5858ec658262bb3459e158adc05211162b33068c2205280b2083617f0b5a17d8abc14a1a585718aac5828a9c04a75462a302f80b228f629f35a85da7a060cf3578d1628ba0cd8a6c05275462971a785718a4c12a18b85458a3cb7e1039f55871c40287161ef019824e87b628b3578da18a1c8e227e62832538cce01c88fd7ffcb627ff627f02c89ad89ec32a10083f189dd9566ee85ca72e627315b857a04f86256dbcd6a33785e636a5b0f6dd9b0e3869b6d882c68615c586b1cd87ad614d86a13684ce138985161ae20a13784c661a620b882985589bdbce170996989ac0160675c677199c7e6fa858272d5c67719858616a9ba5719dbc61649c65899cd7683d62638989bea65e85ae72d6263898996216a9921898c5c216d9bc56b1d8466b184c26aa625f28f8dd988ae25e88a9942))) (q (q (packedGroup 6 0x1f684ad7cac87a7ca616f86c819d023c8de769a1b2818808d821ca5282152772389595453ce762f48bb239188e233589f9126ce8e126514b4528a6629c9275452d14a297914d859c3025ac5ea32bc9ea27ce615f2059b19829c1ba25fa0a60ed5ff3153a1d13a4ce927fc48f333688f1855ceee3c1613b3649905845cb7a7fb5d0f74389a665d610b2ce8ed182dcc623765e932db9e91242cb7a2428a8225960a3119861581dc1fe1a9491322c89115cdcf120914f4b2a0890a2de8f4a5cd60673368cc6258604752b82417fecb1e3d55fef2a08c297f5ccc634b5fc73a28ed17f0d0022315e6b14d86112c5c97e4078eea2c59e697eccc723258e717e8cc628285f2331b8c9239c5eff7b684b16e2cc626e25edf31c8c8234c5ebf04d92397a6c5da36b523b02881f9454d23a03691517a2c08a81d5e631e49e570208479786c95a34f5dc302097d176ecb267cb5d730ad873173ec4a612a80ba7b648fb2529da623e5cf335a857526fc42e10d861126cc9b22e289bd728d78230c5c8b2519f21126c49a1f45c730ad87761cb5c4f0ad8831708c1b61b38241700ccde11e5bb335a8da16e3ccc634b9b8b31d8da1692cc663218e7167ed7e287959bf028810962bcc663218e6d61ede1a21b58731b59cd1496c302832515745586ce49658533a38edd601c5fe36b57ff2c98bdd5fecc1e773813e2f78ea615d57eb3358cda2bf57e331a8c8636856df30496dd5f7cd6a15b57d3337847d5f1c55a20d57bf3398479245c9162924a33306890a28c57b705286b15ebc88e2d2578f25ba06625a57832cba0315d8c90a073575702a81115d4cce639c574f20a87c21aa574b2908a4a2428aad5d1cc1e3aa9dc220d574314e880d5cdcb7a2a09efd5cbdbca5a09c695c8d74a5f98e025fe57135c49c8a73e880274157135c49c821fe9c715c4c8061ff9cf1128deba33184a15c2dbb25c285b21609c995c2dce21669c6d5bfd96a2b498d55bdc30e0af56ef72b9cc22b49a495b9cb2a61e500b0288066044493740289355b7c38a82d40f30c580f20df56cf0fb83f22eda1655b1ce8e3a1872d5afc32a0fc56b72f9a1395acce667fe56ab2fd9fb141cc43641c56a3162a2915a6c06a8915693135a2a95a0c5828574ab721da1110aacab60aa550b13e950959eccfe7ae566f345a235599cc0288c565f0c4a239594cd76882564f01b9ca132cc40286a444f2d9a045107c41e11340570158cb1283c69a28356030c49601556cb6e5565623101a1a5585c7aa855560b1049dd1580c3fe7584a332ae9e55053cbde0538a31579c97e75c55df035a10956dcc7e31b8d31437cd8a36390dd569c8ae22d9fc5565cb6e2ff9f2d55cc8b632288b231f8a8a5658a3d041c8ae22c8c7e31b8b7a2a68962259810634c524755c924613484de6e342e722b8c9231b8b762bc9f2e0b98e71565c1e63758a39144c51211d557362b9c4e1309c01414d85255c90526e284d661c558710fa22a171a2590c6ce8e0c655770408b822595573614988a6f184c2708431b0c68b5955ad82a13099e9558d9fa1d399e9416d13a327498b04f9059073c1ce2628a3d286c9062fd8b6a22f82ce2b69fd640b901e286555b2ff8af1553c87a1538466184554700382ed420cb66420553733f8d6e327552f0528d768a5541b54b941a5c285aa599541b161941954bd73e59b85925bf51df7aa86ad473d1de22291cd549c13e8454d833608c9d548debe1c6550b09da0f153dc0aa04253bb4ee95b5506c58259e53db01ea23d4e0ccd24cec07a11d532b587965216c962d396de8a8ad4e3b34284a9356ce3e1c64ba713685ae4da4b4b0e29fc12d1ccd214885f301b8475142c50a56144a331d8da9083c9a64f641cb32f933905fc20e1b98d5a12e817e0728796128941a4ee8d0a7ab44a3072879a2d28bc21de82be1e5817e1f5887e0838d5a12e873a549966e56d973657984c233296b634284b202c800e10c82a659b973e15f97421fe84a25418e3a1c68f363d98fe2411886e5d383a617c44a3185a2ca1ab41cb21f932a05f887e35684ba55181ca5428625072d54605f87d621f820e35684ba2f08bbe2d18b4a10b846211987721e48e5a0af81ca54d84ca13896c65e39506342952218741cb2f0954621f87922d287720af8b462ef8e5a119846210b843e05f87ea1f5820e18a8d5a12e873a3058c2253d95061879522342938212881ca55c841a2e9552312e84b200a80b23278d5e1ab55071558552128955953dd4f6179954e13296e553dd56213294f6548952e8b89505558d6b255896be8b895dd551d54621f9755556e2e612c554f5568ec6553554705f8d5a12e860a542d41a4ee94133429eb94eed3ba55184d65a453bb13694112e9c4e254245f317c956905fc17e2e9887e4ca4ba705f87d621f820e35684ba4ee8ba6561975655d95a54e0c4320838bc22ee8b4a118877218282be05684a12e9d3ba05f87ea1f5820e35684ba2f08b4a55c84ce5658ba65a093825b35597) (packedGroup 6 0x3cf9b55826cb7a2a0a0fe8264f7b3de841d860e4025ad408b022a181902df122f69ecd5afc1de5af4a272418a62289640737d8e1a5fb4adb0b38ad9900d02e407a0858ffc4167745da707781d286c9da60a563272fba3257eec2ca7ee83a9817cdce77cddf28175fef2ff8b6e7fb63fb008819d0ebcbee0b383ad8efc3968ef63f7103a3b5829c3820598a5a82963f33738ed90f4c1620f45fdf077a1292d2c3022d248577f7885577eddfa3d061f3276a1f18fbca2e3775e573399e558fac3963aa88358f9c1f63b48bd22f68a4a2d483f58f8c0b21a584a5054ddce35a815215d63df2a98aee2aa63db0b09e9150bd42e51263d75168dbe50263d339994cd8f3d33e8f2ce664d662cb63b821660e431b3078319385ce166a455c71728cb65715d7f1699b9562bcc628b24e176b3859663b4a2b62b9eb1263ddae28a898d37fce1637f9d1637a9d19385dd1e74a8e1674c568375fa1625a09c5975fdbba6fb858e6e74b4b0348b6675f8b495f1c04279297c58f1cc1e3a38b5a2f29eed3f3cbee3f363c3299a0690ddc50656643570dd83562d645270d9806a149826266f63bf10183ed8eec06a0be5e6b0e1885a608880e0579e697f1cde67f184a9752c88e5eb9fde5d0c3862149741215ce9e2159741202ce9e2168386202552302f84ad061c1860658041415dd4a415527b30f8c52548845147ad7ea2bf9f3a27c8b72816519b1a58d0a7854d832af8ac22f18bca3605153454919a03780d247a5153454927923fccce23f63b72df8c39697ccb60169a5e68962333319eb57f0cc8636949432508d3d73dc74a1d49ab16f7db766c987fa2019ad56f4cf963db8fbe88c5b771fe88026b65b6779484b202e8b59697cf762b49fc1689c7624115a230e087bd46cc22a28591b11d7c75e3818e1e6dd475f6d98dee6d8475b008801204447476bd84be6ae473f1d19cf6697875a1cf9a651d1c7461d79bf61d49bd11d7c7421d79bdd1d1da22689874668c5a5f73d9a5e1d39a6d73dc7621d5874a73d625b0088012042622b896a22989fd36a89f9586896e25a17385a264463b32548d3d8ebce3e1c563ab008801212b855211d63a72f683f57d9ca9a7d963a3028a179873c4127df50330b49032113601340791e60e0a1cd7f8c1022e08c06233a1be2a49fe225982de2448182804639f243896d8e6c03600781a18e5ccca39c6393009802e080633b004a33903cc00e00982fa03c638f0ac83a1800ce66800633b052a339520d4825269f0251653bb73e84aa34293b98e2db8a7ae896d8e1c14a15e63831b29c198dfc06e11eccd211e456b05285698decac62ae82f98ddc3120ff83f189fe22a1889369795c7aa79562770db8109646e27664657b715b97b615d49af26ba27e0c983f5023cb720234d7b35e85758dccb76876cc068768af58dbc04e0e981718dac7965ef629b136a299027c09e19084898d9c0aa13b811589de36689d85aa16b997d89de36665985c289d636717185ca16c9955646e3666469916173a275646c5ba64663676f2992616d9bed6a8dab267a8ad26a8636335e856d8d7c2ca424607340791e681c635b0ac82ed7e9caba2b08e79577ca72577500725f8a5a06e8bf605983820f18a223d58f5e4018f1a7e9635704b853d8d4c5e65f4634f1c9872a0098c7a12d4d7f35f85718d2c2ce85363470699f598d0c2ce42462073a3a0e981ad01e479a0692c6c1ba479901e3b78dba2c656b72d896b5402c24e40240f32e080f1541c4325414d573538d55880caba881600700ea005852c4028804a5f297a149287ca622875d9f0c19d9d81eca6281e60c72d8a0c53fcce8e3fc5d5f1059d5d286ca5628662e78b989fd817e05e3b7633f034938550bce665274f6306e81b650b4a2306e8f62288633b1879c02184591b16f9919466d19a035938d88ee15288e847d8cdd19e0359391290cdce290491726089155d8c02a00d88b207e8a3d36accde1158da92a1ca865d863332828a022608aa9290c1e629f89822905f973069f95239c8e62bc632f0468d3e4144a3b27989d228e606b06e8b1b81a8b1a289632b06d95dd839c38a8394a772608a7682661cf25fa07306ea071839c1b683946eb1baa1cd8c9c2ce2b76323006803a0bb4fa37ce8afe2dc9de119ecfa219e490333689018c7c59a6b5631b02082f98c5c5ca6c26303020846d7f8cb820b8808d0adce8e2b182b20ad9fe28c0631310e84321f4630f1f683bd8c2c4ca8b1449b0cb84998c1c43a10d88298c0ce8e3b887d276c883d8bfc0b212c62fb3368cd67cb47bf0c2889275684821ef62f701d82f13d8d02a3d883c58bbdfda7c9833d8b9ccda36962e33639b358b7e1be1e68aed8b2cc7636962c335a882d8aacc8e3695b7302880416d5cb8a0ed590334f9b726cc9a0a0e98ad26409b568a5c9da823629301a82f136dca9636d62472fd816e0ed604752b82450f3e0460f35ff321e9ff188fce6a88ec8e22bf623732a845188cc71a3108451882c1620ed61a7)) (q (packedGroup 6 0x18e8f92150412f18d812e5445f2301489a208781756c3c5b216f98e5237d45629b91c1235c8de2358c09239cc062395aeb16b8a116b2c5b22845ab73088bde2cf83e9681da1e6339a2e16f8a1162eccb68a94deb6c38dea37d8e026da4deb6c28dea6c1513f6c28e126c1512b1a7a2bd449d1266b2863a6ad5127191862e6ba511b31a9fe542dcdce8f9507737381f677c4b8f212870a222838a0c2a35e8538b8e90c50271bc88a5401ca62815424305882413d7d65e2eda1cd1eadf2e1ea8af136dc7767e34a8f22b801e00f82ee7c88af9286c416865440f3639b090c6cbb22ed8ab50b9c31a10390da100831a0b9a18e44e440f4318a1a10390b60c082e60c688ae00788b600f838244e8a967d58c0236d8a8e2d789fe44a82f2447815e0b390760eb9a063d0892a83e4a1b0c684167fe440f0c682e68a391390b9dffa286831a1038106447912222b8c8a31b82e63688d8a7fd9129286d1260c69ffa43190b644881064478a1a8ff91290c6d13a00a80360c681fe588913d0c6d1260c6911a428913a7df98ba42d90c68ef90da0c083820f18f5e409900644f91227629d8e4478dba2895f7f06c81ba8ef90d962ed13a449a1ae436802a00d81fe1049f7e43190a2007803662e912186bc31a58091197fecc8a3248c9a31f8c6e41658bb06798b90c6d0c62fe83863a791263038c8a3248abe32688b231f8c6e416913e58890da86b912a2aca22a42da1ce2df8c020c69122444897e7fea06d88acab22fe83863a78c0e0b39fda3ce91e63baa15225f90a2448a20b105a18d86bc8ae77482e6556841642d82c24289fda3ce91e68545c6371e9c6216a9ba1211ca12211968186ac3fa0c4a1a9860d55a58595957b3dece0caa3a56ddc6a20805b1b6c99b766c661530e292595afc4025af5587284958688a58bb06e98b95b7ddfa7f64ad72948bf22ac88be2d896de404902e26a8eba2b55f7f3009f7d851cb762bc60a7556879a56542e72ff82e5148c5228df60478c7a421617cb62399985d2efcbca2ef8b59679cdee37e99e5214c852882603b21f8a11804c87636b5fdf0a081a57d9ccd63275f633599f311e7c0821e7846d7a5cca624b805d6d9c51a8da4d4f35396a126dcc0e25f8eea26d580f086980d612d84a3ae984d501c2ce0b2940532cd85a1329b851acc40230881de7f7a1c632c86f21ac8bce0e48b322d59b6631d8d1615d86ad1acc4020779fde87186f21a986b20e49e9526dd01226d5f4301d9f420bc5f5b0c09005622cb6a7d853fb2fc897e296a012059a0a640498890f5c30206d93fa0f55f272cb8ed17c6cc0287358bb05998b97c3ca8a8fd5f0b818a151771cbee7e749372d888be294890624d5d5f084a3450f3c38206d83cd622cec226d51d70e0908115ac68215a47bb0c287b91e8c7a2475433b7c983395cdc06a80e53fb52b95dd0f3c6ce05983cd4fdc88e4f153df70599c61969c594f4c3822d9a3494f3c3067c247bb1c2838a21387b94f1cbfa219a35d46ac4aa3798d1a3b74a1328493fd34ec3f20fb8b562f69eed2c4c3827f44b0b3328e6e31e8d39284ca122c2936a4f18c02762a18e8738d3e77191aa0468b1261153c74b48a122c293ee36b8d8a4f1a1960699f5a46a53c734f9dc66da4a13284924e10493fd284d4024ff8b0a28483327eb936a58884164f3a14646a92d24cc80d20e086de46a9eea293988a4fd81ba811a0c94f0c0d27f35033105a1ad284cb0a4da87d61f893fe28493c249393c65008e8e5889f86614a0ea4cc8bb236e93f640c91aa03486de06e8a662c6973540cc4167d99dd286393de4fea1824fb4a131f8924e4ff87e21f58b0a4da8a124f493c646a93f603486c662290324fe588b7749fee228811a34f9dc662253d34ff87d610593d277493c64fe93323999e124b44a134ff87d62c2936a2848416774a1964f493c64fe93de4cc82d21138b6603783027c653d3105a27a90e9f0e2209d5d284d3fe28491aa06f93d27b4940190ec4067c153d31f593c64f4884e500862a58882064cc888e66a889a67364371009f112c2c7de2c263432fba3412c2c7ee2c25d6b2fda0a53f2c70a3f24b0b0d092d25008bfa4ff9eea2939dd24f3924e0c183461f9962222684162198e4a4cc91aa8d7a1860e088924f4906e76793c27638f3a2c28dce479901e75a93f5853c38285364332c387b9860c2d2860642f2769c89273c07e27362db1a3a2d990ac42604b80963b95e672dd9f2d017c05e7996427020879211b408b3018089029c0a60d68109043c10e906c0220665f6b13f9f69356c2a635658eb90698f663a85a264164236a39aae1689a998c7e422171a31d908dae61649b35144c06e144641f9079a8e1709ad5907c59e1659a99905e416058816a4c3641b9069ae61679b35906c5ce1699ad5905d1fa05b9175904e41263a8582639641316b858a6a3640f1e88e71900c57e06960ff1e8a15181ce07216f85a66b360736b9858a6c25b5763b990616398e93c5cf123c5a072) (packedGroup 6 0x12c04a8c9857e2ae852e8a097160188cc20a2813657880ea0bc97322b491fe1d884523dd90023be9e2e0178992247811a1d683320b6816666895650bcc78e7c54137012806a0bc40eb0a2804a14b80ea5c6895a8ce811903ac28a03a804a2aea2825c5a32610f8ac204d96fa184835e564822a47f8ad28f9435f01280660a2852e8ce99bd04dca4e8c9857e0128aba8a097160188cc25c187561148f764008f0e0a28bc62ea835e04d956627f83a6267916e29c88c104dcbc62ea806617f813627e819d0d7ca4e5c5857e2f18b362ea959228f852655985fe5c989fa26688c2247835d149c21e049a36d0a2c04a1498aba8a09716589843e8c9804a19295e25598212018857e0a3828a097971a1868612564899e7e081265cc81767769e2d192caba2b183668a445278af804903ac04a33180ea8af804a8c9843e186828a58940eb332973233197260128aba8a09716330806214ba32615f80ea256811a1d683665789a262b48f764008056232956626499a103accca5cc8cc65c98c720128aba8a0971614ba32615f843e03a95926dc861a1499626578836e697891e04640eb0128aba8a097163318cca5c9971a03a973214ba32615f821e55996260dba2ba04695e22479a5d03ad7325c9804a2ae91fe2b495e28d28ec65c1404b012a3465be404b03a971a0128e0e5ca404b03a971a0128e325c7404b54780ea5c6823a01284d68d98f763c08aba33f864a8a5843200696ae02680e6247892a23f9715192c0ea5c68e265c940eb547804a135a3663da8faa1aea32610f8d3634a971e6dd8cfe03a959208888c65ab8432192a29618648c78c9857e19086e103acd366dd891e03a8a2e2318aa96ddd51e1ae8d3634a971e247804a135a3663d98f7e8c2972934dd51e01284d68d98f763c086ba8c9843e8c7959234d9566186822e039809a5aba0ce7f74d3754784d6012a3663dd8f028c7959203a825a34da0aa7f74d378c9857e9044d2b8c9843e24ca37a18640eb547a36a03a971e2a6ce2e5be48c709a962503ad6fa8dfa32610f8baa2c8a39603a972a2318a9a34aa1e21844d2b01284d68d98f663df80ea5ca86465ab85063428f763c0a31e56480b210ca37e2af8ac604d804201d9b7657848c75be804a135a3663d98f7e19196ae34285063dd8f028c79592400a32610f8d36185861a231962503ac4d6012a3663dd8f028c795928df90028c9857e33f8a2e8ee96ae02680e603a821208b8332559a2ba5789b7634a835e904c9922769a765c54d2b2b08aba34a89465c5805e8f9ce6e5cc5b7701284d68d98f764009b7625197160179eae5cc5b77135804a8d98f763c0a31e6dd63bb14195118e5c91e8e55b775649b762798aa228b9fdd8e5d6fa2aea3965ca8cfe8ee834234d63bb5be9b773889725192e32615f9b76564970e19286e18e5c04a135a3663d98f7e8c2c6465ab85063428d3637d972534dccc634d4647191a3098dfcbaa2c88c298decaba247892e5c589d623c636b2ea8b222288c318d9e32615f9d521118cbe32a873a5cc9f165c7635f33fa295259ccce25949332ae89314f9cad226993e58d2caba2b1878a8ee63278c9a34722896257e0c78e7e05f172b08aba7c5633b0db96258c9d6fa8c9889a58963275c185aa28462972b08abe331a0d97f7ce0a5ca4d831848a1132dcd5e3764933247892e24c97168a59719231cabe2b1843202c813601080765788d0a7f7972632da1f26dd971636088c63328ad25cc631f02582220395fdf18389e67f762db1868a118b0c0768de62bf09c96250bcc2f25895b730198abe2b181366dc435f2a891e25c642f32ae8ac60d782f18aecaba2b1a2f55ffcb225ff62af161997d649d9268ab993e16899558abc5ce1699c59649d96671a859e72e591364485ae16f858a6ea591364499261609949644c58e16c99117e9c5ae16f9695795dde27959f2d7e0ccd67e95f573188c663755e9f2d89f810f3ca6e0f35deb3999319237d2ee237945650291c20f3933d737c02600b81f96c0cdd67b59e9d151cd52197a2c677a85456bfc4fa7d5595b6c09afe6c19a9263b899e2499a755bfd6fe6564e179048e15735e2ae7358e1273762af37b8dfa73460d30e5a0d1090c6da0905b7704d825a28b80b26dd55c701495c546cc65246c62a704da339297c9062975a770189a75038c04603849372f98935401cb6a4014adb2d98ad98a6c5ae8a660fb330a0f904bc58e04b6103179a101356c752356627b3579f3187cc25a87c5ebf0939ebd32ecb668c9405f32e805d88ec06e8d9622b390a3955d8c8b65d8557355c82e56d9c06e6d953db17ba2c135fc60a4f641570558d7d569d5a60b961af1a59e1631da2ad0adc2ae0ad4b173038b15297cb6229760d78359851853cc0688e57470e7974580fcbe680f57635d882e583ec06223248570e2a0e622388550f4c3820f460576469fe57fdda3a16598d57f9c6262845f7f17a81a569dccc269d841d7d5c0aa8b655131a8a2b93e4cd52)))) (q (q (q (packedGroup 6 0x33f8cd2327417b57f8e1a58141735df95f242e95a904bd60626995f9038c5ae16d9675014e2361148cbe5fc400b014804e5754007001876e002405f32a8ca65a9400b001858a0578a1214d86ba1dc8611001c0061ce95ea002805e5d6906a5d7405f013858a04a812e3dd8f0e0179e5a05e81725678992084823608b976a54a8a2e2a8895a38b976d017c58a013812a04b8f763c38aba2cd8b2201780e25da823605d8992268977224088f200680728d78971038c05e162878605780e20728cda8a241cb14d86ba8b640e316285361ae815e275a2d9017c58a1e19672013873a5d98cc21148f663dd90023c0805e1e39779017c8aa58c804e2ae8ad278b816626791fe5da828e09a952a56784d690a82c6038400b0728786072800a001858a04a82f25dd95ea5d696ba017804e0e98f963e78eee3c386468db9e5a54a9632084959e028835d0bcc772072c00a001858a14d86ba057873a072876e36041cb162812a5dd96ba59c805e12f8e59002c1ca0028006162812a1ce804e0bc87721de876e5e696765e8805e32f958d109c7821df97a10bcc58a04a97765d6805e3e58f6e04bc73a1e1878e59c812e5de41cb001858a04a873a57a960e01787721de8f9657596123db81c904bccbe114400b00182f2342800a5838e0257f400b1ce906a04b87f6002412f0e9804e210858a04a85361ce8bce2f2886e04b907a3f98fe23fb883a1c7862a18e86363db8f8e3c395c2152a36e56b8c3e08b845255484ee5a742f32f3884200185361ce8bca0bc84261fd883a1c7907a18a863a18d84b602c95c1109c73a41a800b002975d0bcc8420bc85362f38bca20d42f300195ea002cac22b187c21cd400700288022f3815e2108bca14d870620e812e16286ba2b08abe2ae8006576843257382f234587ea7eb8612119a0da18742f300288022f388422f285361c1883a04b81af382960d056c6a2117412f210858a04a85361ae815e1ce83a64b1861211592b241e86c68db8093193886d001c00a200873a18b907a1ce858a002880204a862e14f8f963ef8eee00187b657c40071c387120018c4e123400b002880657c815a014858a04a84261ce82a604b805e3e58f9e3db8fbe111845212e84da12f8c423118cbe1c58ef61ec80920bc878e06b42f35b0959a5e241af5fc83765bc412f056800a20186325ee880604b81ae014858a04a873a8ad8f663e382a610996ca35396a23158ee602695aa59197b254e836e38b97aa14ba35e00682d906bc4be5b2412f014858a1ce81ae12e84da12f96da5b082f25bc8cbe1148f663e3812e59e96e106bc636162873a06ba2b518cc2a605680520028806162873a10c97ba5df878e5f08cbe1148f663e38f368eb87b218c812e5eca35e38b97a91d0cac22afa0dd1c6c4ee8bc463356a83be5ee45232f2a109056c00a201815a59f428b133968d056c00a2018159075c466284400b162812a00281d60a287861e595ee5b097a218b8d5a789853d0a2d65a59d95d618b878e14f96a63e58fbe35641d7162812a1ce843e014828a0a981d5002c00a162812a1ce81d601382a60a2852259d8f961e38fbe35696a5148c53e849862a560845e017969d117cd168c39e150a2d27a6f48549075c58a04a873a57b95d61e380525848cbe1148f663e3828a017960d002c00a1e195ed002c58a04a800a3bc8f9a14f8632056c7865df400b0a9804e1c1858a04a8536109815e1ce871a3f08c5a314854a3e5800a024815a13a815e14d87b2024845e10c858a2f38bca2af8ac62ce959a1298ed220f8522075a07e1d0875a181474308b8742465475b1fa99bd1d0c22e138918647397a9181c78654c452311893d5056c4322f38bc62af8ac605680421188a11117c4322f38bc62af8ac634583be12c815a117428b3e38f36152853e8498c5218b87121c687b20a9957e0ef95d9083c15e2ea88ba2f18a0a2ae954a4f99501017c63a8b5404b01296620a2820e0178786148435f01b851a89d420f0a2a3465be804a598820e01296620a28786547a3465be8bc62ae8baa33482f2147835e5cc86027d79e06798800e55986065c58a0a57897262698ad24e6945213287525ab97021f08375083d71e08386061d0420f5c7875a01296620a287865478b362c89e8e5c5896e24b820e7e09dc25cc88c6578420f5c595668d196fa2f18baa5c98a0a16f820d231d51e01296620a287867a3971624ba3465be84e22ae8ad20d0938d1d6e3465be804a598828a1e1908a1d0ce1a5c9464b21a8a11149d87a3f0428b0a2970601296621e58ebe5cc447b2ae83410b6c25e66f428b2f28bce20d97062b08ac61cc97025c387fa11e828a547804a598807a8d196fa2ae835e5c782da13889320d0938511ecac601296622aea31a55997062b08ac61cc97025c387fa57883a61d092e50d7c51e11e42db2ae8b362c8896e25c89da7a2428b012966242297265c1804a5989b663b1973104dcaba2b1a31903accf6027404b012805f5c796262288a99) (packedGroup 6 0x27919a342805e7e9817a13581ca142a2821ec81d64118df63dd95c25f58f0e049821a2698175075c73a5f3876e1e38cc25dc94fe60041cb552878e3ae955505ecd0a01780e35a78df65a5405f10d8ac22af805d027c09601c809e136889a592409f226961901cc0960248052001804a1ce80e20278c6234281d60e9817a0138bca2ce81ca3b480725a78e025a3407312ea3e28ba8ac22b184da56c9e5a4b58f065418f6e01c845233097c9075d6761369789072c7b207587c259c81ca59f41d71ec84da1f0976e5ea81cb1fe852505ec17a13684d6550417b54384e25a3409f12e95be02580e2057809212e8052001804a1ae8bca2ce8ed21f584b202a809e4b583a605e9675027cac22b1854e027986905ec4d654c409f10d8ac22af85567d98625025c09212e800601284360578bc62ae8baa027815a05e80961c681ca154a3aa7758ce628287865e497a25e185be4f9409705e8006012809e05684ba1e5809654c954a55585de16f9dd6083953d025c17a1e58006012809e056809212e84e21e1804e05797925e8978a1dc919a05c975a568978610a82a6049809622a8ad23b98ffa015417b001804a027809212e817a1e585b60568436075a3aa072954a3b19555072cabe2b1806e8b4417b05684ba13887960e985b6013815e3af97f21dc919a05c977a57297da10a82a6049809679688aa77941732f18aba2ea9e8a3c98946281415b10d8ac22af8d6a3378c9d027c09212e80060128aba342809e13887961e197f25e285b60e9815a1799dd64b38ad25f2415b5e281725fc409f02484ba001804a027860616d83a61e5955605685e63b19549056caba77592ce2b4953d027c4ba001804a318806e11d8abe2b1843602a804215685521f5905d024c4ba001804a1ce80920278c6234295fe13895021e5878601b961257b84761798159027c73a001804a024805212e84362b08abe027950213895fe1e58786334961257b8c9e35a815b3b19605027c4360578bca2f18abe2b18b3a2ea806e1c680aa01085528ea8ed27758cde581812e28285be4fc409312e84362b08abe2ae800a57585ae13684d657f95024668d0a8a0957e57e81260868cc21148f763c3817604b805f35a9fa9014c006012809201495d601784ba12f84d65769502345869a8bc405f001804a024800a01495d616b805e55f815e1ce8bca2ce84463da8faa09a95da345869a02781ca21e9eee6c0405f0248052001804a10d86ba057952e44a887a189a35e38b95fd014c092001804a014805e10d86ba54b815e44a887a189a35e38b9789017c0060128436024805254b912a21e86ba0578626056a35e1fd857e1a7800a2ae83a601780ea05e863e0d092ad05ec092001804a10d86ba54b815e44a887a189a35e002857e1fd815a01780ea1ce886e3f98f6e8ad967d03ac4be0a2405f1ce805e596844655e8f71017c4ba54482c5014c092001804a017884216d83a603a817a12e8052560958a1358d161a6a2f253e4053024800a001804a1ae815e1ce81260869e5a3c18f6e0148626027965a57196e1014c4ba10da35e014874234582c759684da5b640531ce87ae014965a1f0966d05ec0ea16d80920028006012873a05e9e5a3c18f0a3db8fea8ad965a07287f621b417b1ce958256284460728f721fd957903ac0920028006012843603a84be2ae83424af40eb16d86ba05795827968f063bb817a5a384ce03a417b210a35e7f9405f024800a001804a017817a0b1967617b8e225a542c715f873a12f84463da8faa09a95a217b878e56e8eba572426b1909e3d05ec05e15f8092002800601286ba057817a17b887a35d878e072965a5bc958a5b881260869a263dd8f6a3c38f023ea81767c8899226996d65b4826a004807215e951618a84d678f426b2ae9c8a23d96da247894a136a31e54541cb345869a37880228b384ad05ec57e35d84361ce8ac22af96765b08626345869a8d78c9e1d0978a0148cda1eb97a23dd97861f090027a584aa1409531017c092001804a017809e6ba9659027cd161a6a1062838022869405f024800a001804a10d815e2f18aba2ea805e12f84ca13396765a3950e1e3a35e8a096a67e9809e5a5405f35d8436017817a6ba967505ec15e2f18ac22af8aba2ea878e6ba96a65a38cfe8d78c9e7e99696333809f28293e65a1405f1ce8aba33d817a1db878e01795820d08ba5017c05e33d809e3e08f6a8a696725a982a609a967d05ed67656885ae1119e7a02741733b197e5024c7861e58772001804a10d8d76072873a2f38bca2ce8b3e20c912a0bc87d20b185b605c96ca57696ba562804e0e987fa0249e5905cc5b62f28bce20c8172117817a57a85e61fe87b64f2417356a97aa05c84ce85580e9117c3a6117959e1fe87b64bc445f18f83a601385b67968f0a3c38fea3ec886e78f87fa133976d0b1d75a5e895ee5e2977e56882c65b042f335d84362b08abe345869a327846688342c70a9826b1ed84ce03a8fba8eb41cb2b08abe)) (q (packedGroup 6 0x1558ea63aa898a17d812605c885a3a88eaa00f863239782fe049817221683862fe8ea22ec87f239d8e727a88cca2dc811a1549d821f09cde58e963e6b59a9a60f9b326ae99a635584de33d905500fc2fe04981722168bb2193812605c885a3a88eaa18c82fe1fc812605c885a2ec99fe1cfa0020b29d8200b801600f819e1218afe2bb88e2276a0d64529b2d121c486487464f8129dd204682f68009152191d8a63ae989d18fc8a23aa8ea615b85ee15582fe04981722168a1218f864648692164848d8e14e8442720a1fe6e746473aa8ea615b885a191925248a8d8e110864e5c49bee760801611b464f87f9a99191c53a2239c7518fceaa3a9856e04981722168ea22ec863e6c985523639b362239d7236999fe5fa940518fc12605c8ea23aa933e0b2885a67f863375c8551181ddd239d45ef22887de3aa8ea61bd856e04981722168ea21ca8551177c96634f45572f6889615588a27c445572288eaa3a8872a04981722168ea62f683ee8e185536f79b15048d43a6f6948a2218121152dfda3ce901e4798b8e0c09482472a07a51c45374899f0249a4527399908113bca1e832448f43f873e87890d6121c446114447b69c9a422019a65117c00e80d44534a4a17e223925d111c3025ac94e910ac2ca4f044270e19ee283942ff05c82fe2eca1ce2f6965e1f884234d89f02522438b3849bda73b42ff2eca1ce518404f013986d0bcc01280841733aa944a0498eaa2ec817287394a105cceaa2f4927252882ca588934a0e0830241b8f3a3d091e67d490360f1844e06c949e8ff91da06e988a5269d9252441273aa81724c0812605c92e9049c2f27c092f61f881250bccbda049965e05c92a5049c12648281730498bb2873920d049d2ee04996224c741274c78eaa05c81264bfa1664a84127213817239d83320bd8eaa3a6931a77a92aa2fa82d2113812640b903e40d88824798efe4218eca0bc91761be8e2269642f30c0a1525eb988a4c492de4c282c7373a09905ccea23aa8bb28ff80e27ba82c229393064aa91767c0838a4bd8e8e6148dba0b193122a0a0ea4c281724b742c70c08a22401897e4c29d8a4c3420f3a3820e61442a73a38bda90d832a08383f68e49d810a2cbda2ec83ea0c78b32021426b3338cca7cb420f0ca87d20fd87de54441d72db8bd22f28bb27628a0a86c82ee00982ae82f41cb0c0838681a8a223ce8b8a7e641af3188bca2ec80867cb80260ab88da82f417b2eca0062a38ece3a88e727d1808634482ae2ef4177005811105cc88e0f5415b22383cd04bd31e0b29295049caca0bd9a6e0b59a79048dfda0bf8809013c04e70d40eb03d837d038cb6e7a8409f2ec8c31024c6128568a1101cccde867405f185968228440578b98dad014d8821349cb5013c4de6e1400b36292c9001c05601c86ba057809e7f9809e01481ae1ce804e015800a01c80921118f723fa805200187f678c80e9001c73a001804a014804e01c805600280921118f663df8f723fa8f6a3ea805e35a8f763c39dbe15e8122038821a8db80eb3829799038c05238295c1017ca122b08ac618a854e78f8e2e38295c25fb979a1a5805e0e996ea5ee8cf221b84861fe87b21cd9775027c07280e4097252a00d024c6ba0158072024a03a0579fe5024c05601495d601c804e001804a03896760e9847a2f28b3a3b492c101cc056001804a15f9fa6025800601280567e9805216b95d615f804e11e80725a18d6a10d8bca2b08abe2ae8b3a3b480923278cd65a98ad24ec409335a8c62369407335a969e10d8bca2f18ac22af8b362ce8cda3278d2286b8a4a5608ed24e98a165a289d636c40571e1805601380060128bce2f28aba2c88072027857e16d809277595ee5e28cde056978611d801201b9cf254ca39e24b88324e38ad2109409f01c80560138052001804a1ae936a1799722015805290140731e1845601c8a12024c5b616f979101cc05601480060128b362ce815a13a8d21015c786057805605c804e0148072024812e0e9809e5f38aba14792ba2b48796600409f2698df65f54093014804e015807216d815e2ea8bc605c8a0a02483a65838df658140934ad84564b240735e48df65e64057001a102012404f001804a01c8056024805601c804e12f8006012809e59d80e317b8a11027c05601380ea12f8cc62b08aba39b8ebe5a9405701384be01480e201580521e5809e3af9801027cec637d9809015c04e1338422014815e1e195ee5e4979a5e287721e58d4a33e81725d697a25e18e3e32b8ad222a8c5e400805501cc5b616f80727e987865e4407316d857e01384ca12e8006012807203a80973319e0101ce242181404f01c804e02585b61e196c1025c07202596e20148df65ba4097013800601280931798a11013c07201496ea12e80060128aba59685ae13684d65b695168a096d237d96e235a804e2649e7d013c73a59695da0138cc21148f764008aba2309e2e2478b0a5bc407312e8052001804a1ce8aba024804e0258072) (packedGroup 6 0x3a88bb27c781ea0a2a1e607597ea800834247f929210a93a9075cea20a2a1e600f81d61a486a204282e67c78ece2f6a1c60bf8eaa3079d720bd81ae0838b721fc973601c428b00f81d61a481ea0498172216828a38d8e1e72e428b049817221682fe0728bda00fa1c63a8810a0b99f1e075869207a88a60f7828a3aa912a0488bd22ec832a2a988d2282815e6088f423f1a1c601782e610f8ce601ea3de82082f60afa0021c192920b287650cacea20ca428b3aa912a3b38ea22aa9dfe2ef8b860a291e20cadd1a72c9c7a1638eba2849d225d486150a2cbd22eca28507aceaa075912a00f869207a8ea204282e67c788820ca889a04282fe3a88bda2ec83ea0a29f4a24897523359ea201d86190cac2fe2f6889a7c4a221075c03e2f6a1c60fb9d6e0fd832a2268b323aa8ea21cc810a00f82e67c781ca04882fe049817221683862fe8bd23a68bb28889ea209aa2fa02182c20bb8e5e2ba83b201a80763d3a122282908e2aa91e23b29cea1c2a169072d622048803e0bf812605c885a0e18bfa2ec81ca40c8dce83a9df2614a09a06c81d60b083b23ce8f424799f5214d9ef60f1918a622934d075cea22ec80e211441cb048810a00f82fe049817221683862fe8ea23aa8e9a2ec8c1e0b983d631881ca0b09d720bda3fe7748b6e7ba826a8be83b23d08f4e3f1908e0a98e5e5d48aea3b28426783847a2a881d6121ce8e49a442704981722168e9a2fe81ca0b083860bf82f677483b23d3908e00f810a0b983d68ff9eea0a98e5e3b28aea3a897523d08fc62ec8b6e8be826a3aa9d720489e0e109847b762a16a3a3985212687de5a6a1221f488a2878869a1858845109c17204881262fe81ca0b0885a0e182fe0bd83b23d08fc600f810a0b983d68ff9eea0a98e5e7838aea2ec8b6e8be8c625888eaa3078aa20758e8e15293410a9d59649d88da2a841cb1099622048810a00f82fe049817221683862fe8ea23aa8bb203884523b78dba072a3ce4a494da0b283b23ce901e8f091fe1058d4286394ba82194cd072cbb20388e7621692920b29a6e07286e622041cb36e9a5a4a482a668494da1058e3607291fd109c12200f82fe049817221683862b2845283a8425114ce8e888442739996222ec8ede36e842630c8b5e7f444271058fce4208f3a4a2915a8f09225056c2ce4f041230bf926204981720bf812205682ce51743d73a88ea605edf1e850415b4989462588945e4cf8b668bb412300f817204981222168bfa3a88eaa2ec946258880e28ff933e0b091c24249fda8878f3a51091e63a3a15283a9459048c2fe498410b3a88ea631c8c8244082fe8c8810a8888ea22ec80e244c410b10b843a3a88bb23a3a3122cc9ea239d873e878913100fc2fe04981723a88bda2ec803e10e842e8c8810a3a3a3120838b327a88e76123410b0bf803e8c8812605c885a04290e243c888643e90aa3a88bb258890ce8d080e243d410b0bf803e8c8843631c843a04981723a8810a2b28e660b58e7a11e410b2168bfa04290ae42c96227c090a5042c43a0b2810a048910644296228ff90d21099099048c70a2219a61042c2ca43990ea2e39622432403f0bf81220bd810a05c812600f8bfa05693c62239f9a3d090361139435056ce76114403f0bf81220bd810a00f81262f6815a05e83d6488928e90d8e660b5915639d9a590f5d622489417b05682fe04882f6042803e0498ea20b2817a58898528f28e7669682a73888e2e4369a8669f8cc654d417b049810a0488172216838614994e9056c2fe888812304882a605682fe489415b0a982fe0f592960bf812605c8ea23a98bb28ff8b6e038985205e8c6237696664a1925e05691590f5c2a604282fe04981727c0885a2fe8ea22ec9256499a3fe45084260b080e10a9cbd2049817204282a60f5812221683862fe93628ff918a10a87de4c943d70b283862fe93c60c0888e7e68f3a3d091e67d4943a0f1a3fe06c91ba6228f6276494210a9c12204281720498bfa3a69f9a3ce8fd20a982ca2e39d7622193350a9d3424fd940d048c10a04981723aa96220f582a60b281210a9d6222fe8bda3a3a4360ca98520fd82a67e681b228c8f463c6920253095de50e43d758882fe4a5410b0429622518410b04982fe0f5926200f817221683863a98eaa3a6940a4cf888e5eb8f563f5880e121810a6be8e36388862e18d9b426d29abe83399a9121c416518410b2239afa0429b4d0f5c03e12182fe04981720e185560f59409155c2fe1069afa1559409121c48605c43d74cf91c249888de0f59d8a51345571b391c1042c63a1949ada8e199a900fc89615585ee18f86fa00f85fa17685fe22882fe04981722168ea23aa9b266a685526b598f61ca9d821f0985200980167379aba59e810a66986566cc983e1318216464403f15588a200f812605c885a6c984874cf888e502403f228863e0498172216803e121857b6cd8eba6ce44870bf8ea23a98eaa5d4862215e904e0bc9f4d00fc8a218f86fa15f85ee))) (q (q (packedGroup 5 0x21d85da0fd9b25073c7025948a860738d3e2a2829212793b5154c5d284087026d290723ae8ce66d4454b12f84ce6a79b4614dccd234c452737285173a28ee1127dac613184d260c449b7c99cf9081c0a208182020e4965e896448f3779f563d2447b77482f9114cc7a79043ef20a906220d43c76c69bde15487fe6b441cb1089dd20fb83c61b986f6114a22207293bd114c7e23d793264df88924db44478749f8e3ac872e7558a820098016044a091109ded21fc41cb0729f85108c6f64ed43f73b09b490fbc8966c983c61bd937a21992bd0f7cf224dc43c71b986f61f587ea4db923e4df93be4ed9dd258893ae4c988924f492bd0eec73a1fa8346046438b30189850cac2ce3cc9f6d0c8c98240342bf3aa883d0abd9126f29c6a1659965055c572055856e0e78bdd099e0726d5420f6a29a9e1ed9a9507ac56e5d18571075c14e0fd41af1a780a228b826605cc14a080412f3078c1a3774127095a179048ccd21458d31042c2e6376a176374406b39a9f3900fc03e01a90760bf81ca373812204981724a5812e4d88b8e614948901ac1ca048817207584222ec8ea20bf81ca1f7806a04281d604881264a5817b8689361042cb5e7a894ea2d9929501ac2fe0bd82c2075812605c806a2d78b720839fd901ac2fe0bd8eaa3a89d723a382e6042803e3a98bb230781ea06b97523aa8172049885a0bf803e0728ea275c82f22ec82f63a9810a0b98e8e07a826a0af8c1e06b8ce239782c205e83862fe8e9a01a82ae05783ba3d38ede423869a3b2805e2268e2244f42af05e82ae76c98510abceaa1868882561406b21682f20af82e61f4832201a807684882ad0afc6e622588a235e85510abcbd22ec8a0a0bc90520ab888235ea27d0abca9e15f862622682a2478995a3889b6107ac2f63278e7212780860ab87d105ec2e6042803e3a88ea607a81790a2c0860bd41eb3a8a1e63a381d60bf812605c885a0e18bfa30787de07a82c20bd81ae2d78b720ec820f07282fe049817221683862fe8f427d493b64a59fce037833e4d341eb36181ca04882fe04981722168bfa3a68bb25fa81ea3d3908e3b28e668f384464a441eb04882fe05c812621683863f3906e4a441d700f8bda0758ede2d583ea04981720bf81ca871810a0b983d62268ede3aa8ea2614872a2cb885a0e18bfa3a68bb28889ea28be826a0b083b23d3908e07aa3de397838a3b241eb2168dfd075cbda00fa1c60b981ca048810a0bf812605c885a0e18bfa) (packedGroup 4 0x6d49e5e1d3a15e6c9448b1079b3e3338d2e369848914fc3f612e9a9e0959afa14987f66b685820008f668479b3e38b9b46333855234b848b6d2894e62e9841000c62a3df8f8e14fa356150800266a8c4a354848a6d386a26af45536a782566be9ada16083f612e87f61548dae36989f22758dc263e9b426d382363e445533aa88762ad86120e7807e27c819d0fdda9e0959afa149862a3aa87f60fd9ada16080626d184da32a936a21d8ab61849b26185a1d215485568479e5e1129b3e6d4873a27c99f9155cf663e385423518e3236889e66d045534da8cda3358d9e6cf9b527539a0247a8ad24eb40631608d3e34c9eba333891e3289b4a6cf904a0188f963db8ffe5a488c2610899a7869b410fdc2566be852615385660fd9b467ae9aca6d243f75918eaa30784da2e9936a63e85aa16c9b266d29f7e20b9e71095c6ee073e03276381ce1b98dc21a1868e2849ada6af8d8e6d28dae406a27a6a79b4616584c663e93b627d9ca1073e0323a28b4e7b49d8e3aa9fc60739ada0fd8a121c08d8e6d28d5e32d82564069a9d095c5921659b2663ea01227982562748a3d0fdded23aa88766c9882a20d8ebe0e69e866d441cf80c8b4e7639abe35d8eb215481ce)) (q (packedGroup 3 0x6af84320169b4634f8d327ae95b62478cd23338cca6d29a9e0fd9b3e6d485b201884d66979ada6109a02158850a25780aa03e82b6010405b12e85260959afa1529abe138984202a9ed212c40030959afa0008e2e6d140030169b3e0959afa14987f61079ada0008f668479a9e334851e34c405b0959afa149862a1fd844a3338d3234b894e25198426d0823a1b88fae3e98f6e0009ada1538566016851e6a7444b0959afa18a87f66d1841e6b680023e986e20848e0238c8e1a14f9b4e6d09b4a33a89d68a2441f1538a11016c41e6cf848a6d18caa1129d521ce805a6808f86) (packedGroup 2 0x6b685821648061000da9e3639b4a000952663e85ae17080636be88966c9405b1f98475000c05a00080623639b49018c05a000857e0959afa36b80626a7a1026b685861629b2663e887242240635918eaa30785aa16085ae6c99ada63e881a79c405b0959afa149862a3aa87f612e854a))))) (q (packedGroup 1 0x145406321d88a61bd81cd000ca123639b4a000a1020008d8e6d2857e6b6806263e859e6c9a0327638872886406335f87e642240036a78002) (packedGroup 0 0x63318a01d000c06200040fb34c9e1e)))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(0,34274623550),(1,14524141822477),(2,14041887299612),(15,66975412),(18,55399466),(19,2143214871364120891942),(20,2143215221273492738599),(21,4277660736071227532),(22,15692379277956),(23,8316454741559356),(24,64343764),(26,8072368540183188),(28,8354456611933320),(33,4403268670215762066),(34,16796194523781),(35,15146926024837),(36,12942928595084),(37,14596634151561),(39,33747742880),(41,11565176787588),(45,4439367835568381575),(56,8530109511592084),(58,523173590245163783388996234),(60,7472923698868871),(61,3500503712831706249),(62,17554799163048),(65,30251779729),(66,8425176216738978),(67,3608941878620525188),(70,13766483845257),(71,2994939625224729),(72,31333114533),(73,7260167389125254),(75,62766766),(77,28367211157),(80,8811378329066123),(81,6133165420781190),(83,2310156276534588028047),(84,2310120247737564354731),(85,2310066204542032763051),(86,850083565147668361745),(92,7259960828305030),(93,7048439057683078),(94,7892168850291225),(95,58550957),(97,3699789372880132742),(105,27425579149),(107,16452051345033),(114,23801970728),(116,6836922257056388),(117,1182800013585709071676566),(118,14321487258247),(122,2356182993667414907051),(129,7259960425651849),(130,31333126341),(131,6274247718628900),(144,9575652813709838),(153,8315629299898413),(154,16042431721685),(162,4403268665779235474),(169,4403585948047482000),(170,14534585141962771),(171,4257602202084890669),(174,64317079),(175,17548612031642),(177,17553719923375),(182,5922058785329796),(185,105667),(188,24199113355),(189,28501422229),(191,34291411097),(198,29711228589),(199,42024595),(200,8318657934755985),(202,1533935066317859857),(205,37587527688),(206,10033596720490504),(207,19253272785428),(208,108713),(209,86580),(210,16309915047562),(213,8670639495398041),(215,11360360534662),(221,31320526470),(226,8318176627595403),(234,19524392069132),(235,9998206727893516),(238,26891067529),(239,32125832847),(241,12943197028411),(242,19662106279450),(243,2713463574772241),(244,9998689913027089),(245,8989294123900578),(247,4582072756907572776),(249,11016496292491),(250,21516596374),(251,3393298928511825042),(252,21516594318),(259,16241460797485),(264,30111259176),(265,17548612554904),(266,849632958894326690321),(273,10778994181239633437192319343614423826772624),(275,45656336921),(276,34155126446),(279,24199113351),(283,12392635386500),(284,15692245061797),(285,15691170269828),(286,7928874739770500),(287,15692245060228),(289,17556658220056),(291,2347050116869593862830),(294,1206513591393204647317671),(295,4185192351471260199),(296,16317842282664),(297,12530342776454),(298,15829952975015),(299,15828877659782),(300,15829951401606),(301,15829952974470),(315,1089945952003782355985),(324,15691842407049),(328,66968787),(329,34286171823),(333,31333109925),(337,2001149307240846345),(346,12805624387215),(347,16105367754923),(348,16103756617354),(349,16105367230090),(350,16799277072444),(375,4205426945293897864),(380,15691170269833),(384,13012184418957),(385,32942418080),(401,8601229854799880),(402,45120029),(414,7659993914521965582),(428,6415604758167185),(442,4258025584266135697),(457,12806297577106),(458,16655125670067),(459,16654588274322),(461,16655125669522),(463,8597929985124405),(465,3392910798193971749),(471,32005791904),(487,13011110677141),(488,16861684125861),(490,7755433906367141),(494,2201912642604132895),(495,4155541796699674),(497,7588219999861902358),(522,25282045098),(532,5119330199421596689),(533,4060769173009),(565,15422877698693),(569,14872049166469),(570,4132521344844763269),(572,16315023724741),(574,2106899606564699736713),(578,15489718126728),(580,7085755747341444),(581,16383072345223),(582,15833181032070),(589,4088545417140809),(592,4439755275993698454),(602,15970888681608),(605,6836922257054852),(611,1130697148568806995342474),(619,4602480243282624154),(620,11688643994617868),(621,577126495305366597022732),(623,12942929381004),(626,4511953607518947994),(627,2309849960702234670221),(634,15693453019797),(640,16245767637132),(643,16448427742887),(644,88108),(646,59085457),(649,11759150042456590),(650,32945580204),(654,8390194910039181),(655,14321487285390),(656,17551303466641),(657,16383207115918),(658,16383071587470),(663,5851778945556),(669,31998188233),(675,14872046561432),(685,17205013863066),(693,1534008740051973663),(694,11969020128410137),(695,11970670340647444),(699,32805067465),(700,15147331848340),(701,16796599294612),(702,16796599290004),(703,16797136160916),(708,6058736369181),(709,3811454284453059009050),(710,7448935515048132113),(711,7516303143849202714),(721,31317904009),(722,1533409364335669777),(739,1064788298824954388),(740,5118802502559740948),(741,16454885153966),(744,7786519121491432474),(778,30256771280),(779,15491466895520),(780,30256771232),(781,30256767136),(782,30255718560),(812,1736990112672209195556),(813,16455824940206),(814,23380213643801),(832,8213862748890262),(846,34267545230),(847,61182120),(857,8354875116201114),(862,17273598334602),(863,31853726349),(870,2236333553466789681826),(874,8354803970560677),(875,62232748),(877,15212286405269),(887,34154060974),(888,16448965138058),(889,16448428265639),(890,16386971754656),(901,6204153852401709),(910,16036111405223),(913,33752991924),(914,7931145443436184),(915,74784054865502219011070316880934038),(917,17548478867635),(925,64334004),(927,16383207119558),(932,4169151857939541654),(933,2347050046295766572186),(939,8847113526539938),(940,16454879108267),(948,34291182830),(949,34274623647),(950,66974958),(951,66972910),(954,7444245549811274778),(960,207625),(965,1289945344837040302727692),(966,217873),(967,221969),(969,28506688165),(975,213789),(979,221981),(980,147229),(983,59063961),(984,14179574227471),(990,22343102517285),(993,32935078037),(1000,8600133716494996),(1005,25411275405),(1009,215861),(1010,577218187818277337841174),(1012,211771),(1013,213819),(1015,3176173414194881038),(1020,8987851014893218),(1021,215881),(1025,2784586084132881),(1026,13766481484425),(1029,217933),(1033,25278890129),(1036,30256766609),(1037,215893),(1040,7444104811786046486),(1044,8174891275718697),(1046,8530729333014690),(1047,6556823552086183),(1049,31319215759),(1051,19523452548121),(1058,31856872077),(1069,17556538482335),(1071,4204719950711295108),(1079,27431622765),(1094,63820456),(1097,8385585190298159),(1098,32126883471),(1107,17281526635188),(1114,7190413071374861),(1130,17547939893415),(1132,3717098084220822031),(1135,4582917180491848719),(1141,4087236379032089),(1143,4295778346932706445),(1145,211743),(1146,8601302889474189),(1149,7049264362448905),(1166,6132957785691273),(1169,4295601049061874729),(1174,10068163423646225),(1181,16798347274957),(1214,3068228997557279244),(1226,8318859921670189),(1230,15691170269837),(1248,16034767653517),(1262,523249332865300922278940713),(1267,9857678891561489),(1268,5849485163033),(1270,31859234459),(1271,1737170469836129591343),(1278,5439181568529),(1284,31870767271),(1286,7859057904404525),(1291,14593540811322),(1292,7858231926919209),(1297,7894105345779741),(1312,7260786947824671),(1323,147217),(1341,5922471102452356),(1346,12185801661065),(1348,32122162831),(1350,15829951401609),(1352,15832234676391),(1353,31855302285),(1355,32123213455),(1361,12389946041479),(1363,4131889198145559180),(1366,30254925972),(1368,3212344186721561108),(1370,2960001043836194324),(1372,34150385297),(1373,7332188635869841),(1377,8316454204688524),(1381,32808217284),(1382,16036109831814),(1385,31734471363),(1387,12530342776463),(1389,61179560),(1401,1016519721563463126084),(1405,16448426692230),(1408,49102489),(1410,59091609),(1413,32928516757),(1416,66962079),(1427,12393307523721),(1428,16447756654218),(1431,41759897),(1433,30255718093),(1435,16448427479207),(1438,32140284584),(1440,4258024827678390317),(1446,5922058382938758),(1450,9997661133616145),(1453,23376050819604),(1455,24607800977),(1457,17556665624210),(1459,30241013390),(1463,2994729975557140),(1465,13696690890888),(1467,2254040225876890908720),(1469,12252776573075),(1471,2254039801739206746124),(1474,4403828865614538797),(1476,8316455009966139),(1483,2180108711771348426797),(1488,5660817893910927901),(1490,4295322396969738382),(1491,4294054382359633578),(1492,32946874533),(1493,7048441742037636),(1496,14319869312144),(1504,66958011),(1507,2143865151686605611144),(1513,16035036089990),(1517,4295672793815668390),(1519,16860475116164),(1521,1182384348190868744244356),(1524,16310720350852),(1527,16311526185131),(1528,63822540),(1530,16317309627028),(1533,4023837646518253609),(1534,2355930438593145549965),(1535,17209454072986),(1537,31863169677),(1539,2887238926039522824),(1544,38133316108),(1554,16799269720072),(1556,66968759),(1559,2995696216324634),(1561,146193),(1564,4259572931713063465),(1570,9856644067895313),(1579,62246572),(1594,8316453933619245),(1600,302570942955811345881567898141),(1604,8315216172442157),(1606,8316454739974189),(1609,4258024827672092717),(1647,5921439236297348),(1657,16248972303886),(1662,32945576116),(1665,2179892397837290326036),(1672,4155541796699677),(1682,64345780),(1683,8527493062551195),(1693,2678969353654309),(1704,4402420664750877220),(1709,8811238461095578),(1713,4185192351471292457),(1727,32124522121),(1731,5781250957926957),(1753,64309897),(1755,31863166629),(1756,14521590422153),(1762,62246604),(1763,31870785736),(1766,4257672983957496877),(1772,31869474987),(1782,15418175088691),(1792,16310719302276),(1800,9575653082669580),(1811,8809037422996115),(1813,14592727389828),(1816,1921854294739407362602),(1817,4185967233640484909),(1820,32528492181),(1832,17553723324064),(1845,16386971754544),(1852,16311525660298),(1853,8596278272615957),(1854,4006810749039628455),(1859,1921998830070982023740),(1873,16799558127732),(1874,2199835731973388825),(1877,16654588274325),(1878,19661164658202),(1879,2180396800715292686865),(1880,25140739734),(1881,32944525492),(1882,2784864855931409),(1883,41756302),(1886,147225),(1887,1626381703966952278029),(1889,21246529566),(1890,59087561),(1891,66968763),(1892,15489718391438),(1893,27836912270),(1894,30253355662),(1895,3100011436192793),(1896,174877),(1897,532949359869978338324987537),(1898,213845),(1899,8425243860378778),(1900,32132126375),(1901,12186336434820),(1902,16797540657860),(1903,16311526184591),(1904,16310720350869),(1905,9998210889430041),(1906,14592726067728),(1907,27295045803),(1908,59091616),(1909,26486067365),(1911,23801450149),(1912,27432946341),(1915,16860746438821),(1916,34288017038),(1917,4277449768890374298),(1918,19596466991638),(1921,26488164517),(1922,32928518309),(1923,10844765995952660),(1924,7982875949593),(1925,15828877659791),(1926,31327604873),(1927,32139233448),(1928,16455287541928),(1930,8847524773337740),(1933,31871031461),(1934,17205151229075),(1937,30255718605),(1938,6838640511356036),(1939,32140282028),(1940,26757124263),(1941,2033040466503014632085),(1944,30645766805),(1945,16797136160921),(1946,760548303969697350079247901),(1947,12389946041485),(1948,4511953607518925965),(1949,32677140652),(1951,31871062732),(1952,16104159270543),(1953,32931145362),(1954,28507736741),(1955,26488166565),(1956,32808217236),(1958,31863169707),(1959,11970670339856969),(1960,8529765377337492),(1961,31870771879),(1962,31858448013),(1963,32944540840),(1964,32945591468),(1965,31871060013),(1966,31870799016),(1967,11978432912009),(1968,11842739051140),(1969,31332585639),(1970,14041897835146),(1971,34273574542),(1972,66942647),(1973,17486885510315),(1974,8142874722520726),(1975,61165731),(1976,10104245042033684),(1977,4902736579635454472),(1978,59091664),(1979,66974966),(1980,174873),(1981,24469058071),(1982,2236207379969595496098),(1983,2051487103507484191878),(1984,7933291039),(1985,25146769567),(1986,4421283068725254309),(1987,30253331089),(1990,59087513),(1991,4602202692570930850),(1994,12874882309805),(1995,16797136956100),(1996,31871062700),(1997,7754883347613836),(1998,16797136956052),(1999,2198555448270330287631),(2000,7473128781458061),(2001,8989294401258658),(2002,34282487967),(2004,215833),(2005,34154072750),(2006,2784860963090961),(2007,16035842445477),(2008,4277625690750802074),(2010,16042292241063),(2011,19252869607958),(2012,8989020060222626),(2013,7444104398663094806),(2014,8989225404423842),(2016,32945579709),(2017,66974903),(2018,8423450695245967),(2019,29711496882),(2020,34284598967),(2021,8811239547181722),(2023,5119331988141257753),(2024,64343732),(2028,64317603),(2029,1894291770786889143430),(2030,2114708356470792),(2031,1737170321802696613417),(2032,32677152940),(2033,8989219225161895),(2034,16248049867460),(2035,1659437721558722568),(2037,31870799048),(2038,38133316116),(2040,7508385767961233),(2042,5921439235773062),(2043,30254931657),(2044,15212150611629),(2045,1626381143147302636052),(2046,114883),(2047,2093475991198667276),(2049,7755433902163608),(2050,19657938711054),(2052,31863175867),(2053,14321487286926),(2054,7568867561991580686),(2057,25140472974),(2058,11839786261130),(2059,16245767606917),(2060,66972859),(2063,1948551218563944980),(2064,8847524772546700),(2065,8316453934678061),(2066,30256763552),(2067,5138402540597580826),(2068,34283536543),(2069,16243075664012),(2070,15695473642125),(2071,34279874190),(2072,15147331832453),(2073,8354461990884038),(2075,38401764895),(2077,974433967462144446370950),(2079,3500961729889246852),(2082,16864778488461),(2083,14595962014349),(2084,16995225774216),(2085,16454879106703),(2087,11839114910340),(2088,4259468213047351978),(2089,30254926005),(2090,8424486197076111),(2091,8597925937834525),(2092,3825679535355226653),(2093,16455422024878),(2094,3536461239548154380),(2096,242097246661044954162793476),(2097,1533938093599765516),(2098,10068163423644689),(2100,17548748612767),(2104,15692245060237),(2106,34290114223),(2107,8316454338644108),(2108,5922471102454409),(2109,16103756617357),(2110,22276404709925),(2111,16861684124292),(2112,62215845),(2115,11841933744778),(2116,8809037428513434),(2117,30256766665),(2118,8597929985130549),(2122,25140739726),(2123,8847524773337796),(2124,14785835651086396),(2125,16103756617349),(2126,8314525739932172),(2127,25279151761),(2129,15146924716692),(2130,4313690213694644879),(2131,3844292071432464516),(2132,10068167183053329),(2134,6626779440683053),(2136,8316453904472613),(2137,11422416409),(2139,3970782161124006538),(2140,4060605176832922758),(2142,7259957204163206),(2144,15490522110117),(2145,6626901952850463),(2146,14248461811354),(2147,30252810385),(2148,66974937),(2149,30251761809),(2150,15966585308808),(2152,6054435633689),(2154,23529861777),(2156,15147331820165),(2157,13353363513988),(2158,2887520679655385105),(2159,28642218644),(2160,7895964702025872),(2162,25144941216),(2163,59095193),(2164,29711496874),(2165,4403268670215775896),(2166,8529490094680212),(2167,7894171539812496),(2169,32946903732),(2170,14041762306692),(2171,27417975433),(2172,28103220877),(2173,17555470255266),(2174,7614145052117161),(2175,16310720352421),(2176,2309849961116699009165),(2177,34279878319),(2178,59087505),(2180,16448965925035),(2181,2309849960698873192589),(2184,28501960856),(2185,12392635386509),(2186,33216123572),(2187,1921854294323869284397),(2188,31871062573),(2190,13766353039497),(2191,8072368135432852),(2193,9997661137811994),(2194,3392910653373043239),(2195,14387649782409),(2196,28494080647),(2197,7297072978272909),(2198,11565311006345),(2199,2208609392785905769614),(2200,4185967232828887085),(2201,16447354001037),(2202,14038541081226),(2203,2253679091003568709677),(2204,2180937797416389269156),(2206,32140284588),(2211,30252806801),(2215,31856088719),(2216,14321487269511),(2217,3393052224650288779),(2218,31869458595),(2219,2180107440857894114828),(2220,29975465615),(2224,28367202957),(2225,10351839440555529),(2226,3176173276195987983),(2230,8315629300946988),(2231,28642218677),(2232,16243071416365),(2234,12530342776457),(2236,15828877659785),(2237,14588969297037),(2238,16317309628629),(2239,15829951401615),(2240,12392635386517),(2241,49378979),(2245,4257601499295926797),(2250,4902736167184380433),(2251,1847850863912619679785),(2252,2180758780640098328716),(2253,7048438627709449),(2255,1848031001423823249929),(2256,2994940296313369),(2259,6556824359492775),(2260,16310720088708),(2262,12390349482628),(2264,17273598859435),(2268,8529282855940756),(2269,41759374),(2272,6203865254613542),(2274,2189837474263777497224),(2275,12803069782666),(2276,14179604701327),(2278,14044990873741),(2280,7259957204163209),(2281,33730407566),(2284,31329723048),(2285,30253596825),(2287,30248091278),(2289,17552509595286),(2291,14592729737758),(2292,14595940194357),(2293,14180417068596),(2294,32808217109),(2295,8600408595733648),(2298,17548748608671),(2299,17486880005263),(2300,34291162799),(2301,30253593233),(2302,14038137638532),(2303,59091601),(2304,27418237485),(2306,34273575071),(2307,16868812356261),(2309,27418188301),(2310,11839114382980),(2311,6626366317419021),(2313,23129574037),(2315,16039741299332),(2318,30248103583)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s24557,get4 s24557 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s24557 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (packedGroup 6 0x7a44b877a3a18106fcf624cd81be4d5424b0358a620924a9f0778a9e76942eb0ba88e50fec8aa0a643e786ca06218640eb0c483fa0f980e92d4c8b222d88c50f5c3d67de453b14e93fd2cfdaf26c4874e6a44b1f0b888e5010de4a010855a0af4b0b20a9a4e20d4aeb8e49d6d2b0caba8be9df52afd42651d84824e74ab728f82e5236c8da2be4a9f10c84361a94a9b3598da525ec8ba25e89f92a1c3820e1934929cc5ca63d48f723d885129bca7a39f4a5f2d69eda5484a5b0e5a11128cccc67da4a273678d99288e0327638e8a3ac40ff03f8531287cbee7db9ef22b64a1715c801211d41f742d81f62d583f1281d9fe6ca8ad26ce49e333f8b9678749b36719f3e716498b3b78eda2d5a3a525ce0322d5a025127c49e6ae496727189e22f7473b1858739256c2ae8b6493f3879cb124ce27201748df0b58a5d1ffcdce0b99f1d053cc0a05343b30c083820b38bee77e83b1091c0d629882451dbc4be6f9431b0c6931913bc482711431b0c694ed111e1ea185431b24c831a25687ea53a88de72883423aa831a7bb9d8e3a18e8a8ed876e13b8446229868687444ef13b94ce47f88de21da01224f476f0c6a3b6237a1962a2876e4098eb2874476f0d08d3e0c688de58084ee5338876804889628494ba05b945e1db8d261ff495b10494e924fcd8a757493353b88de7e494e90bfc7ea0bf48df237893253a48df53a949e0c68e9e21694ee1048b7e30c8bb27e19eee4d694863a087ea0c2888a3f2945d0c6c31a4c6482f1dc8615109c00e8fe431b13b94ce10991fe059831a23794ea1019d622cca3be588882e24f887630c8c3a229a1d28fb9e9a175990637b990924fc8761019d622d48b320c7a43a8ef83968628ab615386e62ec882a0fb834230b87722a88612185a1f287ba38920bd1fe5338807059893d0c6d29213b94ce10991fe0598a6e0c6943620193590c6c4ee533842647f8a6e20b816623794ea25994be25694de2a0a1160c68971261ca8230e480706d880670843cf22483cd25cc4ee5338dae0698d8a663482f10991fe25c891e20b935925cc8de10991fe13b94ce53b8967763935a37393fa536442753a88de13b94ee10594ce80c84262cb86fa30e8a1236b828605b8d8a641442722988720d08425256df5a4d748df53a88de24cd62253b49030d08d3d238cbb286448df527885a24c84ee53388e247f96aa3ce91e623784ee533885a24c88e247f96aa3ce94ee3a78bf653a98527e18dba2ec895a240a116536495b2968b15238d4ee21694ea13b94ce105a19623494ba256935a5368d8a29a88e22a29b626cb887e36b495b2fd897e3038e9e4d688de5218f5622296422c7493f36b81a684e8a1124cc3820e1934524ad74a2a949272f48bd620c492300f9f8513bc4ee7c694e913bc4ee53a8c022489ca253b492313b94ea86391fe76294ee588890113bd4ea101935a4a494ea24894ee4c6838213b492353b94ea10591fe1019d8a240d49e4a4931a52e935a2da80d620b890252188de3d69f524f393ae1f988e1240ce8e614a0ea36e94da06e8a722418a26408902a3fd8f1e24f8e2e09144ef0c0841647f8eaa7bb9d8a2cb8e8252e96662da84ee53648ff177897123dd866092482f52e882e50d48e35219f0251748df521a06e4d648530e18851234ce8e7bb87d600f48cb2219741231ca4a0b948c33278d9e82848ab0609fb521ec9da189486f7e58dd9211ce9e79a483b0b2900520bca7206da32a201d4ae80248032018801203c80e20b9bea173992120bc5c61729979203d9926ff85c2749480b18986128be9bb1201dde21ea48038189e565ef8fa11ffcd9261c47fb3dea0f90d8c03a00683620bb47f755689da7ba47d366d8762667478f10e842e1cf47871e1878e16a85ae661478f89b9cc11e1dbf66f385b664b47836bb9ab21609b111dbc7ee4e49d864e893ae4af8382831475b718876e16487591dbc76e6f9477f1d89ca5142d8ce1429a1d194dc8619499c11dbdc621619bc11d6dc7a1609cb11d0c7421d6859216a9acd1d6da921619a8d1d0da9a6b585826bd473b28487335a087321ce858616e9ba91cedbca1689b951ccd68285885c65cb47271479381163c58e28447231c89e391c7c13e15d471b2f99e9d0ebc3820c09dfa0eb47171c584ce132981d1c5d81213899391c4d81664c84d2658458f649858e1c4858a8ab47131639c8216d9949163c5ba16f858e65041ab00b801606a454b1529a1d1c3c6427044603180846e01b82951c1c2ca2e346e381f89751aeca6a22f89b1193c15e18a4633363863e18c9b0918fcd8e6b946331609aad18ac62a6c39aae16b990518ada928c598ed0abd9120ab45ef71b995216f9c99155c58e66645537c29f2d0abc2ae15485ca75f4553645859a64f454b0ad858e68b454300b8016066453f0049c55145c13e7b2450b1629a19122cce6838444b01b846d107c72a1c98c8600b85750fdc59a69542b768f9a3a16c9a19095c89a77441cf6da9b5a2499b61) (packedGroup 6 0x70e494f049809a094805301484ce1329899094ccd20948e0e19bd5b6172e1f653c44d337b9cbd0d4d6f603d42937499b663ae9d2d09ec3526bd409b32c8e5a6ee40470268045049d3b617281261be84d20a48b463bc412717294f222881261348f763d28ef227e827a196866e50e44d317294f22288f4a38384d119bc6e619b45cb53c8126188894e1bc86fa28489a21729439253cf06049862253c88a23c38ef63de8e9a7868d3e3db894e280899a2af4f7b1f89ed28968de13ddde1a3838ee5134c4d26ae4f7328183193dbdc3a3879c313d8cf622844f6711c846e319a1353d8c8a229c4eff2ec9e29366cbb281044d36cc84d260f412704985d6366827e09d86f23488c664ce8efe4ed4d9b4ed812676d806604f85d68438f05049c12609f86fa36641273d885f61b98f660198f6e402a1ee8e899be7af8a760ff81ca0498e993dbcf621b9865a50e4f6b2288e993d9cf6217d8f0622881c93d8cec62844d833609c393b8cefa28449172aa89162ab45cb3b8952e1724f4b3c78ede3a281213c3cf0e3c74ef71a18f1e3b98ef64ed4f33345966e3cc84ad3cddafe614a2e93ccc0227b48de119bd8ea28445cb19b85c93a8cd2a3a84f1f2978f1d3c8d79637b979d3c7dd2637b9d293c3cee63bdde1a3bd4ea37638ea1231cc9222d87fe2314a5f37e8e1274c449b6148499254d3b619887cf5e98e3a25480ba1f38a5d35ccd7235bcd165448de612b8e8e02f9eee2f48d6e8974f0b09d80665d54d7333f8dde3759f5635ca0167884f072288eff6ae983e1309a993bec8a28114ef73bd8dee6fb9c3a130989d3bddc3e6fc84c26284ef33bc9d1a3849d153bcce1e38a9d253b9cee67478dee7464ee73818e1e74c4eaf260a2a1166dbf21669c85198ceae74a99da19d9d01196c662196466f19b8ee53b3cece7494eef7459be613798953a6da9a6ae84c66cc466319899ba19599c1198c66e1989c11196d9ce70b865a71d499f3a69d19266c99a746899e65f4eaf3ab84de628982619d98913abdbf266d86766f8404f3ab804d172d9de63185ca66d4ee76f89d06172996d3b8dd8e8d88ed9268c9a270e4ecf6fa859a71f4eaf3ab84c613498593b1c8a28b84eaf6fa989a1309c35199ceae1999c3e1959c853abdc76742865e70b46731488c1e6148ede2cb9cf9199c6721999c113a8cd7a3b6499f2679d11268d9361729b85188c622561499b74389a226699713a6dc7a1669be5200cb6e2004e7f6d98d41396c4c26204e3f3849cb5310cc426554b5b08999c50d4c3720d48b59094c42e10d805d075c9221fc418b815805e04f8d7624ca26680c8eaa22987e62cb8b4e3438e860d087ee3ac81d60a0818a09482ee28f8bae7a841d72cb81d65998ae9075cd0e2ce8b563aa8c1e106a1de83481d65b18c0689a4e3338c84be1339be938cdb861369c35389ded244a4e1b3888e367464e0f3349e1d380ce2238b9d2537fd97208699d1366e2e2284470f008857118dc636670862e66e4643086864264d463718d870d08ec23a08b9975352cd4a625822a609465319499a52cac06e53d4a6f1e5975102dca6e2ca966502bc1fe02b80b5039c416229404701180e5001c00655b461f366981a0869825163c61e1634d9b088822e6314d9313884ca70d40af02b81fd360ceba7104653088983d18ec65218e86366784d6700f8ed9356c5b27494d570a088a5354cd5261684e26fa4d5313684d66264cb332c84d612f986d231c8b22314d4f24b9a75352c23a08899d5351ce223829d31350ceba7304d3735785da1a197de0558eaa7d58da527ec5d21a1870109ec2921a48a2e081412709d80661a480a24029ebe66f827a049894e59789822ed89f934ac68635d8d23175a0f514ac52a342867e8bc4d130a185fe069427b019827a42f451333785fa1444cfb336a05933dc06e0b64cf328ba095261cb7a2614cc347480de46541c332f9172070916132fc1b606e92d932bd2e236f931514ed4a214e9439002cd8e0024cab3638d8a4fa4ba363298fe2b4990d152d9f667a85b268343f731a9fc10adc54a0ad85820fd497b2ac8ada25e8ba10bbc2ee8d69c4d329c9267734ca316b9a9929cdb3629c9a99043c0660434c870b399fd320c57e2204c5f2a2998e8239d39316dbf266085967214c573659ffd314dee28024c4f0b38319302ceae3024c4b1be887684f41731538171308ce9e52a486f10188a50f9e1e60f941d776b886e30881d50fec03e7bb41db2608a7e07683f9311dc7e740865670d4c4362082166714c3f0698c068804c2f0b981e20fc4c1b09a8d312fdcbee2fd94cd302defa20d4bc703580da4904b7703580da48c47bb22287b9263cbc6263451717a85152b6cbee2b64b1f2dd8b1d2f5c07e90b426f1a4826e7e24bbf2b299011eece9e1ee498f2eb898d1acd6be1ac4ba7219985d2e3cce690343d32fe83d12c5cfde8b282226034aeb2ff8b6e189861604fa16d1e9e1be1e98aed080c2f22ba95460804a572958b152e2c796)) (q (packedGroup 6 0x7ec83d501cc00e01194f237382fe0b980524ed807286683d5143c00e01194f20bf88a63738d5e3688aa6337828e02680724ed42ff37382e63578cc689e9e7e0f589e626f42377f58a362dca1f908adc3271e865673f421f0878e3638a9cb5087dcb238b9d1504ac22a04a821d08cc8b222d8ab508ac22a6314047003804635a94f208d9d8e5ed85e63b78eda2cb8e8a2ec823a1f987ee0d08a8e8be823108ed3b67ae8099087d9c60879cb108dd4f2003804635a85da7cc82363379d8e15d856e1bb86f23b693b601382fe89642378a78b5208cc43687d422b655822a65d418b228812104ac23608699d5023c08e04a9cb208e989504ac23208d9881023d95608e9819014c0520239c15011c50e011812a1aa943a13485ca062412b14386aa50e92021b38189011c50e011812a72f8dfa72d412b3828e2e74a408f014870d011c50e0238746011851e0039eba34f9b8a2a4865d011c63a1d18212143800e0238cde10b9c167169cbe0629882199995604a876e12e85468b1857e3e28f02011891e7f58c767cc476f56da1f5199c08e199800d1d1c08e147850e003808e337842e56da1f64ed92061db86c61d1476f06287471aa943d1c3cd9261b4677134861e46e463b143863919bd8da65c8ad2661463b1aa8639199c60a1c945cb0979125143c08e143800e02385fa337842e11d801e172465f199865d14dc4d250e408f02380be14d46673818e3672f465f3829d1d14dc63a1aa8536199943918ec66650f45371bb808d13cce2a3819d29023c08e4ed429322884ad094dbea65e859671f412f2798d11023c292024808e0948292024808e019800e02986aa026808e5fd9ede7ae9e1a13c8d0604b9b72568973a5e68a4646c44f37ae8d3e2578d0112be41e63d435b0bd8f710a4cf6a0038cc67b7866d094c2721d19a99062dc16716865e72f412f72c876e70c409b38c9c168929cb5023c09a32c9c15017c0aa0d687e20de9efd003c08e003805e094829234584f214d40bb3909751017c00e815805e02e808e53c812e1fb87de1f9834600f84ae062805e00f84ae7638ed224ca34e3468e8631984b61178e721cf44af1a68ed904bc43212b812e61486964ed88a63b78eda7948b5209c82822cb8d1a7d185de14a44af04b9d8e614905d02ec08e00380ba163a05653c82520a484f204bc69a3cc40bb02380ba13a94f204b80ba003808e017869a062435718e89b104bc0ba53c80bf3b687e600f40bb003808e19d8d16544870e379812e12b80be02e87ce7b38e8e8f188a61068b220d547cf0238676345870e12b8426544800e25382911c3c08e19d800e1a6805e383829119cc67253c4677003825118dc0aa3109fe917dc36e83c452b3549bba62084de72d44ff2628eda0bf8419139d3b6481943e1b19cbe671867672a427f352899a620421738983bd048c93e60f400f00384f6023400f023800e19f84e6023800e19f82161be81227b18f1d085c27e5e49796023800e777867e1c085d63c7997e419852a5e999de62782163b991b6254891509fc08e003867e09f84e7345832f3cc9ed509fcf1e09f86fa023800e19f97a64198dee3c88ee65e687ce245427f023800e3c7867e7b181233188c661c384ad003c08e048827e18884e6345868e37984ae003802a10c94f23fc8e8e7bb846600f400f023827e18884e6048868e34584ae003832e379442318d95ad048c1223c7432f1f5846d048c27e188808e342812109fc4fe09f808e13d84fe23385f66fb857e02384223459afe1a384ae62784260cb89922809d2627684de3539d11108c4fe23385f66fb808e2d69d2610886e6137989e5428c431f8a2e92d6c4fe74c9c82233808e41999de19a86e650e44ff13f8e122289b31280cd1612b8d6e3ab8ddd233c08e280868e2334abf3cd94f1280c4fe3c748cf13d870113fc08e233832f13f90661a38de65e9832e02f8d720a18426253a3b28f1494f7d58dde7659e21233c08e13f8ec628486e638e863761494f1049c00e906408f253808e8158a02049461f1878c41023c08e2538d562538635023c94e0a48126147894e049805e0d087ee1f98aba2af808e301819618d89c623394f2307803e0628bde373a35a8704b476ee87fa72b48cf35994f1082c8ce082408f017813e067807e01d86362ab8aa60238b722ec8afa53ca22a3b4a3f20624abf04f81a6066a02a301807e0239d662bf45e304f85e28434a031478291266cb5a72c46531949af5253c126253899a14386f63d8499b1bd813e3a894f1253c12614386f63b8427f09f9b3524fd8f608599a518dce1a24f9cb9134c6364f7427b5cf973a09e42933808e3e72e412704993b5094cd461349cb9049c1262538252705829238c9b663604293094812670e9c1637d9c3e3ae8cfe7ab9c41094c94e049825226684ce0a48e31266dcba72d8e7e89242530498252253812626684be3889bed266dcba2668d41268c57e066499b72e9e1a72c8cca7878df272f494f049894e7058e22) (packedGroup 6 0x2fb807102cd2d21b6917502ad34e0359189029c2ce5b7407301c9f9d028d1c24cf944e401945901ccf423d3903625e405f2fc94cd014c1620eb404f01380d2036927d013d1ee011c0de456402b8cd923d003cbc64e54007011802a001868a017800613d8045001c04600a800e013805201c9e1631895ae54480b2229825e5a6814600186361f887c20248206046a2b276f8a7620c9f8e2f29df5001cd1a3478c6235f806e17c8b2a7009756029837209e817e0018e9101cc052011802a013869602c88a6097835e17d8091014c04600a804e54480b200380720148d7e53c93b6614959a14a4073011802a013805f5448421014c04600a804e544843200386960248cde53c98520f58c7e8bf404f014804600a80b2013805e85e800e1f784b634783be28e9b89017c02a014825a01185060874053014804e00a8046003809276f94f20859d8d013c046125849200a86a210c800e1f987ee0d08aba53c8c1e3b78eda2cb8b562d38bb22f48bda2a3a2fa393402b0138046017802a13e8abd00ac046013805e01ca2f2345a2ea00a985213940730118502013c05e013804619c804e017802a00380a2480870217f8071028d67a48080a24ed404f01184f6017802a00380aa549804e0d591ba50f84fe194404f00380aa00a8d5e480827e279804e3689e7e336978e2dc834102ac61e00a920101cc18a187405f02a807200a86e61bb80be03f80463c2950a2e0800e06989f227989622cd8b4201740ff01180aa02f800e14486e6284867e0a440bf02a86ee1b980461a380720038dae02f8d7e27993b613c8eed02fc0aa00a818a48040ab03f802a01194f202f88a617d84fe02a869a57d80921f88b2903fc04614080bf00a800e48094f209f861e279a05e2a940a31878d7e14a40730038072504804501cc506011404f2798aad00ac00e011802a01c804e09d80be7a98d7e02880fe4ed866250f40bf1bc804f0038072013952602f835650e40bf013800e00a807235f8046345a2f202f852a4ed404f003802a01c94f20139d8e477404f0038d7e01388a64ed827214a40bf3459eb901cc07200a804600380be53c80ff1488c1e1be86f2614849a12a8bb22f68c622a640bf01c802a011867201c8b5200a804610c800e53c98520f58c623378cc64ed84b202a852901cc046003802a01c80a33458d5e1a38dd632d86fa35b8a7e36b4073011802a0238092345800e01c88a60429d961028a7e88e8299023cd161a6832d01cc00e143809100ac04613d8029015d9c216599b500ad4f202f8046003850213a85063458d5e10c87e61fb83461f7805637684b6009802a07697e267e872e117873d015c0461a680922298282087405313a8045013cd5e79f819289e4047003804601c80520138d2a17f980689e89e650e8c4638a8229013c04e0148072011800e015870217e93b659e8f69015c05201c94f2003804635786f636b8da63188cb6260943a02380563018341023cc1e28b89de1968d368848b3a80c404f0148072003804635786fe1be808e0288dae89e8da63188cb626080fe015827601393b503fc0521be800e36b804601c8d5e3698c6232d898289e80a253c808e1bf8bb24ed9eee0138b4e0988a3d028c0521be807200380463578dae3698a7e82d408f1be8d5e78d40530238052003812a011409b15083a1023c09a014807253c8046003943a06b920203f81ea0d08aba301808e27c821e3578cfe08d8dd9023c092023912a54b814a0288eaa05c923a22983da7e541eb0038d5e3378da6182851a02341af35781ae1f983422ae8c060808436549820a229823236781e908cc3fa09782327dc420b30185320a68cfe0829f3682542031348092093819289e853106bcd5e10b8cde36984561fb83420fe8b2e2a39f7104ad67a08740ff134952604a409b014821e00380463579e7d014c07200380460d880fe22993b602680520a3836e33d40ff08e800e01194f201c836235784ba03f899227589e627783422b28aba080853202481ae50e920207a857e2d18dfe19087fa66d42030d087ee1f9851a840867628b9f8a080a1c10a3e10214d40ff08e800e01180720d88d5e2aba0aa1f987ee0d08b720a3853203f894a36897e250ea1e68be84d22be8bb20bc82ee378428f14682fd08ec00e01180720d8854608e809a4ed423b15180460038d5e01c823a29f8dda31e8c6227789d60d89e628408a6e50e8afe0c6828e5bb454753c80460038d5e01c823a29f8dda34387e60fe428f38b9c3618b9c7d08ec00e0118072357828e003804653c80720d88dc6151823a003850e0114547143a24e14c450f3578cde36843633578cfe7f58dda28b9d9679f42ff36a9b6e42286750a3db8a376407353c800e0118dce372810a01c86ee1b9a27a3da93b501cc00e01194f201c821e2298dce0b98cc60f5967a1f983467ec83621e3407353c88a600380463738dca042850e01c89de0a38aaa08e89560bf410b357842e33781090bfc2e61f983428bea3de))) (q (q (packedGroup 6 0x286962205f8876058933e4d388de4d54163362816206482d608494927c09471064d44e4de945a3498935058c16250b417f21080a2017800a02a80e205b8d8a28680b21fb8d3e8fd8a4e7c3a3fe39d831a2208dae763889636e817e3999ce238b9d4105fd44e06e945902cc05e02a80e202c416f00f9f868ff831a2ac8bf62869622515935252c947a8f482d62d8830a4758ade4a1902e7c394ca7dd8e827bb40e300280aa8ff831a28684160179622028887221f80e21fa8a123658a1236b8a862fd816e05f8ab249f819222f8a6a31740e300280aa8ff831a017962202888424d483b21fa928502ac05e588800a028884202a960a8738b7e1048bf62ec8c3a1f881b603881a621d81ae46291c24769f0247241af36281665888a86293831a2ac820a8f381ae7ff8a824d3420b05996222a18a4e75a83b65208f462a0a3f23c6901670886ba50841a706980e306d80aa1048b7e30e8a4e01787e2002960a0c696220288842515935251e821e7c08a82525887603841b71fa80a906bd3560829349038c0e24d440ab09580a9038d1fa53280e24fb40ab01780aa21f81ae069c0a200281a636b8a1205b8d8e226990506bc00a0c680a22fd805e58888424d483824a182ce06b820677180c606c8f4240d8ada22e82162429df237381b5085c00a0c680a221f884201796224d492860e09dc63ce91e606b8bf60b38206085822208991f906dc3822fd82ce0819dc63d09f5247e830206d988a507422347e80e2532421f0e0945661794b1085d32e4f891a64969249064d2724a2927e3a78d9629489b5058ce665168162513400b002821601780a28ff831a2ac8a1a00f9f8658880b28739f0e2f8930e4c28b6222f92aa304821e4bd9312362a0320c28e8206440b38ff80a9002c05e00280b2085803e7e19622087d2ee4aa93067c092f502cc8764b4400b085857e22080a215f81a6804800a02c889e06241bb22f8be606e421722682368659dd2087821601788720c6822240c8a8a2eca19230e423b2388c3508dc0a221f889a0028dae069818a2844223088930508ccc124c6920e4c4930a2ac8be62d9830222f819108acb4e2cb88fd088d30a0589311087d2aa588805d085c0a24c342135ada03e40d8b9a84c420b3a789b5081c38231442033a783863ba419325f8906294904240489a9017c2024c8805e8ff831a0288bf62868842064820a4a7a3f629381ea531871a40d90860848a1221d8205084c16e315420b06481db1fa929d064c2024c8805e8ff831a0288bf6210833207681ea32e91d640d93664218192081cc223628ec9076c2020289322017a3fe2fd831a286884221f8a1205b82ce53188be07696b62e7903a4058d9626e405f0179205076c8be0b38ada7688b9106ec90657941931019dd290ea221058c97e2b5405f09580a2210805e4c8831a2ac81da104820206e8e7606488763088206058860e8238f5e2a181ea6de9b5e5aa9656265a04d058c2064c881ba080816607684120c680a239d81623ae990d081d322210820207684122618f5e4d99d6a53941934c8820207684120288191080c0a253541db4c8831a02881ba0bd8e760768202081929e0b39a1286e8eba1839a0d081c19207642034c880a206e81da059831a0848842101889e08081a621d8a865aa8f4240d929e1139469080ce760bd82024988e660b598e1080ce760b383aa63898d63cea3ce47981ae088a009076ce760bd831a4a194568f482ce2d98b1268484064d441bb4c880a221f94d622681930848805058ce76643990639988f282e944d038c1ba0e081623c58241028df1a88280a1035d2ee85992a9028c0a23008a7a2268c35028cc0276280d6028928a49f915a4a79622489838229888422fe819200f92627e19eee2e9926a3a1831a0c280e283282c27b8419321c887e49c924e0f48f3a4798b1a81b848502ac03e7e1a221028c0d621081da58880a246282560ec8319028c25607696220359d8a0c680a20b39d8a21088722a19dc63d09f5202a94b64d5830262240ab21088722a19dc63ce91e621f8bee762925a4d380aa4d293322988191076c1da53941af0e0830206b41db0359d8a07692067748406080887221f8a864d994020f48f5249642034d9946a20e94c5076d206035831a0b39d8a0768e760bd80a21019a1207ace6651a40a30b3884202841db0c682ce210887e28481620ea8f463c694c61b68249028c0a2113903e3d39dc60ea83822a1816221d9331035d20e76288424c291764c48b6a0358c0e29889064c896224aa830206e900680682c23fd893a22e955a0c68ab20b48ace2b487c64bb8e8221c887e2c693064b48f1241f8e9e091823e16f8ec9064c6da064405f2fa805d065e15252b819506bcb6677182ce0ce41972999ee5064c16223d417f0b3817e68340b34b481a602ca416659418b905990505fdf42641414706588e904acb660b3833a7f6410b73d9b221d89a9503fd83a6c184de6a440bf0c786e101cc8421e9831a) (packedGroup 6 0x682406377484aa018929e45e80d260f8ebe613417702580fa8729dd20c681ca00987ea05d93224a782ce55a99ed05dc09603ea1ca072802602e88763aa9ca280c8eda0788c027e3a1d22cb8e8a7a19e9a30e8cf23ac9d9a34f8176127412334f917604881773af8ec27039d4213798b5025c0fa8729dd20c680261fa88768c180ba0eea25a48e9d8a261a04a2de82e62ec9f8e8748c3a0789e861dc855e7a69e1a0258cee05393664a7830205d8a1e0b383ae4f49a0e269826905dcdde070917a05d99b1053df7280c402703e8c1602e88761fc8b7e009820687281ca582a1ce8ed9f1a0c68baa2eb9f8e8749cfa1759e9a174814e0d3836671c81f225084524918dfa6b1417732f99e5053ce768ed8b7e05d96e60df83160c381fa1cb911a1149246292936605382328f5417739d923a78680964d9814e08d81761cb845209082722ef92ed090ce6675142374d98e76261848e08c92ee2818ebe09e423382b8cbe7518ebe1f4414f39d9dca472814e46e42070e7802e08d411331a872d009cb7e02e88763aa9ca280c88a63b6a3b62eb9f8e8748b563a296c607c826e0df80260058eb2764811107cce5271c416f07288a5053c89213b40fb03e94f1051e2ea4ee40fb02e88763aa80227b4820658083968348a5a09193b631289ae1fc877a1dd877203e816e09040fb80c82060e58eaa25c8b3a3b68c1e0538eaa7b480ba08196021fc81e221da0d21dc87760e58a5a26b897231293b680c8b5675882468fa8e8a2d38b3a2cb8eda2888cf207c9f9603e8146414420780c8e863a28e822d38b2e3aa8eda7b48876008a30602e820615386e63738dc21ff8b0a22982e655384661fa81b6095815e0a386ea0c68282361a0660b492aa08c930d0b4d3620eb92950a9c7921e587727e39f39081ceaa7b480ba7f1a0323a082061be93b609793625229a2250e425f09792a9081c0ba7b482a61faa0323a0841a081943a4c7936268894890a9c8760a6c0064c78866518425f4bd81be4b7402300d8022004802e09742074c9936e081937d051c3ba0a682d903eceaa21d95b603e8146097429b23589610a4c0fe13684d6611428f10995f681d427710288a5091c8a23b5424321d90520ee8b728b780f62be41b71b981b505bc16e34f4207224800106fc892120a38102ec2060d081be1fb87e61f78876392882a153855e02e9321081d31e06fc1be1bd87ee0d187e61f7834221d88a60918e4a101882a153855e4d980bb2db8a8e2ff88768c186f63aa82763b6a0327e88dda02e827e7dc41bf0e083c21fb83461f987de0d0887609094f24a7a3fe39282ca20a89261538bfa219a1a241b82062da8f3a06c94c64799d9206f824d090c8768c186f63aa8eda80c8b2e3a28e862a38b0a153855e3ac8c9e116824209fcbfe8ff96668be8ae909eda126ce83a664342778759e3a021424b85b880903dc0f623b807e09240f706780f6336824909cd37a349944d06dc0721539f2a7fc877a1dd87727ce8afe18586122dc81b509ad42a224947d098c912306896d097e3065f1416f2dc87e601c80fa318826a36d80fa7ab816d092c612189855e36841e70b981e609241770098175095c072230424f4729d5a46e424b31b88c5078c0721c84147367a02e05140f7111862503ac3fe0c483f25978bda3b683be7bb8e8a7d283920e3960286a81e21fb8c2e85293b62788c6632380f603a9e6209286fa414424b06e8201091c876090c866001423f2cb8e867a8423715683ed088d26a221925d080c64a001417f1b3817d04ecbfa080409b04e8099087c8fa02540ab17580a9085cbfe200421301c8c81082c00a21b41f72ee898d077c0721eb41bb01c888106dc9f233e41af01ca2c1069c07218041931c58711062c2a68f7417f1b79229058c86a001412b002931d038c9ee273407301c80df00294f101cc7ea01c40b36959cce2b49ce1028c5ae6ac4073002931e21f8a1202c887200294a201c80a23a7838621f8bfa21c800a210a2463ce91e60379362752a06e50e80e252240df10080dd038d8528818dba29594e101cc87200294a2028800a01c94d1037e40a34e948a06c81de078943a14e94e21b088ca2218dbe19e8fd901cc00a44c913a3a7889a01c831a037943a752818a4d840df05f878a05840732268e9e0e1800a2109dc63ce8fd201c943a75288ca038936101cc87e00280721f986b24d84073002913205f83023048e9e0e18842771812a8d08f42031888a40d948a2b68e8e22e9eee2ec807253080de1f693b501cca9201c8cc625a418b86d9f4a0ba417f29082e60f5416f2dc88d9058cc0688f40e39029489028c87e284889a02880b30029295028c00a028920102ac13e3a840a32fe887200280a234ea40a06c94a25228e9e2148f3a3d18fd23c688ca090943a29981f653840a321c800a4d88a8652888560f4943a3ce91e681b925a522a206538405f3638189002c0aa02ca3f6293805e1fb9f0e21080a200280e205b803e7e1a3fe0c68bf6)) (q (packedGroup 6 0x887e27c680ba15e97e21ca40a72289dd20c6800a00888d239d8e56029885a02ec57a17683c5029d44a2198e666ce406b0298026010800a12e80222fe806a1f5920652a838621680ba0349fce0b082ce0c69eea5569e9278180c267e8ae902ec7e24a7406b0098bfa0298042002802202e80d6047838621681da0349fce0b082ce0c68b6e2ff9eea8299e9201a8796030821e2ba852a2519b8d047c02202994a9035c0a648140bb12e87f210480ba52a885a00286de6bd40bb104800a476885a5828e767729b39029c04223480ba12e800a2298412075962200980222fe80a64d2838621680d604780d27f382c2313800a2db8bfe7baa0a67a4806a22b87960f580c200c8249047c00a229841248940d75889189029c0262fe804223480ba12e800a229841207596220e080d6216811e048926a7bd910e44480d202983d67f3831a39aa3d9048c85a222a06e72a8f563cf8fd6608884608b821a11898920b699cd047c8d247280d6009885a01084ba00288a610481d6222a06e0488f560c68f3e3f59fda21182c22e240d7008804223480ba12e800a2298412075802603581c20c68b6e7baa0a622b91160f5846639a827e06240d700288a6104927102ec0ba010802600887ea588800a035885a047817272a816605d831905cc7ea047885a0e18bfa588800a30584ba05c81760c68aba2db9eea8299cfa08880d27f382c27a487968cb894a251852905dd2267bd80a505cd182221917d047c85a1fa800a12e811e72a81660c6a34205f8121059c00a5df8c1612e8b6e7baa0a673e9c2e132989225283b9048e342456411f223888a50340ff00288a5035d62230584ba03e831a2ae8b6e73e934a0e080d603f946e0f28f5a7d4927250593ce2c387bd03fd1c606f91ad035c0d651b40fb51b934a035811e49c40d7224941502ec4ba01080ba1fc4027010802200988a21b99322774831a00296224c191764b792aa2238b4a48387ea1f892ee395a1864bd4027009932102ec00a10488a5009c04200284ba008962200988a610481d61f593064bd90c6430917648392aa0f580d21b781962228c6211998864c4951a0b1a32d009c04212e802200987d603592f64b79176120888602e40d70089305009c00a30584ba24887f22dfa1ce2ea9cfa00993064bb92f64b7884e7ef4043008804222580bf02f931d010c0224c780421f587e2035404353c931e008804201c80bf001885a5284043010931e00880965228006480889a00f9eee3a18e823b68dca8fc82e60088e5612e87f26f694a2518913253887ba0f586de2999362727a3760c780be82a81ee1a7846a0618a2618640f73b098b5010c02201087d61f8931e035c92248194a60e19466048929902ec6c6706905e37995ae7179cc619a99c9010c02201084ba53c943a522848202e91aa70640bb522943a22194a102bc006025c866511406303f829260c84e26aa40431b286de46d40271b286de458402301880261b980fa082802221d8026153882a1b980fa02e809603d87d65d387ca1f086a606ca2a602b831a4a78b6603580420b3933e0cf9d7a80240f7025802221d8026153882a1b980ba1fc81b61dc831a184815e039c0e64a740af3058aba2db9eea28b80ad039d3660eb9321025c876009854e874a1ce03e40230098876153a1d21b9a30603e80ba5888eaa149a3f27e4a1ce80c8eda00887f20b98e8637087fe095828e553402700980fa101887605b802603e840675883262cca3be02e960221d80961be8c3230e9f8e87482ba17681722a0811a0139849025c02603e84068724027009806321d80fa1be80e5009c0fa02e80267e493be009806202580f605980fa7e49365059c0fa0e09f921f5946a048cbfa219842903dc02603e9f92481409700980fa7e49321018c0fa00987e27e4929d010c31a0bda0b1009c04203e802610480ba1fc80f60c680960f78061025c02603e841202e87f203d831a01080964c8812203482ce0cd8f2e76a8cba05d9365048c0fa104929d025d15e025917903dc8a203e8c1621d8b6e2ff9eea82982a603080f62ba839e2b040c32758879025c2ce2d9918e0e0833e3ca91e60934043072802680c8e8a2cb88763aa80223b680fa10480ba1fc88a20489666010919e02580c20c68bfe0929fee08540c34c983020e0832a4e84097484922a48b83ce48d404380c8b2e1fc8eaa3b68e8a04896663a18b4e2d581e20089fc68c180967e28a820468d3e03090521dc8462010819e43b819207e816644841fb42781be42541cb02e92be00988a202e8eaa7f1825d048ceb2376882a357882d025e30630a97622eb8bb67e3a1d230287723ac8a3e48e85de41440634af93664f4929d009c0fa02e887600987ea87281ca774831a02580621dd879a8949f8e20aa04a7288c3615685d6176a17204893664a781c378481773af83b1048c11a04840971dc85d220a406302580fa8729dd20c681ca00987ea02e887605d8de638e9d8e018929e0b3982a67a84de) (packedGroup 6 0x3bd322105800a0088a1221aa2e1010c7ee01092be1fa80ee8ff8e760c680228a38dae0028042284937a2178e663639d3503bc0424ed406331ca2a9010c0420088dae8a38061010c042018c06203b40430408062010840a0088a128fd8286048410301880421bc84ba1028022284810201e87ea87f8f6663a410300884ba1fa846d03cc0f26ff859272440f317185a26e940ef00882024c740c334994c1018c896010c27600294f200780421fa80220fda1e612ea1fe09d8186006803e3b69eee3578b2e7dc80860c6818a0088a121108e661b59bcd010c27600287ea53c803e0088a1209d840a1fa87e20108062062844200294f20ab818603c84ba3b69eee0238e864148366681a3720c682d64c7406310287ea09d8042008800a06184ba775879e1128d9a82481c9010c01e12e8062040900a03b827606181820638fb600887ea1f8800a0068a1206e818a792844206f881601080c21a99439018c40a1fa827606184ba3ed80221f8800a01880f3007801a12e9f5e34f8b820408a927f882a203c81c222a83762b1830e50c8d0234c8cce08a8106072deee53c41c70719bea3569cb5071c1c616a85c673441c76ff85ba6f141c37ae84a234f890e27c89e655d404301095f61ab41bf00783660d441b7301a1e62bf419f84a9ab60f89d61064dbae170994d048c12229c418706180720028192339819e53c81a3007801a692814d067c89a0618192047802201c848a28488960998197008a0fe00480726928575064c172064889a061802201c9e8e00281960d094f25e08af9065c072002802211294f280ca0920754193226818601c800a00889ea1e78c6a05c94f2248803e80c9d8e7558b2e064883e145952e225851a2c5829648041930208bb60e680a60be4187061818b01c800a518418700294f2061800a225811e0088a12226864e32a8172225811e0088a1264186321458816152874a6c7418705c818676380722488896047889a0088a1218c8816283820d061c0720028922522417f0088a12225889a18c4177226862905cc02206e411f0088dad00ec89a00cc022047401b006800a44c401b325842e00e801a31c843a43f817200c88a2774847a39e873d05cc02228490fe016c86200140330088a12323843610b801a00c8c7285687320168db105acc622e541072eca12d010c7ee12940371709ba5007c01e22b8c8a3248c9a00d8c7e31b8022369905a0028b6e8ff8bfe86095a685b8041007c01e0088a123638c8a31b8da67fe82e622b8c7e05a8a8a041841634b81ce447416b7fe95a64488022284800a8e690a205a8ebe65f401f0079ffa3228c6e448802236995a5016e20a066401f31b89923228da27fe800a3248e6e0b9801e22d88b200d802228490de74d805a15c9c9a161859e738999a89581a1016cc6e2648c8a3689ffa326805a0799571016c0222649ffa0028c6e007a39a016804105bc2b66e687525c2405b016847d03ec0fa8b840432848c8a00d8622646804215c41676ed9bce1d49a1d056c9e6791413b71284c262a413317aa0f5048c12217185c2641412363985ce6ab411f284889638540ff3be873103ec40e161863d03adcca6948ad273640d703585aa1719b09035da9216e9aad033c6821c040cb63b98f616a98e5030c6be6ef9b961959b7d02ed91a7b0873102bddd61ea40a77a38551021cc068be406b90792fa12b40431a186822d4400f00391a1009cc067994023009806a0d0a3fe008804222687e602b931d010c02601a83428ff87ee0d187e61f784ba1be802201080a602e94f27d2a05234e803e2a3a0062a781c60c78eda7bba1b637880863a183e502ed4a252287064d840a7009806a0d0a3fe4c7406b009806a1be809710580fd01ad4f201a807200880bd01ac9224c7806a1fc80ea009406b008948a00f9eee51894a24d88e821ee402701a80260d09eea1fb87e61f7809600880a6523402700993be0098096234937d025c06a02e83427ba87ee0d187e61ec8096002802239280a652a884a1c29ce62229dd2101936502ec0264ef806a00996224c980c2032833202e809601a800a009888a4f4831a77488a2048919d032c02603087ea48f40c301a87b200280261fc841205b40bb00880264e2409702580ba1f792f502ec06a02583421fb83461f987de00280223929306774840686192a9029cb6e2ffa0062a38aba0028c16588803e7bb8eda08f82f28e38bde76b81f62709f72271845a83b409700992bd01ac026008857e4c7806a1f993b501ac0424ed87de0d1948a0b280960c1912e44d92025289bda0e18bfa3a79fda7679fce3ce8f422c18b0203380ca3f482aa3f1813a2049e0e1d98132398a0c1010d2961fb93b5009c026010806a2289dd20c68bee1b9800a00880a61fa87d602e962252a83862169206056929d02ecbee03e838621680ba056885a0889b2502ed15a0ec9189029c042009806a029802222894aa2169dd20c6800a02e82f6321929d02ec8a27748e76216800a)))) (q (q (q (packedGroup 6 0x88096228809e044800a03e80da35d98e903ec07a02b80220d082ba0c68096228809e03280167a28202044800a07e89fa3738aa22dea04a2eca1d27bb8b4e25b82421dc8d8e5c4916a07640db01e80ae00883420328096228809e1bc8a8a05a8302044800a02588a20b940cb02588a208e4097008807a02b83420ae80167a28202044800a0748016025407b0058112002807a025a05502ae402008407b044802200288a20279dd20d080aa188839e1a18b2e3a28c3a3ac8a8a07e40170448016036807a03e802a03240fb00580da01e80ab044802200288a202aa045032e20a00580da01e8112008800a02e402b7629f1a008800a063806601d80ca1fd834200a407b01e8205005dd8a3008112008800a03ea05616380ae3c983422828d9a07c9f861dc801503ecc02044802200288a20279dd230c9ca209583422cb86227bb821e36640db0418a963008112008800a03e88a202a9ca28119f1a7629dd20d0811a008800a080833603d87720f180d903ec1063198c623008112008800a07381e2728834a03e41e302b83420088a967c69d8a04682fa08089da29e800a309812624683b5073c1062a58c667629f1a04480220028c1e1ce834a2298eaa309830e043834200a80c9041cc0204480220029e4630d8b222cb88a280c9eee2f681063bf8cea0978739044c022002811e7c68c0276283be0c783a210588a207388d23368cde49da2220d083ba0449e462cba0327bb8bd227f82da1cda2f60774113008811204789e61e1802a3af852a07898810e8c11e0088c020028c327288c362cb89e60e88cde3b788a609580690efccd6073c022018833e07343b725b83af00a80f50e9df1a900409b0269e710e8deb60cf8ea63b4439f80c80220958edd0a1c28690040db0368cc22dda33d04bc11e9008959012c8a22c88baa04b8c2a2258006586859201280aa53c4393228889a024405b008805a0d1438f1a19ed50e1dcb21709bc1085d90e639874e63c420700882161f98205064cc5a064859e16499290cec75a38a9c650cbda5a1609a410c9ccd68798e4679c83390b3c2ce28142e763a80210b3daa21708ba109ddae26cb85926a94267267826616885c66e8426772385926fe40570158275020ccde020820508ec23a30e425300880ee900409f3b78eda2cb809d00dc25200d859e0994097008809690042a77259d321649c090a8d99674c85c2702427763098be16498c5099c592648421b900812103cc0f23b340af0088b6e2ff830a1f980ad080c0221e5834e0c28341044c32e7f5403700d9945005c2020838016044421360d859260c40af02b80a507cc32600841c309d8021068c7ca07c4197046886a06582ce498419747d982d03dc6463af80f5032c19606880ca61541a316c85ba6164197623986216a989d032c5c6620406f01b80ca16d8ca101bc0ca6bd85c26a440130a887de086889a06580720b9851e0e182a601b80123398e466928212068883e07082661a78de9099c296099414f062800a053419706583870c78b8d099cb164814197099881a065426701c82e622682650bfc51a0bf4383050a40109fc81e09f437f2b88e75059c1660ddc376691874e69643771d2877d042c10a5589a110dcdc263879c1d0dbd61e574874a58d42d301c88160b443636e49a161d49b810d7d61e58b85ae55743570609eed079c1e6008435317b9ce21699969050c57e050419b15f8199013c57e013434f15f9e090d2c57e1c7433f15f9e4d0cec57e79d406315f80610cdc57e88940cf15f80cd02bc57e02b40a715f80a502ec57e02e40230088a11038c57e038410f15f810d0cbc57e62b412715f81250cac57e4ce409b15f80990c9c57e329431f15f83f50c5c57e8c0431315fa0290c3c57e30f430b15f8b850c1c57e0d2430315f8a150bfc57e11241ab15f81a90bec57e1c941a715f81a50bbc57e88542eb15fa1810b9c57e122415715f81550b6c57e15042d315f841d054c57e05442cb15f85690b1c57e73c42bb15fa4250abc57e7d842ab15f9f5d0a9c57e83f42a315f87a10a4c57e89e428f15f9e8d0a0c57e28a427f15f8d7909ec57e853427715f9eb109bc57e5f4426b15f9dc1097c57e5fe425715fa211093c57e594424b15f952d091c57e827424315f964d08dc57e87f423315f961508bc57e7a0422315f9ec9087c57e775421b15f9ded085c57e11f420f15f8471081c57e11d420315f846d07ec57e1c041f715f8dad070c57e15c414380a81ae14f8c06050419b049819a070813e20d41ef01281ee161858259d41ef5ce859259a41e71f983420d1857e2e18059078c6da46740db4519232036926d013cd3e76284a100ac04e00a41d30c680b307480b216d85ba076d98a6668ad263741d72818ba21679ade67c8ad26bb40b302c85ce5bf41d35bb866e16f9a6a7448ad274d414f4c782ca4a6401f007814d073c01e87d41c30079e4906fc01e07441bb0078975060c01e7dc410306d834103bc41600880ee8638dad) (packedGroup 6 0x39d816d02dc0720108186876a22102cc01e01c803e2259eee05c8b2e3a181a20af8bb60e680b2010828a79ba1e625640b3007807200f889a2258c1e0e08e1502bc01e010812d028c32e68c408b047808a0d040977c1817101ec0727e08325007c022225801e4f6811e01e813e54989d227d89f2059827e5ff80a202580022bc4097007811e01e89d227d93da04f827e05980a27e08bde01c908a0628096226836d028c11e27489f65ff89f201c908a7cb80b2025c1820c4407b0078072062889a01e826a025853e0598e7604e8b3e0288215025c01e01c807a09a889a0d7801e0478c062ae807a02d93da35a800a27281560009f2e2cb81c901ec89a00780b601e87ee1f783420b480ba02b809502ec01e0478072004808a8d440b7207817102bc36e062409735a811e30197ea0258aba22693da062800a2728af22cc8b5e0fa931e4d8a1a24a6409701c801a00f835501ec07a00293b501ec17201e801d023c18a1109a9206284421b49206010814e67a407b205807208d8d6a062800a88c805e044808e01f401f05c807a007801205d407b007801201c9a4a39d881e04f8132226800201e89a29008b1e2398b2e152a032053407b01c8186301807a08f9eed01ec0420538549007c81601e801e052824a05d889a025825a1d740970628312042401f01e817601e881606280ae04f801e207881a01c807608881ae0c4804211782f63018aee22680960a789662f59db9025c52e045401f22680b601e862a206881e01e809635d8072006800a04f822206b94f2307801e0388ced02dc07a20580b306280af226810901ec02201c812602b80b2092807902cc02201c9d46061813a022827901ec89a225807200882fe02c81a601e40b302b8072008828e0d08afe301818502bc89a225807200882fe207881a0c581360d0807a025824a0a5829e14589662c980a5025c00a01f407b008800a178807a2c5824a01fdd8e53c407b0029201017ccd601e403700d801651a4037008886200d9dd202580367748e760028036017811e3008c362759f1a7748359017c00a00d80220488036774805602b834201f805d02bc036181407f002801603b9d8a7c6811a0eb405f0058251015c11e2798c0230d4037008807e0c28412101805e00580ee0029eea02c80ae047831e0cf807a76280b6275819202481b637e845e0bc803607f8a321ad8cae21a805619691bd02bc07e2db8bfe008830a002801603b88a202b40b301f841200580ee00882da036a40102bc0ba86ca055025c05e025802101fc05e008807e025c342083407f228801603b8022002807e02ea05600aa40101fc05e008800a047807e279807a024407f008800a01f833a0d0804d01fc02201ecd6a7ad405f008807a0c2805e0d08315017c01601e8cde00880ee01f8096900805d025c01601e8ce63378cd2008828e0c28c663189fca3749d4607a831901fc07a008830a01f83420cd407f008807a0c2831a0028ce6337828e22880b101ec07a0478cd649d9f1a02ba22101ec07a3338cca565807e1018412025815e032c31a00580e5025c0f201fc00a01e801603b80220868c0203a407b319801600880ee06ea402318807e0328dd20658412762810e0b69e6e338800a01e88a2071407b0088e2e37e8e122979cd601e9d3e6a09c0a62c8d2224b80961d586ee4dd41bb06580f300280f101fc1960028cee01f80f3228a05501fc01603b8022002807e90080ba76d89da0998e2a03c4197318801603b80221818cee065a40227b89da30d4197008800a203800a188a05600580220e38dfa38482a103addd2812890102bc00a335811e3318cda30092767c680ea2288c3600880ae2288cda33582f60b3831903ac11e7c6801603b800a1f79d8a00882f60c680ea1cf87c28cb93bd03ac27206580ea1b6916506ac24606e418f7aa882679c41532f68bc22f38bb62088151009c2f2009853d059c8160b1411305981120d884ce06341130dd84da12f81a9041c10604441c30b5831906ada3670a8752714418f7019a2a1d49bd5060c0420bd416b0109e6d04ec18a3998319029cc06029412714782a9044c7627fd410716b85821d898d1000c79a69281c2000802222688960048629000c1061e69e6e00082da00840031e6810601da35a79b9a4a0708e762b98aba7e88f860b0802208c81aa22688960c8817205781c2062800a2108e5e18c932a20789661d79db23a59f86000931e52283aa3d08fc61da87b60dc8e366b041071e68e762b99fa23e19a4a0df801a0d982de0b88172070811200888960414113002818601087ee0e282628cc410701087e21fb8312049824615884b21a940fb3588eb5036de6e1fd40cb7629fca29e9eea82240af27981f5027c38665740477639eee3578181003c00e01191f2034928101ec2a601e85a21719bad011c00e2f18045025c5c6025867e04e84de1319875025c5c6164843e03c84de61f407b16682a5005c022005807a02b834202588a202780ca3838286)) (q (packedGroup 5 0x29800e00880ea087800a02080aa022805a02540ab008800a0ba831a0a080e1029c00e00880ea087a10202982ea0ae834e0c68ba203185ce3af9b79029c05a02280ea84080a6008809202f80ce27e892a1d740a703a800e008821e029805a1dc8035029c0da2828c020298089003c5e200880ea0cd87ea00880ea0ca8ce60cd8d7e1dc8096022800e02a9d8a04680f1016c77202340473aa8045010c0424c74003000805903dc0020ce40f300080f501bc00201b40eb00081e5039c00207b40e300081d5037c00206640db00081f1031c00228140bf000892502ec00281540b7000941902cc00289840af000a119029c0027e340a30008835027c00220c40970008829024c002229408f0008299022c00202f4087000827501ec00202489e61ce407758a8592587406b000806901cc1520634043000816100fc00288b800202785aa16d991d00ec00250681ee0bb4033000801602f400f00383a6008400f008a4020059d8a00340270008741007c002048401b1fa87e21cb401300080fd001c002001400b63a8003037889600080220048072006802601c889600080220048186007800a05ca0322cb80a604e402701c800200881863ed81720d0a0322cb80a5006c236022826d002c5ee0d4858a1554003226801e008889618c811e226800201c812a006800a0cc809600ca22227989f627491ea453819e05c400b047800a210801a00e89f227d80260c683b24d8402706280020028af22d78179006c896008889a000803e002929a1fb808e4ed400322680a2008808601c800a225811e02b803201d81ae27c801a26882f200987ee1f8836a000807a4ed814650c401b028811e00c89e6057889600682c2021803e0a781b2010800a210931e4d8929a0ea8f5280240af028811e22580220078e160ac8bda2f0807205a8141006c89a00680330078031006c02201c801a01d889a06f81a9028c01e05f4087021836600e815e031803e062800a21080ad00ec01e00e4087225801e008889a028889a008801e18c889a008801e38580720218e7630180c600f818a002884205789f285180af4a69fba4c740872258022021803e04e80b2053837a2bd80ad02cc896008801e06282b60478c0647a810614240a30478631021c89a0078022225878100fc02222580b20078072006818a002803e05c9eee2cb8e8602d811e011a1e64c78086070813a02840b701c803e7bb8e862cb892222580b2307801e062895a02d82da0c396c6) (packedGroup 4 0x108021000c002228800e00280223058036001813e9008312268802a0568b2201c805e0774007005800210180361f98412228800a00880ba047804e02c8e2a00f89d682980520c640030019dd20c680361fa80160038022000805200896ce0b28209000c006774831a00d87ea00580020038022159809208ba12a0144007000800e008808a1588092093807d000c002003800a008806e00781fa0c1831e01787e60d187de00b872e02b4003002801a008800e00080065498011006c0361f9802207e8091004c1fa035400f00e808a0168022002800e047803200e80560b6831e0228026025801a01289e6021800601d89f227d80620bb80de480801201981fa084822601aa03276380460a486924ed822a03099ad01ad3b60349299015c00a01a802100ec032002800e008805601a4033002800e04780220c788a20e480e602d803a022803203e8406026403b008800a0e4800e22882da04789f6057807a0c780960068082028803a87783961fd80c9020c0b60398bda0ab80f5004c11e1f98101003c00a0048021002c0ea008821e00382ea00284120c68016101805348193224d980524a7400f022800e00287ea1dca1de027805b3aa94f1003c036023400b))) (packedGroup 0 0x6000801603b40030008007)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h62 h64 h78 h92 h95 h96 h120 h124 h126
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 28 0 [29,24,20] (by decide)
  have Xac:=zu 19 1 [18,27,3] (by decide)
  have Xad:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xaf:=zu 21 1 [17,29,5] (by decide)
  have Xag:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xah:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xaj:=zu 17 0 [19,21,25] (by decide)
  have Xak:=zs 29 (by decide)
  have Xam:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xan:=zu 35 1 [34,39,51] (by decide)
  have Xao:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xap:=zu 22 0 [23,18,6] (by decide)
  have Xaq:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xar:=zu 25 0 [24,29,9] (by decide)
  have Xat:=zu 18 0 [19,22,26] (by decide)
  have Xau:=zl 29 1 [28,25,21,13,61] (by decide)
  have Xaw:=zu 21 0 [20,23,17] (by decide)
  have Xay:=zu 22 1 [23,20,6] (by decide)
  have Xaz:=zu 39 1 [38,35,47] (by decide)
  have XaA:=zu 25 1 [24,17,57] (by decide)
  have XaC:=zu 19 0 [18,17,3] (by decide)
  have XaD:=zl 33 0 [32,35,37,49,1] (by decide)
  have XaF:=zu 21 0 [17,29,5] (by decide)
  have XaG:=zu 37 1 [36,39,53] (by decide)
  have XaI:=zu 26 1 [27,24,18] (by decide)
  have XaK:=zl 28 0 [29,24,20,12,60] (by decide)
  have XaM:=zu 19 1 [17,23,3] (by decide)
  have XaP:=zl 21 1 [20,23,17,29,5] (by decide)
  have XaQ:=zs 38 (by decide)
  have XaR:=zl 24 0 [25,26,28,16,56] (by decide)
  have XaT:=zl 17 0 [16,21,25,1,49] (by decide)
  have XaU:=zu 29 0 [28,21,13] (by decide)
  have XaW:=zu 20 1 [21,22,4] (by decide)
  have XaX:=zu 35 1 [39,43,51] (by decide)
  have XaY:=zu 22 0 [23,6,54] (by decide)
  have XaZ:=zu 39 0 [38,37,35] (by decide)
  have Xba:=zu 25 0 [24,9,57] (by decide)
  have Xbc:=zu 18 1 [19,22,26] (by decide)
  have Xbd:=zu 30 0 [26,22,14] (by decide)
  have Xbf:=zu 21 0 [20,17,29] (by decide)
  have Xbg:=zs 37 (by decide)
  have Xbh:=zu 22 1 [23,6,54] (by decide)
  have Xbi:=zu 39 1 [37,35,7] (by decide)
  have Xbj:=zu 25 1 [27,17,9] (by decide)
  have Xbl:=zu 19 0 [18,3,51] (by decide)
  have Xbm:=zu 33 1 [35,37,49] (by decide)
  have Xbo:=zu 21 1 [20,23,17] (by decide)
  have Xbp:=zu 37 1 [36,53,5] (by decide)
  have Xbq:=zu 23 0 [21,19,7] (by decide)
  have Xbr:=zu 41 0 [33,57,9] (by decide)
  have Xbs:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xbv:=zu 19 1 [17,3,51] (by decide)
  have Xbw:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xbx:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xby:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xbz:=zu 24 1 [25,28,8] (by decide)
  have XbB:=zu 17 1 [21,25,1] (by decide)
  have XbC:=zu 29 0 [25,21,61] (by decide)
  have XbE:=zu 20 1 [22,28,4] (by decide)
  have XbF:=zl 35 1 [34,33,39,43,51] (by decide)
  have XbG:=zu 22 0 [20,30,6] (by decide)
  have XbH:=zu 39 0 [38,35,7] (by decide)
  have XbI:=zu 25 0 [17,9,57] (by decide)
  have XbK:=zu 18 1 [22,2,50] (by decide)
  have XbL:=zu 31 1 [27,23,15] (by decide)
  have XbM:=zs 49 (by decide)
  have XbN:=zu 21 0 [20,29,53] (by decide)
  have XbO:=zu 37 0 [39,53,5] (by decide)
  have XbP:=zu 22 1 [18,6,54] (by decide)
  have XbQ:=zl 39 1 [38,37,35,55,7] (by decide)
  have XbR:=zu 25 1 [29,17,57] (by decide)
  have XbS:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XbT:=zu 19 0 [23,3,51] (by decide)
  have XbU:=zu 33 1 [37,41,49] (by decide)
  have XbW:=zu 21 1 [20,17,5] (by decide)
  have XbX:=zu 37 1 [39,45,5] (by decide)
  have XbY:=zl 23 0 [22,21,19,31,7] (by decide)
  have XbZ:=zu 41 1 [43,57,9] (by decide)
  have Xca:=zu 27 1 [26,31,11] (by decide)
  have Xcb:=zs 45 (by decide)
  have Xcc:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xcd:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xce:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xcf:=zu 35 0 [39,51,3] (by decide)
  have Xcg:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xch:=zu 22 0 [23,20,30] (by decide)
  have Xci:=zu 38 1 [36,54,6] (by decide)
  have Xcj:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xcl:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xcm:=zu 29 1 [28,31,25] (by decide)
  have Xco:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xcp:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xcq:=zu 22 0 [18,30,54] (by decide)
  have Xcr:=zu 25 1 [24,27,17] (by decide)
  have Xct:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xcw:=zu 21 0 [23,17,53] (by decide)
  have Xcx:=zl 37 0 [36,39,33,53,5] (by decide)
  have Xcy:=zl 22 1 [23,18,30,6,54] (by decide)
  have XcA:=zs 26 (by decide)
  have XcC:=zu 19 1 [18,17,51] (by decide)
  have XcD:=zl 33 1 [32,35,37,41,49] (by decide)
  have XcE:=zs 50 (by decide)
  have XcF:=zu 21 1 [20,5,53] (by decide)
  have XcG:=zu 37 1 [33,53,5] (by decide)
  have XcH:=zu 23 1 [22,31,7] (by decide)
  have XcI:=zl 41 1 [40,43,45,33,9] (by decide)
  have XcJ:=zl 27 1 [26,25,19,11,59] (by decide)
  have XcL:=zu 28 0 [30,24,20] (by decide)
  have XcN:=zu 19 1 [18,27,51] (by decide)
  have XcQ:=zu 21 1 [17,29,53] (by decide)
  have XcR:=zl 37 1 [36,39,45,53,5] (by decide)
  have XcS:=zs 24 (by decide)
  have XcU:=zl 17 0 [16,19,21,25,1] (by decide)
  have XcV:=zu 29 0 [28,25,21] (by decide)
  have XcX:=zl 20 0 [21,22,16,4,52] (by decide)
  have XcY:=zu 35 1 [33,39,51] (by decide)
  have XcZ:=zs 52 (by decide)
  have Xda:=zu 22 0 [23,18,54] (by decide)
  have Xdb:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xdc:=zu 25 0 [24,29,57] (by decide)
  have Xde:=zl 18 0 [19,16,22,26,50] (by decide)
  have Xdf:=zu 30 0 [28,26,22] (by decide)
  have Xdh:=zu 21 0 [20,23,29] (by decide)
  have Xdj:=zu 22 1 [23,20,54] (by decide)
  have Xdk:=zu 39 1 [38,35,7] (by decide)
  have Xdl:=zu 25 1 [27,29,17] (by decide)
  have Xdm:=zl 43 1 [41,47,35,59,11] (by decide)
  have Xdn:=zu 19 0 [18,17,51] (by decide)
  have Xdo:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xdq:=zu 21 0 [17,29,53] (by decide)
  have Xdr:=zu 37 1 [36,39,5] (by decide)
  have Xds:=zu 23 0 [22,19,7] (by decide)
  have Xdu:=zu 26 1 [27,24,10] (by decide)
  have Xdw:=zu 28 1 [29,24,20] (by decide)
  have Xdy:=zu 19 1 [17,23,51] (by decide)
  have XdB:=zl 21 1 [20,23,17,29,53] (by decide)
  have XdC:=zu 38 0 [39,54,6] (by decide)
  have XdD:=zl 24 0 [25,26,16,8,56] (by decide)
  have XdF:=zu 17 1 [19,21,25] (by decide)
  have XdG:=zu 29 0 [28,21,61] (by decide)
  have XdI:=zu 20 1 [21,22,52] (by decide)
  have XdJ:=zu 35 1 [39,43,3] (by decide)
  have XdK:=zu 22 0 [20,18,30] (by decide)
  have XdL:=zu 25 0 [29,17,9] (by decide)
  have XdN:=zu 18 1 [19,22,50] (by decide)
  have XdO:=zu 31 1 [29,27,23] (by decide)
  have XdQ:=zu 21 0 [20,17,5] (by decide)
  have XdR:=zu 37 0 [36,33,53] (by decide)
  have XdS:=zu 22 1 [20,18,6] (by decide)
  have XdT:=zu 39 1 [37,47,7] (by decide)
  have XdU:=zu 25 1 [27,17,57] (by decide)
  have XdV:=zu 19 0 [17,23,3] (by decide)
  have XdW:=zu 33 1 [35,37,1] (by decide)
  have XdY:=zu 21 1 [20,23,5] (by decide)
  have XdZ:=zu 37 1 [39,33,53] (by decide)
  have Xea:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xeb:=zu 27 1 [26,25,31] (by decide)
  have Xed:=zu 28 1 [24,20,60] (by decide)
  have Xee:=zu 47 1 [43,39,15] (by decide)
  have Xef:=zu 19 1 [23,27,3] (by decide)
  have Xeg:=zu 35 0 [33,39,51] (by decide)
  have Xeh:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xei:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xej:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xel:=zu 17 1 [21,25,49] (by decide)
  have Xem:=zu 29 0 [25,13,61] (by decide)
  have Xeo:=zu 20 1 [22,28,52] (by decide)
  have Xep:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xeq:=zu 22 0 [20,30,54] (by decide)
  have Xer:=zl 25 0 [24,27,29,17,9] (by decide)
  have Xet:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xeu:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xew:=zu 21 0 [20,5,53] (by decide)
  have Xex:=zu 37 0 [33,53,5] (by decide)
  have Xey:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xez:=zl 39 1 [38,37,47,55,7] (by decide)
  have XeA:=zu 25 1 [29,9,57] (by decide)
  have XeC:=zu 19 1 [18,17,23] (by decide)
  have XeD:=zu 33 1 [37,41,1] (by decide)
  have XeF:=zu 21 1 [20,17,53] (by decide)
  have XeG:=zu 37 1 [39,53,5] (by decide)
  have XeH:=zu 23 1 [22,21,31] (by decide)
  have XeI:=zu 41 1 [45,57,9] (by decide)
  have XeJ:=zu 27 1 [25,31,19] (by decide)
  have XeM:=zl 28 1 [29,30,20,12,60] (by decide)
  have XeN:=zl 47 1 [46,45,39,63,15] (by decide)
  have XeO:=zs 20 (by decide)
  have XeP:=zl 35 0 [34,33,39,43,51] (by decide)
  have XeQ:=zl 51 1 [50,49,55,35,19] (by decide)
  have XeR:=zu 22 0 [23,20,6] (by decide)
  have XeS:=zu 38 1 [34,54,6] (by decide)
  have XeT:=zl 24 1 [26,28,16,8,56] (by decide)
  have XeV:=zl 17 1 [16,19,21,1,49] (by decide)
  have XeW:=zu 29 1 [28,31,21] (by decide)
  have XeY:=zl 20 1 [21,16,28,4,52] (by decide)
  have XeZ:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xfa:=zu 22 0 [30,6,54] (by decide)
  have Xfb:=zu 39 1 [38,37,35] (by decide)
  have Xfc:=zu 25 1 [24,27,9] (by decide)
  have Xfe:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xfh:=zu 21 0 [23,29,5] (by decide)
  have Xfi:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xfj:=zl 22 1 [20,18,30,6,54] (by decide)
  have Xfl:=zu 26 0 [24,30,18] (by decide)
  have Xfn:=zu 19 1 [18,23,27] (by decide)
  have Xfo:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xfq:=zu 21 1 [23,17,5] (by decide)
  have Xfr:=zu 37 1 [45,53,5] (by decide)
  have Xfs:=zu 23 1 [21,19,31] (by decide)
  have Xft:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xfu:=zs 28 (by decide)
  have Xfw:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xfx:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xfy:=zu 19 1 [18,3,51] (by decide)
  have XfB:=zu 21 1 [17,5,53] (by decide)
  have XfC:=zl 37 1 [36,33,45,53,5] (by decide)
  have XfD:=zu 24 0 [25,26,28] (by decide)
  have XfF:=zl 17 0 [16,19,21,25,49] (by decide)
  have XfG:=zu 29 0 [28,25,13] (by decide)
  have XfI:=zl 20 0 [21,16,28,4,52] (by decide)
  have XfJ:=zu 35 1 [33,39,3] (by decide)
  have XfL:=zu 22 0 [23,30,6] (by decide)
  have XfM:=zl 38 1 [36,34,46,54,6] (by decide)
  have XfN:=zu 25 0 [24,17,9] (by decide)
  have XfP:=zl 18 0 [19,16,22,2,50] (by decide)
  have XfQ:=zu 30 0 [28,26,14] (by decide)
  have XfS:=zu 21 0 [20,23,5] (by decide)
  have XfU:=zu 22 1 [23,18,6] (by decide)
  have XfV:=zu 39 1 [38,47,7] (by decide)
  have XfW:=zu 25 1 [27,29,9] (by decide)
  have XfY:=zu 19 0 [18,23,3] (by decide)
  have XfZ:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xgb:=zu 21 0 [17,5,53] (by decide)
  have Xgc:=zu 37 1 [36,33,53] (by decide)
  have Xgd:=zs 41 (by decide)
  have Xge:=zu 26 1 [27,24,58] (by decide)
  have Xgg:=zu 28 1 [29,20,12] (by decide)
  have Xgi:=zu 19 1 [17,27,3] (by decide)
  have Xgj:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xgl:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xgm:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xgn:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xgp:=zu 17 1 [19,21,49] (by decide)
  have Xgq:=zu 29 0 [28,13,61] (by decide)
  have Xgs:=zu 20 1 [21,28,4] (by decide)
  have Xgt:=zu 35 1 [39,51,3] (by decide)
  have Xgu:=zu 22 0 [20,18,6] (by decide)
  have Xgv:=zu 39 0 [38,37,7] (by decide)
  have Xgw:=zu 25 0 [29,17,57] (by decide)
  have Xgx:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xgy:=zu 18 1 [22,26,2] (by decide)
  have Xgz:=zu 31 1 [29,27,15] (by decide)
  have XgB:=zu 21 0 [20,17,53] (by decide)
  have XgC:=zu 37 0 [39,33,53] (by decide)
  have XgD:=zu 22 1 [20,18,54] (by decide)
  have XgE:=zu 39 1 [35,47,7] (by decide)
  have XgF:=zu 25 1 [27,9,57] (by decide)
  have XgG:=zu 19 0 [17,23,51] (by decide)
  have XgH:=zu 33 1 [35,41,49] (by decide)
  have XgJ:=zu 21 1 [20,23,53] (by decide)
  have XgK:=zu 37 1 [39,33,5] (by decide)
  have XgL:=zl 41 0 [40,43,45,33,9] (by decide)
  have XgM:=zu 27 1 [26,25,19] (by decide)
  have XgO:=zl 28 1 [29,30,24,20,12] (by decide)
  have XgP:=zl 47 1 [46,45,43,39,63] (by decide)
  have XgQ:=zu 35 0 [33,39,3] (by decide)
  have XgR:=zu 51 1 [49,35,19] (by decide)
  have XgS:=zs 22 (by decide)
  have XgT:=zu 38 1 [39,36,54] (by decide)
  have XgU:=zl 24 1 [25,26,28,16,56] (by decide)
  have XgW:=zu 17 1 [21,1,49] (by decide)
  have XgX:=zu 29 0 [21,13,61] (by decide)
  have XgZ:=zl 20 1 [21,22,16,28,4] (by decide)
  have Xha:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xhb:=zu 22 0 [20,6,54] (by decide)
  have Xhc:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xhe:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xhh:=zu 21 0 [23,17,29] (by decide)
  have Xhi:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xhj:=zl 22 1 [23,20,18,30,54] (by decide)
  have Xhk:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xhl:=zu 25 1 [17,9,57] (by decide)
  have Xhn:=zu 19 1 [18,17,27] (by decide)
  have Xho:=zu 33 1 [37,49,1] (by decide)
  have Xhq:=zu 21 1 [20,29,5] (by decide)
  have Xhr:=zu 37 1 [33,45,53] (by decide)
  have Xhs:=zu 23 1 [22,21,7] (by decide)
  have Xht:=zu 41 1 [33,57,9] (by decide)
  have Xhu:=zu 27 1 [25,31,11] (by decide)
  have Xhx:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xhy:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xhz:=zu 20 0 [21,22,28] (by decide)
  have XhA:=zl 35 0 [34,33,39,43,3] (by decide)
  have XhB:=zl 51 1 [50,49,59,35,19] (by decide)
  have XhC:=zu 22 0 [23,20,54] (by decide)
  have XhD:=zl 38 1 [39,36,34,46,54] (by decide)
  have XhE:=zs 25 (by decide)
  have XhG:=zl 17 1 [16,19,25,1,49] (by decide)
  have XhH:=zu 29 1 [28,25,21] (by decide)
  have XhJ:=zl 20 1 [22,16,28,4,52] (by decide)
  have XhK:=zs 36 (by decide)
  have XhL:=zu 39 1 [38,37,47] (by decide)
  have XhM:=zu 25 1 [24,27,57] (by decide)
  have XhO:=zs 19 (by decide)
  have XhP:=zs 33 (by decide)
  have XhR:=zu 21 0 [23,29,53] (by decide)
  have XhS:=zl 37 0 [36,33,45,53,5] (by decide)
  have XhT:=zs 23 (by decide)
  have XhV:=zl 26 0 [27,24,30,10,58] (by decide)
  have XhX:=zu 19 1 [18,23,3] (by decide)
  have XhY:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xia:=zu 21 1 [23,17,53] (by decide)
  have Xib:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xic:=zu 23 1 [21,31,7] (by decide)
  have Xid:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xie:=zu 28 0 [29,30,24] (by decide)
  have Xig:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xii:=zu 19 1 [17,23,27] (by decide)
  have Xil:=zu 21 1 [29,5,53] (by decide)
  have Xim:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xin:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xip:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xiq:=zu 29 0 [28,25,61] (by decide)
  have Xis:=zu 20 1 [21,22,28] (by decide)
  have Xit:=zu 35 1 [33,51,3] (by decide)
  have Xiu:=zu 22 0 [23,30,54] (by decide)
  have Xiv:=zs 39 (by decide)
  have Xiw:=zu 25 0 [24,17,57] (by decide)
  have Xiy:=zl 18 0 [16,22,26,2,50] (by decide)
  have Xiz:=zu 30 0 [28,22,14] (by decide)
  have XiB:=zu 21 0 [20,23,53] (by decide)
  have XiC:=zl 36 1 [37,38,32,52,4] (by decide)
  have XiD:=zu 22 1 [23,18,54] (by decide)
  have XiE:=zu 39 1 [37,35,47] (by decide)
  have XiF:=zu 25 1 [27,29,57] (by decide)
  have XiH:=zu 19 0 [18,23,51] (by decide)
  have XiI:=zu 33 1 [35,37,41] (by decide)
  have XiK:=zu 21 0 [29,5,53] (by decide)
  have XiL:=zu 37 1 [36,33,5] (by decide)
  have XiM:=zu 26 1 [27,18,58] (by decide)
  have XiO:=zu 28 1 [29,20,60] (by decide)
  have XiQ:=zu 19 1 [17,27,51] (by decide)
  have XiR:=zs 35 (by decide)
  have XiT:=zl 21 1 [20,23,29,5,53] (by decide)
  have XiU:=zl 38 0 [39,36,34,46,6] (by decide)
  have XiV:=zu 24 1 [25,26,28] (by decide)
  have XiW:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XiX:=zu 17 1 [19,25,1] (by decide)
  have XiY:=zu 29 0 [25,21,13] (by decide)
  have XiZ:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xja:=zu 20 1 [21,28,52] (by decide)
  have Xjb:=zu 35 1 [43,51,3] (by decide)
  have Xjc:=zu 22 0 [20,18,54] (by decide)
  have Xjd:=zu 25 0 [29,9,57] (by decide)
  have Xje:=zs 43 (by decide)
  have Xjf:=zu 18 1 [22,26,50] (by decide)
  have Xjg:=zu 31 1 [29,23,15] (by decide)
  have Xjh:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xji:=zu 21 0 [20,29,5] (by decide)
  have Xjj:=zu 37 0 [39,33,5] (by decide)
  have Xjk:=zu 22 1 [20,6,54] (by decide)
  have Xjl:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xjm:=zu 25 1 [29,17,9] (by decide)
  have Xjo:=zu 19 0 [17,3,51] (by decide)
  have Xjp:=zu 33 1 [35,41,1] (by decide)
  have Xjr:=zu 21 1 [20,17,29] (by decide)
  have Xjs:=zu 37 1 [39,45,53] (by decide)
  have Xjt:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xju:=zu 27 1 [26,31,19] (by decide)
  have Xjv:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xjw:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xjx:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xjy:=zu 19 1 [27,3,51] (by decide)
  have Xjz:=zu 35 0 [33,51,3] (by decide)
  have XjA:=zl 51 1 [50,49,55,59,35] (by decide)
  have XjB:=zu 22 0 [23,20,18] (by decide)
  have XjC:=zu 38 1 [39,54,6] (by decide)
  have XjD:=zl 24 1 [25,26,16,8,56] (by decide)
  have XjF:=zl 17 1 [16,19,21,25,1] (by decide)
  have XjG:=zl 29 0 [28,31,25,21,13] (by decide)
  have XjI:=zl 20 1 [21,22,16,28,52] (by decide)
  have XjJ:=zl 35 1 [34,33,43,51,3] (by decide)
  have XjK:=zu 22 0 [18,30,6] (by decide)
  have XjL:=zu 25 1 [24,27,29] (by decide)
  have XjN:=zl 18 1 [19,16,22,2,50] (by decide)
  have XjQ:=zu 21 0 [23,17,5] (by decide)
  have XjR:=zl 37 0 [36,39,33,45,5] (by decide)
  have XjS:=zl 22 1 [23,20,30,6,54] (by decide)
  have XjT:=zl 39 1 [37,35,47,55,7] (by decide)
  have XjU:=zl 25 1 [24,29,17,9,57] (by decide)
  have XjW:=zu 19 1 [18,17,3] (by decide)
  have XjX:=zu 33 1 [41,49,1] (by decide)
  have XjY:=zl 49 1 [51,53,57,33,17] (by decide)
  have XjZ:=zu 21 1 [20,29,53] (by decide)
  have Xka:=zu 37 1 [33,45,5] (by decide)
  have Xkb:=zu 23 1 [22,19,31] (by decide)
  have Xkc:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xkd:=zu 27 1 [31,19,11] (by decide)
  have Xkf:=zs 17 (by decide)
  have Xkg:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xki:=zl 20 0 [21,22,16,28,4] (by decide)
  have Xkj:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xkk:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xkl:=zu 22 0 [23,18,30] (by decide)
  have Xkm:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xkn:=zu 25 0 [24,29,17] (by decide)
  have Xkp:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xkq:=zu 29 1 [31,25,21] (by decide)
  have Xks:=zs 21 (by decide)
  have Xku:=zu 22 1 [23,20,18] (by decide)
  have Xkv:=zu 39 1 [38,37,7] (by decide)
  have Xkw:=zu 25 1 [24,29,17] (by decide)
  have Xky:=zu 19 0 [18,17,23] (by decide)
  have Xkz:=zu 33 0 [35,37,41] (by decide)
  have XkB:=zu 21 0 [23,5,53] (by decide)
  have XkC:=zl 37 0 [39,33,45,53,5] (by decide)
  have XkD:=zu 23 0 [22,21,19] (by decide)
  have XkF:=zl 26 0 [27,30,18,10,58] (by decide)
  have XkH:=zu 19 1 [18,23,51] (by decide)
  have XkI:=zl 33 1 [32,35,41,49,1] (by decide)
  have XkK:=zu 21 1 [23,5,53] (by decide)
  have XkL:=zl 37 1 [36,39,33,45,5] (by decide)
  have XkM:=zu 23 1 [19,31,7] (by decide)
  have XkN:=zl 41 1 [40,45,33,57,9] (by decide)
  have XkO:=zu 28 0 [29,30,20] (by decide)
  have XkR:=zu 15 1 [14,7,31] (by decide)
  have XkS:=zu 3 1 [7,11,35] (by decide)
  have XkT:=zl 6 1 [7,4,2,22,38] (by decide)
  have XkV:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XkX:=zl 7 0 [6,5,15,23,39] (by decide)
  have XkY:=zl 11 0 [10,9,3,27,43] (by decide)
  have Xla:=zu 5 1 [4,7,37] (by decide)
  have Xlb:=zu 7 1 [5,15,39] (by decide)
  have Xld:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xle:=zu 6 0 [14,22,38] (by decide)
  have Xlf:=zs 9 (by decide)
  have Xlg:=zs 14 (by decide)
  have Xli:=zu 15 1 [11,31,47] (by decide)
  have Xlj:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xlk:=zs 7 (by decide)
  have Xlo:=zu 7 1 [6,5,15] (by decide)
  have Xlp:=zu 11 1 [10,15,3] (by decide)
  have Xlq:=zs 2 (by decide)
  have Xlr:=zu 5 1 [7,21,37] (by decide)
  have Xls:=zu 7 1 [3,23,39] (by decide)
  have Xlu:=zu 3 0 [7,11,19] (by decide)
  have Xlv:=zu 6 1 [7,2,14] (by decide)
  have Xlw:=zu 9 0 [11,25,41] (by decide)
  have Xlx:=zl 14 0 [15,10,6,30,46] (by decide)
  have XlA:=zs 4 (by decide)
  have XlB:=zu 7 0 [6,3,23] (by decide)
  have XlE:=zu 5 0 [7,13,21] (by decide)
  have XlF:=zu 7 1 [6,3,23] (by decide)
  have XlG:=zu 11 1 [9,15,27] (by decide)
  have XlI:=zl 5 1 [4,7,1,21,37] (by decide)
  have XlJ:=zl 7 1 [5,3,15,23,39] (by decide)
  have XlK:=zl 12 1 [13,14,8,4,28] (by decide)
  have XlL:=zl 3 0 [2,1,7,11,19] (by decide)
  have XlM:=zu 6 1 [7,14,38] (by decide)
  have XlN:=zu 9 1 [11,1,41] (by decide)
  have XlO:=zu 14 1 [12,10,6] (by decide)
  have XlS:=zu 7 0 [5,3,39] (by decide)
  have XlT:=zs 11 (by decide)
  have XlV:=zl 5 0 [4,7,1,13,21] (by decide)
  have XlW:=zu 7 1 [5,3,15] (by decide)
  have XlX:=zu 11 1 [15,3,43] (by decide)
  have XlZ:=zs 6 (by decide)
  have Xmb:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xmc:=zu 3 1 [2,11,35] (by decide)
  have Xmd:=zu 6 1 [2,14,38] (by decide)
  have Xme:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xmf:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xmh:=zu 15 1 [14,31,47] (by decide)
  have Xmi:=zu 3 1 [7,19,35] (by decide)
  have Xmj:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xmn:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xmo:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xmq:=zu 7 1 [5,23,39] (by decide)
  have Xms:=zs 3 (by decide)
  have Xmt:=zu 6 1 [7,4,14] (by decide)
  have Xmu:=zu 9 0 [8,11,13] (by decide)
  have Xmv:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xmx:=zu 15 1 [7,31,47] (by decide)
  have Xmy:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xmz:=zu 7 0 [6,5,3] (by decide)
  have XmD:=zu 7 1 [6,5,23] (by decide)
  have XmE:=zu 11 1 [10,15,27] (by decide)
  have XmG:=zu 5 1 [1,21,37] (by decide)
  have XmH:=zl 7 1 [6,5,3,15,23] (by decide)
  have XmJ:=zu 3 0 [7,11,35] (by decide)
  have XmK:=zu 6 1 [7,2,22] (by decide)
  have XmL:=zu 9 0 [13,25,41] (by decide)
  have XmM:=zl 14 0 [12,10,6,30,46] (by decide)
  have XmQ:=zu 7 0 [6,3,39] (by decide)
  have XmT:=zu 5 0 [7,13,37] (by decide)
  have XmU:=zu 7 1 [6,3,39] (by decide)
  have XmV:=zu 11 1 [9,3,27] (by decide)
  have XmX:=zl 5 1 [4,7,13,21,37] (by decide)
  have XmZ:=zu 13 0 [9,5,29] (by decide)
  have Xna:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xnb:=zu 6 1 [7,22,38] (by decide)
  have Xnc:=zu 9 1 [11,25,41] (by decide)
  have Xnd:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xng:=zu 7 0 [5,23,39] (by decide)
  have Xnh:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xnj:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xnk:=zu 7 1 [5,3,23] (by decide)
  have Xnl:=zu 11 1 [15,27,43] (by decide)
  have Xnn:=zu 6 0 [7,14,22] (by decide)
  have Xnp:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xnq:=zu 3 1 [1,7,11] (by decide)
  have Xnr:=zu 6 1 [14,22,38] (by decide)
  have Xns:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xnt:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xnu:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xnv:=zu 15 1 [11,7,31] (by decide)
  have Xnw:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xnx:=zl 6 1 [7,2,14,22,38] (by decide)
  have XnB:=zl 7 0 [5,3,15,23,39] (by decide)
  have XnC:=zl 11 0 [9,15,3,27,43] (by decide)
  have XnE:=zu 5 1 [7,1,21] (by decide)
  have XnF:=zu 7 1 [3,15,23] (by decide)
  have XnH:=zu 3 0 [2,7,11] (by decide)
  have XnI:=zu 6 1 [7,4,22] (by decide)
  have XnJ:=zu 9 0 [11,13,25] (by decide)
  have XnK:=zl 14 0 [15,12,10,30,46] (by decide)
  have XnM:=zl 15 1 [14,13,11,7,47] (by decide)
  have XnN:=zl 3 1 [2,7,11,19,35] (by decide)
  have XnO:=zu 7 0 [6,5,23] (by decide)
  have XnR:=zl 4 1 [5,6,12,20,36] (by decide)
  have XnS:=zu 7 1 [6,5,39] (by decide)
  have XnT:=zu 11 1 [10,3,27] (by decide)
  have XnV:=zl 5 1 [4,7,1,13,21] (by decide)
  have XnW:=zl 7 1 [6,5,3,23,39] (by decide)
  have XnY:=zu 3 0 [7,19,35] (by decide)
  have XnZ:=zu 6 1 [7,2,38] (by decide)
  have Xoa:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xob:=zu 14 1 [15,12,6] (by decide)
  have Xof:=zu 7 0 [6,23,39] (by decide)
  have Xoi:=zu 5 0 [7,21,37] (by decide)
  have Xoj:=zu 7 1 [6,15,39] (by decide)
  have Xok:=zu 11 1 [9,27,43] (by decide)
  have Xom:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xon:=zl 8 0 [9,10,12,24,40] (by decide)
  have Xoo:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xop:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xoq:=zu 6 1 [4,14,22] (by decide)
  have Xor:=zu 9 1 [1,25,41] (by decide)
  have Xos:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xov:=zu 7 0 [3,23,39] (by decide)
  have Xow:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xoy:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xoz:=zu 7 1 [5,3,39] (by decide)
  have XoA:=zu 11 1 [3,27,43] (by decide)
  have XoC:=zu 6 0 [7,14,38] (by decide)
  have XoE:=zl 13 0 [12,9,5,29,45] (by decide)
  have XoF:=zu 3 1 [1,7,35] (by decide)
  have XoG:=zl 6 1 [7,4,2,14,22] (by decide)
  have XoH:=zl 9 1 [8,13,1,25,41] (by decide)
  have XoI:=zu 15 1 [14,11,7] (by decide)
  have XoK:=zu 15 1 [11,7,47] (by decide)
  have XoL:=zl 3 1 [2,1,7,11,35] (by decide)
  have XoM:=zl 6 1 [4,2,14,22,38] (by decide)
  have XoQ:=zu 7 1 [6,5,3] (by decide)
  have XoR:=zu 11 1 [10,9,27] (by decide)
  have XoS:=zl 1 1 [3,5,9,17,33] (by decide)
  have XoT:=zu 5 1 [7,1,37] (by decide)
  have XoU:=zu 7 1 [3,15,39] (by decide)
  have XoW:=zu 3 0 [1,7,11] (by decide)
  have XoX:=zu 6 1 [7,4,38] (by decide)
  have XoY:=zu 9 0 [11,13,41] (by decide)
  have XoZ:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xpc:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xpd:=zu 7 0 [6,5,39] (by decide)
  have Xpg:=zs 5 (by decide)
  have Xph:=zu 7 1 [6,3,15] (by decide)
  have Xpi:=zu 11 1 [9,15,3] (by decide)
  have Xpk:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xpl:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xpn:=zu 3 0 [11,19,35] (by decide)
  have Xpo:=zu 6 1 [7,14,22] (by decide)
  have Xpp:=zu 9 1 [8,11,41] (by decide)
  have Xpq:=zu 14 1 [15,10,6] (by decide)
  have Xpu:=zu 7 0 [5,3,23] (by decide)
  have Xpx:=zu 5 0 [13,21,37] (by decide)
  have Xpy:=zu 7 1 [6,23,39] (by decide)
  have Xpz:=zu 11 1 [15,3,27] (by decide)
  have XpB:=zl 5 1 [7,1,13,21,37] (by decide)
  have XpD:=zl 13 0 [12,15,9,5,45] (by decide)
  have XpE:=zu 3 1 [2,7,11] (by decide)
  have XpF:=zu 6 1 [2,14,22] (by decide)
  have XpG:=zl 9 1 [8,11,13,1,25] (by decide)
  have XpH:=zl 14 1 [15,12,6,30,46] (by decide)
  have XpK:=zl 7 0 [6,5,3,15,39] (by decide)
  have XpL:=zl 11 0 [10,9,15,27,43] (by decide)
  have XpN:=zu 5 1 [4,7,21] (by decide)
  have XpO:=zu 7 1 [5,15,23] (by decide)
  have XpP:=zl 11 1 [10,9,15,3,43] (by decide)
  have XpR:=zu 6 0 [7,22,38] (by decide)
  have XpS:=zl 8 1 [9,10,12,24,40] (by decide)
  have XpT:=zl 13 0 [15,9,5,29,45] (by decide)
  have XpU:=zu 3 1 [1,19,35] (by decide)
  have XpV:=zl 6 1 [7,4,2,14,38] (by decide)
  have XpW:=zl 9 1 [11,13,1,25,41] (by decide)
  have XpX:=zu 15 1 [14,11,31] (by decide)
  have XpZ:=zu 54 1 [52,62,22] (by decide)
  have Xqc:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xqe:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xqf:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xqh:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xqi:=zc 3 (by decide)
  have Xqk:=zs 53 (by decide)
  have Xql:=zu 54 1 [50,62,38] (by decide)
  have Xqo:=zu 53 0 [61,37,21] (by decide)
  have Xqp:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xqr:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xqs:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xqu:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xqv:=zc 11 (by decide)
  have Xqx:=zu 54 1 [50,62,22] (by decide)
  have Xqy:=zc 4 (by decide)
  have XqA:=zl 56 1 [57,58,60,40,24] (by decide)
  have XqB:=zu 53 1 [52,37,21] (by decide)
  have XqC:=zl 54 1 [55,52,50,38,22] (by decide)
  have XqE:=zl 53 1 [52,55,49,37,21] (by decide)
  have XqF:=zs 56 (by decide)
  have XqH:=zs 54 (by decide)
  have XqK:=zu 54 1 [62,38,22] (by decide)
  have XqM:=zs 57 (by decide)
  have XqN:=zu 53 1 [49,37,21] (by decide)
  have XqO:=zl 54 1 [55,52,62,38,22] (by decide)
  have XqP:=zc 2 (by decide)
  have XqR:=zl 53 1 [52,55,61,37,21] (by decide)
  have XqU:=zu 23 0 [22,21,55] (by decide)
  have XqV:=zu 28 1 [24,20,12] (by decide)
  have XqW:=zu 35 0 [34,39,3] (by decide)
  have XqX:=zu 39 0 [35,55,7] (by decide)
  have XqY:=zc 5 (by decide)
  have XqZ:=zu 5 1 [4,21,37] (by decide)
  have Xra:=zu 39 0 [38,37,55] (by decide)
  have Xrc:=zu 23 0 [21,19,55] (by decide)
  have Xrd:=zu 51 0 [55,35,19] (by decide)
  have Xre:=zu 39 0 [38,55,7] (by decide)
  have Xrf:=zc 0 (by decide)
  have Xrg:=zu 23 0 [22,19,55] (by decide)
  have Xri:=zu 23 0 [21,7,55] (by decide)
  have Xrj:=zu 19 1 [23,3,51] (by decide)
  have Xrk:=zu 39 0 [37,35,55] (by decide)
  have Xrl:=zc 1 (by decide)
  have Xrm:=zl 22 0 [23,20,30,6,54] (by decide)
  have Xrn:=zu 23 0 [22,7,55] (by decide)
  have Xro:=zu 41 0 [45,33,9] (by decide)
  have Xrp:=zu 39 0 [38,35,55] (by decide)
  have Xrq:=zu 23 0 [19,7,55] (by decide)
  have Xrr:=zu 39 0 [37,55,7] (by decide)
  have Xrs:=zu 17 1 [25,1,49] (by decide)
  have Xrt:=zu 41 1 [43,33,9] (by decide)
  have Xrv:=zu 35 1 [34,33,51] (by decide)
  have Xrw:=zu 39 0 [37,47,7] (by decide)
  have Xry:=zu 28 1 [29,24,12] (by decide)
  have XrA:=zu 35 0 [34,33,51] (by decide)
  have XrB:=zu 30 0 [28,22,62] (by decide)
  have XrC:=zl 23 0 [22,21,31,7,55] (by decide)
  have XrD:=zl 54 0 [55,52,50,62,38] (by decide)
  have XrF:=zu 47 1 [45,39,15] (by decide)
  have XrG:=zl 18 0 [19,16,22,26,2] (by decide)
  have XrI:=zl 53 0 [52,55,49,37,21] (by decide)
  have XrJ:=zu 30 0 [26,14,62] (by decide)
  have XrK:=zl 54 0 [55,50,62,38,22] (by decide)
  have XrL:=zu 27 1 [25,19,11] (by decide)
  have XrN:=zu 20 0 [22,28,52] (by decide)
  have XrO:=zl 24 0 [26,28,16,8,56] (by decide)
  have XrP:=zl 34 0 [35,32,38,50,2] (by decide)
  have XrR:=zu 26 1 [27,18,10] (by decide)
  have XrT:=zu 21 1 [23,29,53] (by decide)
  have XrU:=zu 39 0 [38,35,47] (by decide)
  have XrV:=zu 17 1 [19,1,49] (by decide)
  have XrX:=zl 51 0 [50,49,55,59,35] (by decide)
  have XrY:=zu 24 1 [28,8,56] (by decide)
  have Xsa:=zu 39 0 [35,47,7] (by decide)
  have Xsb:=zu 28 1 [29,24,60] (by decide)
  have Xsc:=zu 25 1 [24,17,9] (by decide)
  have Xsd:=zu 35 0 [34,33,3] (by decide)
  have Xse:=zu 26 0 [30,18,58] (by decide)
  have Xsf:=zu 30 0 [28,14,62] (by decide)
  have Xsg:=zu 35 1 [33,43,51] (by decide)
  have Xsh:=zl 23 0 [22,19,31,7,55] (by decide)
  have Xsi:=zl 54 0 [55,52,50,62,22] (by decide)
  have Xsj:=zu 27 1 [26,19,11] (by decide)
  have Xsk:=zs 34 (by decide)
  have Xsl:=zu 35 0 [33,43,3] (by decide)
  have Xsn:=zu 38 0 [39,34,6] (by decide)
  have Xso:=zu 30 0 [22,14,62] (by decide)
  have Xsp:=zu 21 1 [23,17,29] (by decide)
  have Xsq:=zu 54 1 [52,62,38] (by decide)
  have Xsr:=zu 17 1 [19,21,1] (by decide)
  have Xsv:=zl 20 0 [22,16,28,4,52] (by decide)
  have Xsw:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xsx:=zs 40 (by decide)
  have Xsy:=zu 41 1 [45,33,9] (by decide)
  have XsA:=zu 30 0 [28,26,62] (by decide)
  have XsB:=zu 35 1 [34,39,3] (by decide)
  have XsC:=zl 23 0 [22,21,19,31,55] (by decide)
  have XsD:=zu 54 0 [52,62,38] (by decide)
  have XsE:=zu 17 0 [19,25,49] (by decide)
  have XsF:=zu 27 1 [26,25,11] (by decide)
  have XsH:=zs 47 (by decide)
  have XsI:=zu 24 0 [25,28,56] (by decide)
  have XsJ:=zl 39 0 [38,37,35,55,7] (by decide)
  have XsK:=zs 18 (by decide)
  have XsL:=zu 35 0 [34,51,3] (by decide)
  have XsM:=zu 53 0 [52,37,21] (by decide)
  have XsN:=zl 23 0 [21,19,31,7,55] (by decide)
  have XsO:=zl 54 0 [55,52,50,38,22] (by decide)
  have XsP:=zl 17 0 [16,19,25,1,49] (by decide)
  have XsS:=zl 30 0 [31,28,26,22,62] (by decide)
  have XsU:=zu 23 1 [22,19,7] (by decide)
  have XsV:=zu 39 0 [38,37,47] (by decide)
  have XsX:=zs 51 (by decide)
  have XsZ:=zu 23 0 [22,21,7] (by decide)
  have Xta:=zu 26 1 [24,18,58] (by decide)
  have Xtb:=zu 39 0 [38,47,7] (by decide)
  have Xtc:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xtd:=zu 57 0 [56,61,25] (by decide)
  have Xte:=zu 35 0 [34,33,39] (by decide)
  have Xtf:=zl 23 0 [22,21,19,7,55] (by decide)
  have Xtg:=zu 54 0 [62,38,22] (by decide)
  have Xth:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xtj:=zu 24 0 [26,8,56] (by decide)
  have Xtk:=zu 25 1 [24,9,57] (by decide)
  have Xtm:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xtn:=zu 30 0 [26,22,62] (by decide)
  have Xto:=zl 54 0 [55,52,62,38,22] (by decide)
  have Xtp:=zu 20 0 [21,22,4] (by decide)
  have Xtq:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xts:=zu 22 0 [18,6,54] (by decide)
  have Xtt:=zl 30 0 [31,28,22,14,62] (by decide)
  have Xtv:=zu 51 0 [59,35,19] (by decide)
  have Xtw:=zu 24 1 [25,28,56] (by decide)
  have Xtx:=zl 25 0 [27,29,17,9,57] (by decide)
  have Xty:=zl 41 0 [40,43,33,57,9] (by decide)
  have XtA:=zl 21 0 [20,23,29,5,53] (by decide)
  have XtB:=zl 35 0 [33,39,43,51,3] (by decide)
  have XtC:=zu 39 0 [37,35,7] (by decide)
  have XtD:=zu 57 0 [56,41,25] (by decide)
  have XtE:=zb 33 4 (by decide)
  have XtF:=zp true [21,59,62] [] 0 0 (by decide)
  have XtG:=zp false [53,57] [40] 1 0 (by decide)
  have XtH:=zp false [17,51,54] [] 0 0 (by decide)
  have XtI:=zp false [3,9] [40] 1 0 (by decide)
  have XtJ:=zp false [5,15,51] [] 0 0 (by decide)
  have XtK:=zp false [29,30,51] [] 0 0 (by decide)
  have XtL:=zp true [7,47,59] [] 0 0 (by decide)
  have XtM:=zp false [9,51] [46] 0 1 (by decide)
  have XtN:=zp false [9,15,30] [] 0 0 (by decide)
  have XtO:=zp true [13,28,47] [] 0 0 (by decide)
  have XtP:=zp false [20,24] [40] 1 0 (by decide)
  have XtQ:=zp false [15,23,39] [] 0 0 (by decide)
  have XtR:=zb 3 4 (by decide)
  have XtS:=zb 42 0 (by decide)
  have XtT:=zp true [25,26,59] [] 0 0 (by decide)
  have XtU:=zp false [3,15,30] [] 0 0 (by decide)
  have XtV:=zp false [18,29,57] [] 0 0 (by decide)
  have XtW:=zp false [3,51] [40] 1 0 (by decide)
  have XtX:=zp false [5,20,29] [] 0 0 (by decide)
  have XtY:=zp false [51,53,57] [] 0 0 (by decide)
  have XtZ:=zp true [11,19,62] [] 0 0 (by decide)
  have Xua:=zp false [15,30] [40] 0 0 (by decide)
  have Xub:=zp false [9,20,57] [] 0 0 (by decide)
  have Xuc:=zp true [14,26,59] [] 0 0 (by decide)
  have Xud:=zp false [23,30] [46] 0 1 (by decide)
  have Xue:=zp false [15,30,39] [] 0 0 (by decide)
  have Xuf:=zb 13 2 (by decide)
  have Xug:=zc 7 (by decide)
  have Xuh:=zp true [26,38,59] [] 0 0 (by decide)
  have Xui:=zp false [3,23,29] [] 0 0 (by decide)
  have Xuj:=zp false [20,29,53] [] 0 0 (by decide)
  have Xuk:=zp true [7,14,26] [] 0 0 (by decide)
  have Xul:=zp false [6,17] [40] 1 0 (by decide)
  have Xum:=zp false [5,29,54] [] 0 0 (by decide)
  have Xun:=zp false [17,30] [46] 0 1 (by decide)
  have Xuo:=zs 58 (by decide)
  have Xup:=zp true [19,26,62] [] 0 0 (by decide)
  have Xuq:=zp false [29,30] [46] 0 1 (by decide)
  have Xur:=zp false [17,18,24] [] 0 0 (by decide)
  have Xus:=zb 18 1 (by decide)
  have Xut:=zp true [35,47,59] [] 0 0 (by decide)
  have Xuu:=zp false [23,29,57] [] 0 0 (by decide)
  have Xuv:=zp true [7,25,59] [] 0 0 (by decide)
  have Xuw:=zp false [6,54] [40] 1 0 (by decide)
  have Xux:=zp false [6,20,29] [] 0 0 (by decide)
  have Xuy:=zp true [13,19,62] [] 0 0 (by decide)
  have Xuz:=zp false [18,29] [40] 1 0 (by decide)
  have XuA:=zu 61 0 [63,53,29] (by decide)
  have XuB:=zp false [30,57] [40] 1 0 (by decide)
  have XuC:=zb 24 3 (by decide)
  have XuD:=zb 37 0 (by decide)
  have XuE:=zp true [22,26,62] [] 0 0 (by decide)
  have XuF:=zp false [3,5,18] [] 0 0 (by decide)
  have XuG:=zp false [18,20,29] [] 0 0 (by decide)
  have XuH:=zp false [3,17] [46] 0 1 (by decide)
  have XuI:=zp false [5,17,20] [] 0 0 (by decide)
  have XuJ:=zp false [29,33,53] [] 0 0 (by decide)
  have XuK:=zp true [11,14,19] [] 0 0 (by decide)
  have XuL:=zp false [9,57] [40] 1 0 (by decide)
  have XuM:=zp false [9,15,57] [] 0 0 (by decide)
  have XuN:=zp true [13,38,59] [] 0 0 (by decide)
  have XuO:=zp false [20,30] [46] 0 1 (by decide)
  have XuP:=zp false [15,23,57] [] 0 0 (by decide)
  have XuQ:=zb 7 0 (by decide)
  have XuR:=zb 44 4 (by decide)
  have XuS:=zp true [25,37,41] [] 0 0 (by decide)
  have XuT:=zp false [3,17,18] [] 0 0 (by decide)
  have XuU:=zp false [18,51,57] [] 0 0 (by decide)
  have XuV:=zp true [7,11,41] [] 0 0 (by decide)
  have XuW:=zp false [3,54] [40] 1 0 (by decide)
  have XuX:=zp false [5,20,57] [] 0 0 (by decide)
  have XuY:=zp false [15,53] [46] 0 1 (by decide)
  have XuZ:=zp false [9,23,51] [] 0 0 (by decide)
  have Xva:=zp true [14,37,59] [] 0 0 (by decide)
  have Xvb:=zp false [23,54] [46] 0 1 (by decide)
  have Xvc:=zp false [15,30,57] [] 0 0 (by decide)
  have Xvd:=zb 14 0 (by decide)
  have Xve:=zc 6 (by decide)
  have Xvf:=zp true [28,35,59] [] 0 0 (by decide)
  have Xvg:=zp false [3,29,30] [] 0 0 (by decide)
  have Xvh:=zp false [20,51,53] [] 0 0 (by decide)
  have Xvi:=zp true [7,19,22] [] 0 0 (by decide)
  have Xvj:=zp false [6,20] [40] 1 0 (by decide)
  have Xvk:=zp false [5,51,53] [] 0 0 (by decide)
  have Xvl:=zp true [11,41,59] [] 0 0 (by decide)
  have Xvm:=zp false [17,51] [46] 0 1 (by decide)
  have Xvn:=zp false [15,17,23] [] 0 0 (by decide)
  have Xvp:=zp true [19,35,59] [] 0 0 (by decide)
  have Xvq:=zp false [29,53] [40] 1 0 (by decide)
  have Xvr:=zp false [17,18,57] [] 0 0 (by decide)
  have Xvs:=zb 20 1 (by decide)
  have Xvt:=zp true [37,47,59] [] 0 0 (by decide)
  have Xvu:=zp false [5,9,20] [] 0 0 (by decide)
  have Xvv:=zp false [23,51,53] [] 0 0 (by decide)
  have Xvw:=zp true [7,28,35] [] 0 0 (by decide)
  have Xvx:=zp false [9,15] [46] 0 1 (by decide)
  have Xvy:=zp false [6,29,33] [] 0 0 (by decide)
  have Xvz:=zp true [13,21,59] [] 0 0 (by decide)
  have XvA:=zp false [18,33] [40] 1 0 (by decide)
  have XvB:=zp false [15,20,24] [] 0 0 (by decide)
  have XvC:=zl 62 1 [63,60,58,54,46] (by decide)
  have XvD:=zp true [21,28,59] [] 0 0 (by decide)
  have XvE:=zp false [33,53] [46] 0 1 (by decide)
  have XvF:=zp false [17,24,29] [] 0 0 (by decide)
  have XvG:=zb 28 0 (by decide)
  have XvH:=zb 38 2 (by decide)
  have XvI:=zp true [22,35,59] [] 0 0 (by decide)
  have XvJ:=zp false [3,6,15] [] 0 0 (by decide)
  have XvK:=zp false [18,23,51] [] 0 0 (by decide)
  have XvL:=zp true [37,59] [32] 0 1 (by decide)
  have XvM:=zp false [3,20] [46] 0 1 (by decide)
  have XvN:=zp false [5,17,51] [] 0 0 (by decide)
  have XvO:=zp false [29,39,57] [] 0 0 (by decide)
  have XvP:=zp true [11,14,47] [] 0 0 (by decide)
  have XvQ:=zp false [15,18] [46] 0 1 (by decide)
  have XvR:=zp false [9,17,24] [] 0 0 (by decide)
  have XvS:=zp true [13,59,62] [] 0 0 (by decide)
  have XvT:=zp false [20,51] [46] 0 1 (by decide)
  have XvU:=zp false [15,24,57] [] 0 0 (by decide)
  have XvV:=zb 8 0 (by decide)
  have XvW:=zb 48 4 (by decide)
  have XvX:=zp true [25,47,59] [] 0 0 (by decide)
  have XvY:=zp false [3,17,53] [] 0 0 (by decide)
  have XvZ:=zp false [5,18] [46] 0 1 (by decide)
  have Xwa:=zp false [5,23,51] [] 0 0 (by decide)
  have Xwb:=zp true [11,25,59] [] 0 0 (by decide)
  have Xwc:=zp false [17,20] [40] 1 0 (by decide)
  have Xwd:=zu 57 0 [61,49,25] (by decide)
  have Xwe:=zp true [14,47,59] [] 0 0 (by decide)
  have Xwf:=zp false [24,30] [46] 0 1 (by decide)
  have Xwg:=zb 14 5 (by decide)
  have Xwh:=zp true [28,47,59] [] 0 0 (by decide)
  have Xwi:=zp false [3,29,54] [] 0 0 (by decide)
  have Xwj:=zp false [23,24,53] [] 0 0 (by decide)
  have Xwk:=zp true [7,19,62] [] 0 0 (by decide)
  have Xwl:=zp false [6,29] [40] 1 0 (by decide)
  have Xwm:=zp false [6,15,23] [] 0 0 (by decide)
  have Xwn:=zp false [15,17,33] [] 0 0 (by decide)
  have Xwp:=zp true [19,37,59] [] 0 0 (by decide)
  have Xwq:=zp false [29,57] [40] 1 0 (by decide)
  have Xwr:=zp true [38,47,59] [] 0 0 (by decide)
  have Xws:=zp false [5,9,57] [] 0 0 (by decide)
  have Xwt:=zp false [23,53,57] [] 0 0 (by decide)
  have Xwu:=zp false [9,20] [40] 1 0 (by decide)
  have Xwv:=zp false [6,29,54] [] 0 0 (by decide)
  have Xww:=zp true [13,22,62] [] 0 0 (by decide)
  have Xwx:=zp false [18,53] [40] 1 0 (by decide)
  have Xwy:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xwz:=zp false [17,29,30] [] 0 0 (by decide)
  have XwA:=zb 29 0 (by decide)
  have XwB:=zb 41 1 (by decide)
  have XwC:=zp true [22,38,62] [] 0 0 (by decide)
  have XwD:=zp false [3,15,17] [] 0 0 (by decide)
  have XwE:=zp false [18,29,39] [] 0 0 (by decide)
  have XwF:=zp true [47,59] [16] 1 0 (by decide)
  have XwG:=zp false [3,29] [40] 1 0 (by decide)
  have XwH:=zp false [5,18,23] [] 0 0 (by decide)
  have XwI:=zp false [29,53,54] [] 0 0 (by decide)
  have XwJ:=zp true [11,19,28] [] 0 0 (by decide)
  have XwK:=zp false [15,24] [40] 1 0 (by decide)
  have XwL:=zp false [9,17,57] [] 0 0 (by decide)
  have XwM:=zp true [14,21,59] [] 0 0 (by decide)
  have XwN:=zp false [20,57] [40] 1 0 (by decide)
  have XwO:=zp false [15,29,51] [] 0 0 (by decide)
  have XwP:=zb 11 2 (by decide)
  have XwQ:=zc 8 (by decide)
  have XwR:=zp false [3,18,51] [] 0 0 (by decide)
  have XwS:=zp false [20,24,53] [] 0 0 (by decide)
  have XwT:=zp false [5,51] [46] 0 1 (by decide)
  have XwU:=zp false [5,29,33] [] 0 0 (by decide)
  have XwV:=zp true [11,28,59] [] 0 0 (by decide)
  have XwW:=zp false [17,24] [40] 1 0 (by decide)
  have XwX:=zp false [9,30,57] [] 0 0 (by decide)
  have XwY:=zl 57 1 [56,59,61,49,25] (by decide)
  have XwZ:=zp true [19,22,62] [] 0 0 (by decide)
  have Xxa:=zp false [24,53] [40] 1 0 (by decide)
  have Xxb:=zp false [15,51,57] [] 0 0 (by decide)
  have Xxc:=zb 17 3 (by decide)
  have Xxd:=zp true [11,47] [16] 1 0 (by decide)
  have Xxe:=zp true [35,37,59] [] 0 0 (by decide)
  have Xxf:=zp false [23,29,39] [] 0 0 (by decide)
  have Xxg:=zp true [7,22,38] [] 0 0 (by decide)
  have Xxh:=zp false [6,51] [40] 1 0 (by decide)
  have Xxi:=zp true [13,19,28] [] 0 0 (by decide)
  have Xxj:=zp false [18,20] [46] 0 1 (by decide)
  have Xxk:=zp false [15,17,57] [] 0 0 (by decide)
  have Xxm:=zp true [19,41,62] [] 0 0 (by decide)
  have Xxn:=zp false [30,53] [40] 1 0 (by decide)
  have Xxo:=zp false [17,20,57] [] 0 0 (by decide)
  have Xxp:=zb 23 4 (by decide)
  have Xxq:=zp true [47,59,62] [] 0 0 (by decide)
  have Xxr:=zp false [5,15,24] [] 0 0 (by decide)
  have Xxs:=zp false [24,29,53] [] 0 0 (by decide)
  have Xxt:=zp false [9,30] [40] 1 0 (by decide)
  have Xxu:=zp false [9,15,20] [] 0 0 (by decide)
  have Xxv:=zp true [13,26,28] [] 0 0 (by decide)
  have Xxw:=zp false [18,57] [40] 1 0 (by decide)
  have Xxx:=zp false [15,23,24] [] 0 0 (by decide)
  have Xxy:=zp true [21,37,62] [] 0 0 (by decide)
  have Xxz:=zp false [51,57] [40] 1 0 (by decide)
  have XxA:=zp false [17,29,54] [] 0 0 (by decide)
  have XxB:=zb 33 5 (by decide)
  have XxC:=zp true [22,25,41] [] 0 0 (by decide)
  have XxD:=zp false [53,57] [46] 0 1 (by decide)
  have XxE:=zp false [17,51,57] [] 0 0 (by decide)
  have XxF:=zp false [3,9] [46] 0 1 (by decide)
  have XxG:=zp false [5,15,53] [] 0 0 (by decide)
  have XxH:=zp false [29,30,53] [] 0 0 (by decide)
  have XxI:=zp true [7,59,62] [] 0 0 (by decide)
  have XxJ:=zp false [9,53] [40] 1 0 (by decide)
  have XxK:=zp true [13,28,59] [] 0 0 (by decide)
  have XxL:=zp false [20,29] [40] 1 0 (by decide)
  have XxM:=zp false [15,23,51] [] 0 0 (by decide)
  have XxN:=zb 5 2 (by decide)
  have XxO:=zb 42 2 (by decide)
  have XxP:=zp true [25,28,47] [] 0 0 (by decide)
  have XxQ:=zp false [3,15,51] [] 0 0 (by decide)
  have XxR:=zp false [18,30,57] [] 0 0 (by decide)
  have XxS:=zp true [7,11,28] [] 0 0 (by decide)
  have XxT:=zp false [3,51] [46] 0 1 (by decide)
  have XxU:=zp true [11,21,35] [] 0 0 (by decide)
  have XxV:=zp false [15,30] [40] 1 0 (by decide)
  have XxW:=zp false [9,23,24] [] 0 0 (by decide)
  have XxX:=zp true [14,28,41] [] 0 0 (by decide)
  have XxY:=zp false [23,51] [46] 0 1 (by decide)
  have XxZ:=zp false [15,30,51] [] 0 0 (by decide)
  have Xya:=zb 13 3 (by decide)
  have Xyb:=zb 61 2 (by decide)
  have Xyc:=zp true [26,41,59] [] 0 0 (by decide)
  have Xyd:=zp false [3,23,30] [] 0 0 (by decide)
  have Xye:=zp false [20,29,54] [] 0 0 (by decide)
  have Xyf:=zp true [7,14,28] [] 0 0 (by decide)
  have Xyg:=zp false [6,17] [46] 0 1 (by decide)
  have Xyh:=zp false [5,29,57] [] 0 0 (by decide)
  have Xyi:=zp true [11,37,59] [] 0 0 (by decide)
  have Xyj:=zp false [17,33] [40] 1 0 (by decide)
  have Xyl:=zp true [19,28,35] [] 0 0 (by decide)
  have Xym:=zp false [29,33] [40] 1 0 (by decide)
  have Xyn:=zp false [17,18,29] [] 0 0 (by decide)
  have Xyo:=zb 18 2 (by decide)
  have Xyp:=zp true [35,59,62] [] 0 0 (by decide)
  have Xyq:=zp false [5,6,29] [] 0 0 (by decide)
  have Xyr:=zp true [7,26,28] [] 0 0 (by decide)
  have Xys:=zp false [6,54] [46] 0 1 (by decide)
  have Xyt:=zp false [6,23,29] [] 0 0 (by decide)
  have Xyu:=zp true [13,21,28] [] 0 0 (by decide)
  have Xyv:=zp false [18,29] [46] 0 1 (by decide)
  have Xyw:=zp false [15,18,51] [] 0 0 (by decide)
  have Xyx:=zu 61 0 [57,53,29] (by decide)
  have Xyy:=zp true [21,25,59] [] 0 0 (by decide)
  have Xyz:=zp false [30,57] [46] 0 1 (by decide)
  have XyA:=zp false [17,23,51] [] 0 0 (by decide)
  have XyB:=zb 25 2 (by decide)
  have XyC:=zb 37 1 (by decide)
  have XyD:=zp true [22,28,59] [] 0 0 (by decide)
  have XyE:=zp false [3,5,23] [] 0 0 (by decide)
  have XyF:=zp false [18,23,29] [] 0 0 (by decide)
  have XyG:=zp true [28,59] [16] 1 0 (by decide)
  have XyH:=zp false [3,18] [40] 1 0 (by decide)
  have XyI:=zp false [5,17,23] [] 0 0 (by decide)
  have XyJ:=zp false [29,39,51] [] 0 0 (by decide)
  have XyK:=zp false [9,57] [46] 0 1 (by decide)
  have XyL:=zp false [9,17,18] [] 0 0 (by decide)
  have XyM:=zp false [20,33] [40] 1 0 (by decide)
  have XyN:=zp false [15,24,29] [] 0 0 (by decide)
  have XyO:=zb 7 1 (by decide)
  have XyP:=zb 44 5 (by decide)
  have XyQ:=zp true [25,37,59] [] 0 0 (by decide)
  have XyR:=zp false [3,17,23] [] 0 0 (by decide)
  have XyS:=zp false [20,23,24] [] 0 0 (by decide)
  have XyT:=zp false [3,57] [40] 1 0 (by decide)
  have XyU:=zp false [5,23,29] [] 0 0 (by decide)
  have XyV:=zp false [15,57] [46] 0 0 (by decide)
  have XyW:=zp false [9,23,53] [] 0 0 (by decide)
  have XyX:=zp true [14,38,59] [] 0 0 (by decide)
  have XyY:=zp false [23,57] [46] 0 1 (by decide)
  have XyZ:=zb 14 1 (by decide)
  have Xza:=zp true [28,37,59] [] 0 0 (by decide)
  have Xzb:=zp false [3,29,39] [] 0 0 (by decide)
  have Xzc:=zp true [7,19,28] [] 0 0 (by decide)
  have Xzd:=zp false [6,20] [46] 0 1 (by decide)
  have Xze:=zp true [11,47,59] [] 0 0 (by decide)
  have Xzf:=zp false [17,53] [40] 1 0 (by decide)
  have Xzg:=zp false [15,17,24] [] 0 0 (by decide)
  have Xzh:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xzi:=zp false [29,53] [46] 0 1 (by decide)
  have Xzj:=zp false [17,20,23] [] 0 0 (by decide)
  have Xzk:=zb 20 2 (by decide)
  have Xzl:=zp true [14,47] [16] 1 0 (by decide)
  have Xzm:=zp false [5,9,23] [] 0 0 (by decide)
  have Xzn:=zp true [7,28,37] [] 0 0 (by decide)
  have Xzo:=zp false [9,17] [40] 1 0 (by decide)
  have Xzp:=zp false [6,29,39] [] 0 0 (by decide)
  have Xzq:=zp true [13,21,62] [] 0 0 (by decide)
  have Xzr:=zp false [18,39] [40] 1 0 (by decide)
  have Xzs:=zp false [15,20,29] [] 0 0 (by decide)
  have Xzt:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xzu:=zp true [21,28,62] [] 0 0 (by decide)
  have Xzv:=zp false [33,54] [40] 1 0 (by decide)
  have Xzw:=zp false [17,24,51] [] 0 0 (by decide)
  have Xzx:=zb 28 1 (by decide)
  have Xzy:=zb 38 3 (by decide)
  have Xzz:=zp false [3,6,29] [] 0 0 (by decide)
  have XzA:=zp false [3,23] [46] 0 1 (by decide)
  have XzB:=zp false [5,17,53] [] 0 0 (by decide)
  have XzC:=zp false [29,51,53] [] 0 0 (by decide)
  have XzD:=zp true [11,14,59] [] 0 0 (by decide)
  have XzE:=zp false [15,20] [40] 1 0 (by decide)
  have XzF:=zp false [9,17,29] [] 0 0 (by decide)
  have XzG:=zp true [14,19,59] [] 0 0 (by decide)
  have XzH:=zp false [20,53] [40] 1 0 (by decide)
  have XzI:=zp false [15,29,30] [] 0 0 (by decide)
  have XzJ:=zb 9 4 (by decide)
  have XzK:=zp true [25,47,62] [] 0 0 (by decide)
  have XzL:=zp false [3,17,54] [] 0 0 (by decide)
  have XzM:=zp false [20,23,51] [] 0 0 (by decide)
  have XzN:=zp false [5,20] [40] 1 0 (by decide)
  have XzO:=zp false [5,23,53] [] 0 0 (by decide)
  have XzP:=zp true [11,26,47] [] 0 0 (by decide)
  have XzQ:=zp false [9,24,57] [] 0 0 (by decide)
  have XzR:=zu 57 0 [61,41,25] (by decide)
  have XzS:=zp true [14,59,62] [] 0 0 (by decide)
  have XzT:=zp false [24,33] [40] 1 0 (by decide)
  have XzU:=zb 17 0 (by decide)
  have XzV:=zp true [11,14] [16] 1 0 (by decide)
  have XzW:=zp true [28,47,62] [] 0 0 (by decide)
  have XzX:=zp false [3,29,57] [] 0 0 (by decide)
  have XzY:=zp false [23,24,57] [] 0 0 (by decide)
  have XzZ:=zp true [7,21,37] [] 0 0 (by decide)
  have XAa:=zp false [6,29] [46] 0 1 (by decide)
  have XAb:=zp false [6,15,29] [] 0 0 (by decide)
  have XAc:=zp true [13,14,47] [] 0 0 (by decide)
  have XAd:=zp false [17,57] [40] 1 0 (by decide)
  have XAe:=zp false [15,17,39] [] 0 0 (by decide)
  have XAg:=zp true [19,38,62] [] 0 0 (by decide)
  have XAh:=zp false [29,57] [46] 0 1 (by decide)
  have XAi:=zb 23 0 (by decide)
  have XAj:=zp false [5,15,17] [] 0 0 (by decide)
  have XAk:=zp false [24,29,30] [] 0 0 (by decide)
  have XAl:=zp false [9,23] [46] 0 1 (by decide)
  have XAm:=zp true [13,25,28] [] 0 0 (by decide)
  have XAn:=zp false [18,53] [46] 0 1 (by decide)
  have XAo:=zp false [15,20,53] [] 0 0 (by decide)
  have XAp:=zb 0 0 (by decide)
  have XAq:=zp true [21,37,41] [] 0 0 (by decide)
  have XAr:=zp false [51,53] [40] 1 0 (by decide)
  have XAs:=zp false [17,29,39] [] 0 0 (by decide)
  have XAt:=zb 29 2 (by decide)
  have XAu:=zb 41 2 (by decide)
  have XAv:=zp true [22,41,59] [] 0 0 (by decide)
  have XAw:=zp false [3,15,20] [] 0 0 (by decide)
  have XAx:=zp false [18,29,51] [] 0 0 (by decide)
  have XAy:=zp true [47,59] [32] 0 0 (by decide)
  have XAz:=zp false [3,29] [46] 0 1 (by decide)
  have XAA:=zp false [5,18,29] [] 0 0 (by decide)
  have XAB:=zp false [29,53,57] [] 0 0 (by decide)
  have XAC:=zp false [15,24] [46] 0 1 (by decide)
  have XAD:=zp false [9,18,51] [] 0 0 (by decide)
  have XAE:=zp true [14,22,59] [] 0 0 (by decide)
  have XAF:=zp false [23,24] [46] 0 1 (by decide)
  have XAG:=zp false [15,29,53] [] 0 0 (by decide)
  have XAH:=zb 11 5 (by decide)
  have XAI:=zp true [26,37,47] [] 0 0 (by decide)
  have XAJ:=zp false [20,29,30] [] 0 0 (by decide)
  have XAK:=zp true [7,13,59] [] 0 0 (by decide)
  have XAL:=zp false [5,53] [46] 0 1 (by decide)
  have XAM:=zp false [5,29,39] [] 0 0 (by decide)
  have XAN:=zp false [17,29] [40] 1 0 (by decide)
  have XAO:=zp false [9,33,57] [] 0 0 (by decide)
  have XAP:=zl 57 1 [56,59,61,41,25] (by decide)
  have XAQ:=zp false [24,54] [40] 1 0 (by decide)
  have XAR:=zb 17 4 (by decide)
  have XAS:=zp true [35,38,59] [] 0 0 (by decide)
  have XAT:=zp false [3,53,57] [] 0 0 (by decide)
  have XAU:=zp false [23,29,51] [] 0 0 (by decide)
  have XAV:=zp true [7,22,47] [] 0 0 (by decide)
  have XAW:=zp false [6,51] [46] 0 1 (by decide)
  have XAX:=zp false [6,17,29] [] 0 0 (by decide)
  have XAY:=zp true [13,19,37] [] 0 0 (by decide)
  have XAZ:=zp false [18,23] [46] 0 1 (by decide)
  have XBa:=zp false [15,18,20] [] 0 0 (by decide)
  have XBb:=zl 60 1 [61,62,56,52,28] (by decide)
  have XBc:=zp true [19,47,59] [] 0 0 (by decide)
  have XBd:=zp false [30,53] [46] 0 1 (by decide)
  have XBe:=zp false [17,23,24] [] 0 0 (by decide)
  have XBf:=zb 24 0 (by decide)
  have XBg:=zp true [25,41] [16] 1 0 (by decide)
  have XBh:=zp false [3,5] [46] 0 1 (by decide)
  have XBi:=zp false [5,15,29] [] 0 0 (by decide)
  have XBj:=zp false [24,29,57] [] 0 0 (by decide)
  have XBk:=zp false [9,30] [46] 0 1 (by decide)
  have XBl:=zp false [9,15,23] [] 0 0 (by decide)
  have XBm:=zp true [13,26,59] [] 0 0 (by decide)
  have XBn:=zp false [18,57] [46] 0 1 (by decide)
  have XBo:=zp false [15,23,29] [] 0 0 (by decide)
  have XBp:=zb 0 4 (by decide)
  have XBq:=zp true [21,38,59] [] 0 0 (by decide)
  have XBr:=zp false [51,57] [46] 0 1 (by decide)
  have XBs:=zp false [17,29,57] [] 0 0 (by decide)
  have XBt:=zb 35 1 (by decide)
  have XBu:=zp true [22,25,59] [] 0 0 (by decide)
  have XBv:=zp false [54,57] [40] 1 0 (by decide)
  have XBw:=zp true [26,47] [16] 1 0 (by decide)
  have XBx:=zp false [3,15] [46] 0 1 (by decide)
  have XBy:=zp false [5,15,54] [] 0 0 (by decide)
  have XBz:=zp false [29,30,54] [] 0 0 (by decide)
  have XBA:=zp true [11,13,47] [] 0 0 (by decide)
  have XBB:=zp false [9,53] [46] 0 1 (by decide)
  have XBC:=zp false [9,15,51] [] 0 0 (by decide)
  have XBD:=zp true [13,35,59] [] 0 0 (by decide)
  have XBE:=zp false [20,29] [46] 0 1 (by decide)
  have XBF:=zp false [15,23,53] [] 0 0 (by decide)
  have XBG:=zb 5 3 (by decide)
  have XBH:=zb 44 0 (by decide)
  have XBI:=zp true [25,28,59] [] 0 0 (by decide)
  have XBJ:=zp false [3,15,53] [] 0 0 (by decide)
  have XBK:=zp false [3,53] [40] 1 0 (by decide)
  have XBL:=zp false [5,20,53] [] 0 0 (by decide)
  have XBM:=zp false [15,51] [40] 1 0 (by decide)
  have XBN:=zp false [9,23,29] [] 0 0 (by decide)
  have XBO:=zp true [14,28,59] [] 0 0 (by decide)
  have XBP:=zp false [23,53] [40] 1 0 (by decide)
  have XBQ:=zp false [15,30,53] [] 0 0 (by decide)
  have XBR:=zb 13 4 (by decide)
  have XBS:=zb 61 4 (by decide)
  have XBT:=zp true [26,47,59] [] 0 0 (by decide)
  have XBU:=zp false [3,23,51] [] 0 0 (by decide)
  have XBV:=zp false [20,30,53] [] 0 0 (by decide)
  have XBW:=zp true [7,14,59] [] 0 0 (by decide)
  have XBX:=zp false [6,18] [40] 1 0 (by decide)
  have XBY:=zp false [5,33,53] [] 0 0 (by decide)
  have XBZ:=zp false [17,39] [40] 1 0 (by decide)
  have XCa:=zp false [15,17,18] [] 0 0 (by decide)
  have XCc:=zp true [19,28,59] [] 0 0 (by decide)
  have XCd:=zp false [29,51] [40] 1 0 (by decide)
  have XCe:=zp false [17,18,51] [] 0 0 (by decide)
  have XCf:=zb 18 4 (by decide)
  have XCg:=zp true [37,38,59] [] 0 0 (by decide)
  have XCh:=zp false [5,9,15] [] 0 0 (by decide)
  have XCi:=zp true [7,26,59] [] 0 0 (by decide)
  have XCj:=zp false [6,57] [40] 1 0 (by decide)
  have XCk:=zp false [6,23,30] [] 0 0 (by decide)
  have XCl:=zp true [13,21,37] [] 0 0 (by decide)
  have XCm:=zp false [18,30] [40] 1 0 (by decide)
  have XCn:=zp false [15,18,54] [] 0 0 (by decide)
  have XCo:=zl 61 0 [60,57,53,45,29] (by decide)
  have XCp:=zp false [33,51] [40] 1 0 (by decide)
  have XCq:=zp false [17,23,53] [] 0 0 (by decide)
  have XCr:=zb 26 1 (by decide)
  have XCs:=zb 37 3 (by decide)
  have XCt:=zp true [22,28,62] [] 0 0 (by decide)
  have XCu:=zp false [3,5,29] [] 0 0 (by decide)
  have XCv:=zp false [18,23,30] [] 0 0 (by decide)
  have XCw:=zp false [3,18] [46] 0 1 (by decide)
  have XCx:=zp false [5,17,29] [] 0 0 (by decide)
  have XCy:=zp false [29,39,53] [] 0 0 (by decide)
  have XCz:=zp false [15,17] [40] 1 0 (by decide)
  have XCA:=zp false [9,17,20] [] 0 0 (by decide)
  have XCB:=zp true [13,41,59] [] 0 0 (by decide)
  have XCC:=zp false [20,39] [40] 1 0 (by decide)
  have XCD:=zp false [15,24,30] [] 0 0 (by decide)
  have XCE:=zb 7 3 (by decide)
  have XCF:=zp true [25,38,59] [] 0 0 (by decide)
  have XCG:=zp false [3,17,29] [] 0 0 (by decide)
  have XCH:=zp false [20,23,29] [] 0 0 (by decide)
  have XCI:=zp true [7,11,59] [] 0 0 (by decide)
  have XCJ:=zp false [3,57] [46] 0 1 (by decide)
  have XCK:=zp false [5,23,33] [] 0 0 (by decide)
  have XCL:=zp true [11,22,47] [] 0 0 (by decide)
  have XCM:=zp false [17,18] [40] 1 0 (by decide)
  have XCN:=zp false [9,23,57] [] 0 0 (by decide)
  have XCO:=zp true [14,41,59] [] 0 0 (by decide)
  have XCP:=zp false [24,29] [40] 1 0 (by decide)
  have XCQ:=zb 14 2 (by decide)
  have XCR:=zp true [28,38,59] [] 0 0 (by decide)
  have XCS:=zp false [3,29,51] [] 0 0 (by decide)
  have XCT:=zp false [20,53,57] [] 0 0 (by decide)
  have XCU:=zp true [7,19,41] [] 0 0 (by decide)
  have XCV:=zp false [6,23] [46] 0 1 (by decide)
  have XCW:=zp false [5,53,57] [] 0 0 (by decide)
  have XCX:=zp true [11,47,62] [] 0 0 (by decide)
  have XCY:=zp false [17,53] [46] 0 1 (by decide)
  have XCZ:=zp false [15,17,29] [] 0 0 (by decide)
  have XDa:=zs 60 (by decide)
  have XDb:=zp true [19,37,41] [] 0 0 (by decide)
  have XDc:=zp false [29,54] [40] 1 0 (by decide)
  have XDd:=zp false [17,20,24] [] 0 0 (by decide)
  have XDe:=zb 20 3 (by decide)
  have XDf:=zp false [5,9,29] [] 0 0 (by decide)
  have XDg:=zp true [7,28,59] [] 0 0 (by decide)
  have XDh:=zp false [9,18] [40] 1 0 (by decide)
  have XDi:=zp false [6,29,51] [] 0 0 (by decide)
  have XDj:=zp false [18,51] [40] 1 0 (by decide)
  have XDk:=zp false [15,20,30] [] 0 0 (by decide)
  have XDl:=zl 62 1 [63,60,54,46,30] (by decide)
  have XDm:=zp true [21,35,37] [] 0 0 (by decide)
  have XDn:=zp false [33,57] [40] 1 0 (by decide)
  have XDo:=zp false [17,24,53] [] 0 0 (by decide)
  have XDp:=zb 38 5 (by decide)
  have XDq:=zp true [22,37,62] [] 0 0 (by decide)
  have XDr:=zp false [3,9,15] [] 0 0 (by decide)
  have XDs:=zp false [18,24,51] [] 0 0 (by decide)
  have XDt:=zp false [3,24] [40] 1 0 (by decide)
  have XDu:=zp false [29,51,54] [] 0 0 (by decide)
  have XDv:=zp true [11,19,22] [] 0 0 (by decide)
  have XDw:=zp false [9,17,51] [] 0 0 (by decide)
  have XDx:=zp true [14,19,62] [] 0 0 (by decide)
  have XDy:=zp false [20,54] [40] 1 0 (by decide)
  have XDz:=zp false [15,29,33] [] 0 0 (by decide)
  have XDA:=zb 11 0 (by decide)
  have XDB:=zc 9 (by decide)
  have XDC:=zp true [25,59,62] [] 0 0 (by decide)
  have XDD:=zp false [3,18,23] [] 0 0 (by decide)
  have XDE:=zp false [20,23,53] [] 0 0 (by decide)
  have XDF:=zp true [7,13,28] [] 0 0 (by decide)
  have XDG:=zp false [5,23] [46] 0 1 (by decide)
  have XDH:=zp false [5,23,57] [] 0 0 (by decide)
  have XDI:=zp true [11,26,59] [] 0 0 (by decide)
  have XDJ:=zp false [9,29,53] [] 0 0 (by decide)
  have XDK:=zu 57 1 [49,41,25] (by decide)
  have XDL:=zp false [24,39] [40] 1 0 (by decide)
  have XDM:=zb 17 1 (by decide)
  have XDN:=zp true [11,25] [16] 1 0 (by decide)
  have XDO:=zp true [28,59,62] [] 0 0 (by decide)
  have XDP:=zp false [23,29,30] [] 0 0 (by decide)
  have XDQ:=zp true [7,21,59] [] 0 0 (by decide)
  have XDR:=zp false [6,30] [40] 1 0 (by decide)
  have XDS:=zp false [6,15,30] [] 0 0 (by decide)
  have XDT:=zp true [13,14,59] [] 0 0 (by decide)
  have XDU:=zp false [17,57] [46] 0 1 (by decide)
  have XDV:=zp false [15,17,51] [] 0 0 (by decide)
  have XDX:=zp true [19,41,47] [] 0 0 (by decide)
  have XDY:=zp false [30,51] [40] 1 0 (by decide)
  have XDZ:=zp false [17,20,53] [] 0 0 (by decide)
  have XEa:=zb 23 1 (by decide)
  have XEb:=zp true [41,47,59] [] 0 0 (by decide)
  have XEc:=zp false [5,15,20] [] 0 0 (by decide)
  have XEd:=zp false [24,29,39] [] 0 0 (by decide)
  have XEe:=zp true [7,35,41] [] 0 0 (by decide)
  have XEf:=zp false [9,24] [40] 1 0 (by decide)
  have XEg:=zp false [9,15,17] [] 0 0 (by decide)
  have XEh:=zp true [13,25,47] [] 0 0 (by decide)
  have XEi:=zp false [18,54] [40] 1 0 (by decide)
  have XEj:=zp false [15,20,54] [] 0 0 (by decide)
  have XEk:=zb 0 2 (by decide)
  have XEl:=zp false [51,53] [46] 0 1 (by decide)
  have XEm:=zp false [17,29,51] [] 0 0 (by decide)
  have XEn:=zb 29 3 (by decide)
  have XEo:=zb 41 3 (by decide)
  have XEp:=zp true [22,47,59] [] 0 0 (by decide)
  have XEq:=zp false [3,15,23] [] 0 0 (by decide)
  have XEr:=zp false [18,29,53] [] 0 0 (by decide)
  have XEs:=zp true [47,59] [32] 0 1 (by decide)
  have XEt:=zp false [3,30] [40] 1 0 (by decide)
  have XEu:=zp false [5,18,51] [] 0 0 (by decide)
  have XEv:=zp true [11,19,41] [] 0 0 (by decide)
  have XEw:=zp false [15,29] [40] 0 0 (by decide)
  have XEx:=zp false [9,20,23] [] 0 0 (by decide)
  have XEy:=zp true [14,22,62] [] 0 0 (by decide)
  have XEz:=zp false [23,29] [40] 1 0 (by decide)
  have XEA:=zp false [15,29,57] [] 0 0 (by decide)
  have XEB:=zb 13 0 (by decide)
  have XEC:=zp true [26,37,59] [] 0 0 (by decide)
  have XED:=zp false [3,18,54] [] 0 0 (by decide)
  have XEE:=zp false [20,29,39] [] 0 0 (by decide)
  have XEF:=zp true [7,13,62] [] 0 0 (by decide)
  have XEG:=zp false [5,57] [46] 0 1 (by decide)
  have XEH:=zp false [5,29,51] [] 0 0 (by decide)
  have XEI:=zp true [11,35,41] [] 0 0 (by decide)
  have XEJ:=zp false [17,29] [46] 0 1 (by decide)
  have XEK:=zl 57 1 [56,61,49,41,25] (by decide)
  have XEL:=zp true [19,25,59] [] 0 0 (by decide)
  have XEM:=zp false [24,57] [40] 1 0 (by decide)
  have XEN:=zp false [15,53,57] [] 0 0 (by decide)
  have XEO:=zb 17 5 (by decide)
  have XEP:=zp true [13,37] [32] 0 1 (by decide)
  have XEQ:=zp false [5,6,15] [] 0 0 (by decide)
  have XER:=zp false [23,29,53] [] 0 0 (by decide)
  have XES:=zp true [7,22,59] [] 0 0 (by decide)
  have XET:=zp false [6,53] [40] 1 0 (by decide)
  have XEU:=zp false [6,18,29] [] 0 0 (by decide)
  have XEV:=zp true [13,19,41] [] 0 0 (by decide)
  have XEW:=zp false [18,24] [40] 1 0 (by decide)
  have XEX:=zp false [15,18,29] [] 0 0 (by decide)
  have XEY:=zu 61 0 [63,57,53] (by decide)
  have XEZ:=zp true [19,47,62] [] 0 0 (by decide)
  have XFa:=zp false [30,54] [40] 1 0 (by decide)
  have XFb:=zp false [17,23,29] [] 0 0 (by decide)
  have XFc:=zb 24 1 (by decide)
  have XFd:=zp false [3,6] [40] 1 0 (by decide)
  have XFe:=zp false [5,15,30] [] 0 0 (by decide)
  have XFf:=zp false [24,30,53] [] 0 0 (by decide)
  have XFg:=zp false [9,33] [40] 1 0 (by decide)
  have XFh:=zp false [9,15,24] [] 0 0 (by decide)
  have XFi:=zp true [13,28,37] [] 0 0 (by decide)
  have XFj:=zp false [20,23] [40] 1 0 (by decide)
  have XFk:=zp false [15,23,30] [] 0 0 (by decide)
  have XFl:=zp true [21,41,59] [] 0 0 (by decide)
  have XFm:=zb 33 0 (by decide)
  have XFn:=zb 35 2 (by decide)
  have XFo:=zp false [3,5,15] [] 0 0 (by decide)
  have XFp:=zp false [17,53,57] [] 0 0 (by decide)
  have XFq:=zp true [26,59] [16] 1 0 (by decide)
  have XFr:=zp false [3,17] [40] 1 0 (by decide)
  have XFs:=zp false [5,15,57] [] 0 0 (by decide)
  have XFt:=zp false [29,33,39] [] 0 0 (by decide)
  have XFu:=zp true [11,13,59] [] 0 0 (by decide)
  have XFv:=zp false [9,54] [40] 1 0 (by decide)
  have XFw:=zp false [9,15,53] [] 0 0 (by decide)
  have XFx:=zp true [13,37,59] [] 0 0 (by decide)
  have XFy:=zp false [20,30] [40] 1 0 (by decide)
  have XFz:=zp false [15,23,54] [] 0 0 (by decide)
  have XFA:=zb 5 4 (by decide)
  have XFB:=zb 44 1 (by decide)
  have XFC:=zp true [25,35,59] [] 0 0 (by decide)
  have XFD:=zp false [3,15,57] [] 0 0 (by decide)
  have XFE:=zp false [18,51,54] [] 0 0 (by decide)
  have XFF:=zp false [3,53] [46] 0 1 (by decide)
  have XFG:=zp true [11,21,59] [] 0 0 (by decide)
  have XFH:=zp false [15,51] [46] 0 1 (by decide)
  have XFI:=zp false [9,23,39] [] 0 0 (by decide)
  have XFJ:=zp true [14,35,59] [] 0 0 (by decide)
  have XFK:=zp false [23,53] [46] 0 1 (by decide)
  have XFL:=zp false [15,30,54] [] 0 0 (by decide)
  have XFM:=zb 13 5 (by decide)
  have XFN:=zb 61 5 (by decide)
  have XFO:=zp true [26,59,62] [] 0 0 (by decide)
  have XFP:=zp false [3,23,53] [] 0 0 (by decide)
  have XFQ:=zp true [7,14,62] [] 0 0 (by decide)
  have XFR:=zp false [6,18] [46] 0 1 (by decide)
  have XFS:=zp true [11,41,47] [] 0 0 (by decide)
  have XFT:=zp false [17,51] [40] 1 0 (by decide)
  have XFU:=zp false [15,17,20] [] 0 0 (by decide)
  have XFW:=zp true [19,35,41] [] 0 0 (by decide)
  have XFX:=zp false [29,51] [46] 0 1 (by decide)
  have XFY:=zp false [17,18,54] [] 0 0 (by decide)
  have XFZ:=zb 20 0 (by decide)
  have XGa:=zp true [14,25] [16] 1 0 (by decide)
  have XGb:=zp true [37,41,59] [] 0 0 (by decide)
  have XGc:=zp false [5,9,17] [] 0 0 (by decide)
  have XGd:=zp false [23,33,53] [] 0 0 (by decide)
  have XGe:=zp true [7,26,62] [] 0 0 (by decide)
  have XGf:=zp false [9,15] [40] 1 0 (by decide)
  have XGg:=zp false [6,29,30] [] 0 0 (by decide)
  have XGh:=zp true [13,21,41] [] 0 0 (by decide)
  have XGi:=zp false [18,30] [46] 0 1 (by decide)
  have XGj:=zp false [15,20,23] [] 0 0 (by decide)
  have XGk:=zu 62 1 [60,58,54] (by decide)
  have XGl:=zp false [33,53] [40] 1 0 (by decide)
  have XGm:=zp false [17,23,57] [] 0 0 (by decide)
  have XGn:=zb 26 2 (by decide)
  have XGo:=zb 38 0 (by decide)
  have XGp:=zp false [3,5,51] [] 0 0 (by decide)
  have XGq:=zp false [18,23,39] [] 0 0 (by decide)
  have XGr:=zp false [3,20] [40] 1 0 (by decide)
  have XGs:=zp false [29,39,54] [] 0 0 (by decide)
  have XGt:=zp true [11,14,41] [] 0 0 (by decide)
  have XGu:=zp false [15,17] [46] 0 1 (by decide)
  have XGv:=zp false [9,17,23] [] 0 0 (by decide)
  have XGw:=zp true [13,47,59] [] 0 0 (by decide)
  have XGx:=zp false [20,51] [40] 1 0 (by decide)
  have XGy:=zp false [15,24,53] [] 0 0 (by decide)
  have XGz:=zb 7 5 (by decide)
  have XGA:=zc 10 (by decide)
  have XGB:=zp true [25,41,59] [] 0 0 (by decide)
  have XGC:=zp false [3,17,51] [] 0 0 (by decide)
  have XGD:=zp false [20,23,30] [] 0 0 (by decide)
  have XGE:=zp true [7,11,62] [] 0 0 (by decide)
  have XGF:=zp false [5,15] [46] 0 1 (by decide)
  have XGG:=zp true [11,22,59] [] 0 0 (by decide)
  have XGH:=zp false [17,18] [46] 0 1 (by decide)
  have XGI:=zp false [9,24,29] [] 0 0 (by decide)
  have XGJ:=zp false [24,30] [40] 1 0 (by decide)
  have XGK:=zp false [15,33,57] [] 0 0 (by decide)
  have XGL:=zb 14 3 (by decide)
  have XGM:=zp true [28,41,59] [] 0 0 (by decide)
  have XGN:=zp false [3,29,53] [] 0 0 (by decide)
  have XGO:=zp true [7,19,59] [] 0 0 (by decide)
  have XGP:=zp false [6,24] [40] 1 0 (by decide)
  have XGQ:=zp true [11,59,62] [] 0 0 (by decide)
  have XGR:=zp false [17,54] [40] 1 0 (by decide)
  have XGS:=zp false [15,17,30] [] 0 0 (by decide)
  have XGU:=zp true [19,37,47] [] 0 0 (by decide)
  have XGV:=zp false [29,54] [46] 0 1 (by decide)
  have XGW:=zp false [17,20,29] [] 0 0 (by decide)
  have XGX:=zb 20 4 (by decide)
  have XGY:=zp false [5,9,53] [] 0 0 (by decide)
  have XGZ:=zp true [7,28,62] [] 0 0 (by decide)
  have XHa:=zp false [9,18] [46] 0 1 (by decide)
  have XHb:=zp false [6,29,53] [] 0 0 (by decide)
  have XHc:=zp true [13,22,59] [] 0 0 (by decide)
  have XHd:=zp false [18,51] [46] 0 1 (by decide)
  have XHe:=zp false [15,20,33] [] 0 0 (by decide)
  have XHf:=zl 62 1 [63,58,54,46,30] (by decide)
  have XHg:=zp true [21,35,59] [] 0 0 (by decide)
  have XHh:=zp false [33,57] [46] 0 1 (by decide)
  have XHi:=zp false [17,24,57] [] 0 0 (by decide)
  have XHj:=zb 28 4 (by decide)
  have XHk:=zb 41 0 (by decide)
  have XHl:=zp true [22,38,59] [] 0 0 (by decide)
  have XHm:=zp false [3,9,29] [] 0 0 (by decide)
  have XHn:=zp false [18,29,30] [] 0 0 (by decide)
  have XHo:=zp true [47,59] [16] 0 0 (by decide)
  have XHp:=zp false [3,24] [46] 0 1 (by decide)
  have XHq:=zp false [5,17,57] [] 0 0 (by decide)
  have XHr:=zp false [29,51,57] [] 0 0 (by decide)
  have XHs:=zp true [11,19,26] [] 0 0 (by decide)
  have XHt:=zp false [15,23] [46] 0 1 (by decide)
  have XHu:=zp false [9,17,53] [] 0 0 (by decide)
  have XHv:=zp true [14,21,37] [] 0 0 (by decide)
  have XHw:=zp false [20,54] [46] 0 1 (by decide)
  have XHx:=zp false [15,29,39] [] 0 0 (by decide)
  have XHy:=zb 11 1 (by decide)
  have XHz:=zp true [26,28,59] [] 0 0 (by decide)
  have XHA:=zp false [3,18,29] [] 0 0 (by decide)
  have XHB:=zp false [20,23,57] [] 0 0 (by decide)
  have XHC:=zp false [5,29] [40] 1 0 (by decide)
  have XHD:=zp false [5,29,30] [] 0 0 (by decide)
  have XHE:=zp true [11,28,35] [] 0 0 (by decide)
  have XHF:=zp false [17,23] [46] 0 1 (by decide)
  have XHG:=zp false [9,29,57] [] 0 0 (by decide)
  have XHH:=zl 57 1 [56,59,61,49,41] (by decide)
  have XHI:=zp true [19,22,59] [] 0 0 (by decide)
  have XHJ:=zp false [24,51] [40] 1 0 (by decide)
  have XHK:=zb 17 2 (by decide)
  have XHL:=zp true [11,26] [16] 1 0 (by decide)
  have XHM:=zp false [3,51,54] [] 0 0 (by decide)
  have XHN:=zp false [23,29,33] [] 0 0 (by decide)
  have XHO:=zp true [7,22,28] [] 0 0 (by decide)
  have XHP:=zp false [6,30] [46] 0 1 (by decide)
  have XHQ:=zp true [13,19,22] [] 0 0 (by decide)
  have XHR:=zp false [18,20] [40] 1 0 (by decide)
  have XHS:=zp false [15,17,53] [] 0 0 (by decide)
  have XHU:=zp false [30,51] [46] 0 1 (by decide)
  have XHV:=zb 23 2 (by decide)
  have XHW:=zp false [5,15,23] [] 0 0 (by decide)
  have XHX:=zp true [7,35,59] [] 0 0 (by decide)
  have XHY:=zp false [9,29] [40] 1 0 (by decide)
  have XHZ:=zp false [9,15,18] [] 0 0 (by decide)
  have XIa:=zp true [13,25,59] [] 0 0 (by decide)
  have XIb:=zp false [18,54] [46] 0 1 (by decide)
  have XIc:=zp false [15,20,57] [] 0 0 (by decide)
  have XId:=zp false [17,29,53] [] 0 0 (by decide)
  have XIe:=zb 29 4 (by decide)
  have XIf:=zb 41 5 (by decide)
  have XIg:=zp true [22,47,62] [] 0 0 (by decide)
  have XIh:=zp false [3,15,29] [] 0 0 (by decide)
  have XIi:=zp false [18,29,54] [] 0 0 (by decide)
  have XIj:=zp true [59,62] [32] 0 1 (by decide)
  have XIk:=zp false [3,33] [40] 1 0 (by decide)
  have XIl:=zp false [5,20,23] [] 0 0 (by decide)
  have XIm:=zp true [11,19,59] [] 0 0 (by decide)
  have XIn:=zp false [15,29] [46] 0 0 (by decide)
  have XIo:=zp false [9,20,53] [] 0 0 (by decide)
  have XIp:=zp true [14,25,59] [] 0 0 (by decide)
  have XIq:=zp false [23,29] [46] 0 1 (by decide)
  have XIr:=zp false [15,30,33] [] 0 0 (by decide)
  have XIs:=zb 13 1 (by decide)
  have XIt:=zp true [26,37,62] [] 0 0 (by decide)
  have XIu:=zp false [20,29,51] [] 0 0 (by decide)
  have XIv:=zp true [7,14,22] [] 0 0 (by decide)
  have XIw:=zp false [6,9] [40] 1 0 (by decide)
  have XIx:=zp false [5,29,53] [] 0 0 (by decide)
  have XIy:=zp true [11,35,59] [] 0 0 (by decide)
  have XIz:=zp false [17,30] [40] 1 0 (by decide)
  have XIA:=zp false [9,51,57] [] 0 0 (by decide)
  have XIB:=zl 57 1 [59,61,49,41,25] (by decide)
  have XIC:=zp true [19,26,59] [] 0 0 (by decide)
  have XID:=zp false [29,30] [40] 1 0 (by decide)
  have XIE:=zp false [17,18,23] [] 0 0 (by decide)
  have XIF:=zb 18 0 (by decide)
  have XIG:=zp true [13,41] [32] 0 1 (by decide)
  have XIH:=zp false [23,29,54] [] 0 0 (by decide)
  have XII:=zp true [7,22,62] [] 0 0 (by decide)
  have XIJ:=zp false [6,53] [46] 0 1 (by decide)
  have XIK:=zp false [6,18,54] [] 0 0 (by decide)
  have XIL:=zp true [13,19,59] [] 0 0 (by decide)
  have XIM:=zp false [18,24] [46] 0 1 (by decide)
  have XIN:=zp false [15,18,30] [] 0 0 (by decide)
  have XIO:=zu 61 0 [63,57,29] (by decide)
  have XIP:=zp true [19,59,62] [] 0 0 (by decide)
  have XIQ:=zp false [30,54] [46] 0 1 (by decide)
  have XIR:=zp false [17,23,30] [] 0 0 (by decide)
  have XIS:=zb 24 2 (by decide)
  have XIT:=zp true [25,59] [16] 1 0 (by decide)
  have XIU:=zp false [3,6] [46] 0 1 (by decide)
  have XIV:=zp false [5,15,33] [] 0 0 (by decide)
  have XIW:=zp false [29,30,39] [] 0 0 (by decide)
  have XIX:=zp true [7,41,59] [] 0 0 (by decide)
  have XIY:=zp false [9,51] [40] 1 0 (by decide)
  have XIZ:=zp false [9,15,29] [] 0 0 (by decide)
  have XJa:=zp false [20,23] [46] 0 1 (by decide)
  have XJb:=zp false [15,23,33] [] 0 0 (by decide)
  have XJc:=zp true [21,47,59] [] 0 0 (by decide)
  have XJd:=zp false [53,54] [46] 0 1 (by decide)
  have XJe:=zp false [17,51,53] [] 0 0 (by decide)
  have XJf:=zb 33 2 (by decide)
  have XJi:=zu 3 0 [2,7,35] (by decide)
  have XJj:=zl 2 0 [3,6,10,18,34] (by decide)
  have XJl:=zl 9 1 [8,11,1,25,41] (by decide)
  have XJm:=zl 9 0 [8,11,13,1,25] (by decide)
  have XJn:=zs 8 (by decide)
  have XJp:=zu 3 0 [2,19,35] (by decide)
  have XJr:=zu 9 1 [8,25,41] (by decide)
  have XJs:=zu 15 1 [14,7,47] (by decide)
  have XJt:=zl 5 0 [7,1,13,21,37] (by decide)
  have XJu:=zs 1 (by decide)
  have XJv:=zl 9 0 [8,11,1,25,41] (by decide)
  have XJx:=zs 12 (by decide)
  have XJA:=zl 3 0 [2,7,11,19,35] (by decide)
  have XJB:=zl 9 0 [8,13,1,25,41] (by decide)
  have XJD:=zl 6 0 [7,4,2,22,38] (by decide)
  have XJH:=zu 9 0 [8,11,41] (by decide)
  have XJI:=zl 3 0 [1,7,11,19,35] (by decide)
  have XJK:=zs 10 (by decide)
  have XJL:=zu 3 1 [1,7,19] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u28 := (R u92 (zs 27 (by decide)) 92)
  have u32 := (R u96 (zs 31 (by decide)) 96)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u128 := (R u64 (zs 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xab:=bk109.2.1.2.2.2.2
  have Xae:=bk113.2.1.2.2.1
  have Xai:=bk43.1.2.2.2.2.1
  have Xal:=bk49.1.1.1.2.2.1
  have Xas:=bk107.2.1.1.1.2.2
  have Xav:=bk113.1.1.2.1.1
  have Xax:=bk109.1.1.2.1.1
  have XaB:=bk107.2.1.1.2.2.1
  have XaE:=bk49.1.2.1.1.2.2
  have XaH:=bk107.1.2.1.2.1.1
  have XaJ:=bk109.2.1.1.1.2
  have XaL:=bk43.2.2.1.1.2.1
  have XaN:=bk107.1.1.2.2.1.1
  have XaO:=bk113.2.1.1.2.1
  have XaS:=bk43.1.2.2.2.1.1
  have XaV:=bk49.1.1.2.2.2.2
  have Xbb:=bk107.1.2.1.2.2.1
  have Xbe:=bk113.1.2.1.1.2.2
  have Xbk:=bk45.1.2.2.1.2.2
  have Xbn:=bk113.1.2.1.2.2.1
  have Xbt:=bk109.1.2.1.2.1
  have Xbu:=bk107.2.2.1.1.2.1
  have XbA:=bk107.1.2.2.2.2.1
  have XbD:=bk113.1.1.1.2.1
  have XbJ:=bk43.2.1.2.1.2.1
  have XbV:=bk113.2.1.1.1.1
  have Xck:=bk107.1.2.2.2.1.1
  have Xcn:=bk113.1.1.1.1.2.1
  have Xcs:=bk107.2.1.2.1.2.1
  have Xcu:=bk65.2.1.2.2.1.2
  have Xcv:=bk49.1.2.2.1.2.2
  have Xcz:=bk43.1.2.1.1.2.1
  have XcB:=bk109.2.1.1.1.1
  have XcK:=bk45.2.1.2.1.2.1
  have XcM:=bk109.2.1.2.2.1
  have XcO:=bk43.1.1.2.1.2.2
  have XcP:=bk113.2.1.2.1.2.1
  have XcT:=bk43.1.2.2.2.2.2
  have XcW:=bk49.1.1.1.1.2.1
  have Xdd:=bk107.2.1.1.2.1.1
  have Xdg:=bk113.1.2.1.1.1
  have Xdi:=bk109.1.1.2.1.2
  have Xdp:=bk113.1.2.2.1.1
  have Xdt:=bk107.1.2.1.2.1.2
  have Xdv:=bk109.1.2.1.2.2.2
  have Xdx:=bk107.2.2.1.2.1.2
  have Xdz:=bk107.1.1.2.2.2.1
  have XdA:=bk113.2.1.1.1.2.2
  have XdE:=bk43.1.2.2.1.2.1
  have XdH:=bk49.1.1.2.2.2.1
  have XdM:=bk107.2.1.1.2.1.2
  have XdP:=bk113.1.2.1.1.2.1
  have XdX:=bk113.1.2.2.2.2.1
  have Xec:=bk109.1.2.1.1.2
  have Xek:=bk107.1.2.2.2.2.2
  have Xen:=bk113.1.1.1.2.2.1
  have Xes:=bk43.2.1.2.1.1
  have Xev:=bk49.1.2.2.1.1
  have XeB:=bk109.1.2.2.2.2.2
  have XeE:=bk113.1.2.2.2.2.2
  have XeK:=bk45.2.1.2.2.1
  have XeL:=bk65.1.2.2.2.2.2
  have XeU:=bk107.1.2.2.1.2.1
  have XeX:=bk113.1.1.2.1.2.2
  have Xfd:=bk107.2.1.2.1.1
  have Xff:=bk65.2.1.2.2.2.1
  have Xfg:=bk49.1.2.2.1.2.1
  have Xfk:=bk43.1.2.1.2.1.2
  have Xfm:=bk109.1.2.2.1.2
  have Xfp:=bk49.2.1.1.2.2.2
  have Xfv:=bk45.2.1.2.1.1
  have Xfz:=bk107.1.1.2.1.2.2
  have XfA:=bk113.2.1.2.1.1
  have XfE:=bk43.1.2.2.2.1.2
  have XfH:=bk49.1.1.2.1.2.1
  have XfK:=bk49.2.2.1.1.2.2
  have XfO:=bk107.2.1.1.1.2.1
  have XfR:=bk113.1.1.2.2.2.2
  have XfT:=bk109.1.1.2.2.2.1
  have XfX:=bk45.1.2.2.2.1
  have Xga:=bk113.1.2.2.1.2.1
  have Xgf:=bk109.1.2.2.1.1
  have Xgh:=bk107.2.2.1.1.2.2
  have Xgk:=bk113.2.1.1.2.2.2
  have Xgo:=bk43.1.2.1.2.2.1
  have Xgr:=bk49.1.2.1.1.2.1
  have XgA:=bk113.1.1.1.1.1
  have XgI:=bk113.1.2.2.2.1
  have XgN:=bk109.2.1.2.1.1
  have XgV:=bk107.1.2.2.2.1.2
  have XgY:=bk113.1.1.1.2.2.2
  have Xhd:=bk43.2.1.1.2.2.1
  have Xhf:=bk1.2.1.2.2.1.1
  have Xhg:=bk49.1.2.1.2.1
  have Xhm:=bk109.1.2.2.2.2.1
  have Xhp:=bk113.1.2.1.2.1
  have Xhv:=bk45.2.1.2.2.2.1
  have Xhw:=bk65.2.1.1.1.1
  have XhF:=bk107.1.2.2.1.2.2
  have XhI:=bk113.1.1.2.2.1
  have XhN:=bk107.2.1.2.2.2.1
  have XhQ:=bk49.1.2.2.2.2.2
  have XhU:=bk107.1.2.1.1.2.1
  have XhW:=bk109.2.1.1.2.1
  have XhZ:=bk49.2.1.1.1.2.1
  have Xif:=bk45.2.2.1.2.1
  have Xih:=bk43.2.2.1.1.2.2
  have Xij:=bk107.1.1.2.2.1.2
  have Xik:=bk113.2.1.1.2.2.1
  have Xio:=bk43.2.1.1.1.1
  have Xir:=bk49.1.1.2.1.2.2
  have Xix:=bk107.1.2.1.2.2.2
  have XiA:=bk113.1.1.2.2.2.1
  have XiG:=bk45.2.1.1.1.1
  have XiJ:=bk113.1.2.1.2.2.2
  have XiN:=bk109.1.2.1.2.2.1
  have XiP:=bk107.2.2.1.2.1.1
  have XiS:=bk113.2.1.1.1.2.1
  have Xjn:=bk45.1.2.1.2.1
  have Xjq:=bk113.1.2.2.1.2.2
  have XjE:=bk107.2.1.1.1.1
  have XjH:=bk113.1.1.1.1.2.2
  have XjM:=bk107.2.1.2.1.2.2
  have XjO:=bk65.2.1.2.2.1.1
  have XjP:=bk49.1.2.2.2.1
  have XjV:=bk109.1.2.2.2.1
  have Xke:=bk45.2.1.2.1.2.2
  have Xkh:=bk49.1.1.1.2.1
  have Xko:=bk107.1.2.2.1.1
  have Xkr:=bk113.1.1.2.1.2.1
  have Xkt:=bk45.1.1.2.2.1
  have Xkx:=bk107.2.1.2.2.1.2
  have XkA:=bk49.1.2.2.2.2.1
  have XkE:=bk107.1.2.1.1.2.2
  have XkG:=bk109.2.1.1.2.2.2
  have XkJ:=bk113.2.1.2.1.2.2
  have XkP:=bk109.2.2.1.1.1
  have XkQ:=bk1.1.1.2.1.2.1
  have XkU:=bk43.1.1.1.1.1
  have XkW:=bk65.2.2.1.2.1.1
  have XkZ:=bk65.1.2.2.1.2.2
  have Xlc:=bk45.1.1.1.1.1
  have Xlh:=bk65.1.1.1.2.1
  have Xll:=bk107.1.1.1.1.1
  have Xlm:=bk1.1.2.1.2.2.2
  have Xln:=bk65.2.1.2.2.2.2
  have Xlt:=bk109.1.1.1.1.2
  have Xly:=bk65.1.1.2.1.2.1
  have Xlz:=bk1.1.2.2.2.2.1
  have XlC:=bk107.1.1.2.1.2.1
  have XlD:=bk1.1.2.1.1.2.1
  have XlH:=bk65.2.1.2.1.2.2
  have XlP:=bk65.1.1.2.2.1.1
  have XlQ:=bk65.1.2.2.2.2.1
  have XlR:=bk1.2.2.1.1.1
  have XlU:=bk65.1.2.1.2.1.1
  have XlY:=bk65.2.1.1.2.1.2
  have Xma:=bk65.2.2.2.2.2.2
  have Xmg:=bk1.1.1.2.1.2.2
  have Xmk:=bk43.1.1.1.1.2.2
  have Xml:=bk1.1.2.1.2.1.2
  have Xmm:=bk65.2.2.1.2.2.1
  have Xmp:=bk65.1.2.2.2.1.1
  have Xmr:=bk45.1.1.1.1.2.1
  have Xmw:=bk65.1.1.1.2.2.1
  have XmA:=bk107.1.1.1.1.2.1
  have XmB:=bk1.1.2.2.1.1
  have XmC:=bk65.2.2.1.1.1
  have XmF:=bk1.2.1.2.1.2.2
  have XmI:=bk109.1.1.1.1.1
  have XmN:=bk65.1.1.2.1.2.2
  have XmO:=bk1.1.2.2.2.2.2
  have XmP:=bk1.2.2.1.2.1.2
  have XmR:=bk107.1.1.1.2.1.2
  have XmS:=bk65.1.2.1.2.1.2
  have XmW:=bk65.2.1.1.2.2.2
  have XmY:=bk1.2.2.2.2.1.2
  have Xne:=bk65.1.1.2.2.1.2
  have Xnf:=bk65.2.2.1.2.1.2
  have Xni:=bk65.1.2.2.1.2.1
  have Xnm:=bk65.2.1.1.2.2.1
  have Xno:=bk65.2.2.2.2.1.2
  have Xny:=bk43.1.1.1.2.2.1
  have Xnz:=bk1.1.2.1.1.2.2
  have XnA:=bk65.2.2.1.2.2.2
  have XnD:=bk65.1.2.1.1.2.1
  have XnG:=bk45.1.1.1.2.2.1
  have XnL:=bk65.1.1.1.1.1
  have XnP:=bk107.1.1.1.1.2.2
  have XnQ:=bk1.1.2.2.1.2.2
  have XnU:=bk1.2.1.2.1.1
  have XnX:=bk109.1.1.1.2.2.2
  have Xoc:=bk65.1.1.2.1.1
  have Xod:=bk1.2.1.1.1.1
  have Xoe:=bk1.2.2.1.1.2.2
  have Xog:=bk107.1.1.1.2.2.1
  have Xoh:=bk65.1.2.1.2.2.1
  have Xol:=bk65.2.1.2.1.1
  have Xot:=bk65.1.1.2.2.2.2
  have Xou:=bk65.2.2.1.1.2.1
  have Xox:=bk65.1.2.1.2.2.2
  have XoB:=bk65.2.1.1.1.2.1
  have XoD:=bk65.2.2.2.1.2.1
  have XoJ:=bk65.1.1.1.1.2.1
  have XoN:=bk107.1.1.1.2.1.1
  have XoO:=bk1.1.2.2.1.2.1
  have XoP:=bk65.2.2.2.1.1
  have XoV:=bk109.1.1.1.2.1
  have Xpa:=bk65.1.1.1.1.2.2
  have Xpb:=bk1.1.2.2.2.1.2
  have Xpe:=bk107.1.1.2.1.1
  have Xpf:=bk1.1.2.2.2.1.1
  have Xpj:=bk1.2.1.1.2.1.2
  have Xpm:=bk109.1.1.1.2.2.1
  have Xpr:=bk65.1.1.2.2.2.1
  have Xps:=bk65.1.2.2.2.1.2
  have Xpt:=bk1.2.2.1.2.2.2
  have Xpv:=bk107.1.1.1.2.2.2
  have Xpw:=bk65.1.2.1.1.2.2
  have XpA:=bk65.2.1.1.2.1.1
  have XpC:=bk65.2.2.2.2.2.1
  have XpI:=bk65.1.2.1.1.1
  have XpJ:=bk65.2.2.1.1.2.2
  have XpM:=bk65.1.2.2.1.1
  have XpQ:=bk65.2.1.1.1.2.2
  have XpY:=bk113.2.2.2.1.2.2
  have Xqa:=bk49.2.2.1.2.1
  have Xqb:=bk113.2.2.2.2.1.2
  have Xqd:=bk113.2.2.1.1.2.2
  have Xqg:=bk113.2.2.1.2.2.2
  have Xqj:=bk113.2.2.2.2.1.1
  have Xqm:=bk49.2.1.2.2.2.1
  have Xqn:=bk113.2.2.2.2.2.2
  have Xqq:=bk113.2.2.1.1.2.1
  have Xqt:=bk113.2.2.1.2.2.1
  have Xqw:=bk113.2.2.2.1.2.1
  have Xqz:=bk49.2.1.2.2.1
  have XqD:=bk113.2.2.1.1.1
  have XqG:=bk113.2.1.2.2.2.2
  have XqI:=bk49.2.1.2.2.2.2
  have XqJ:=bk113.2.2.2.2.2.1
  have XqL:=bk113.2.2.1.2.1
  have XqQ:=bk113.2.2.2.1.1
  have XqS:=bk49.2.2.2.1.1
  have XqT:=bk113.2.1.2.2.2.1
  have Xrb:=bk45.1.2.2.1.1
  have Xrh:=bk45.1.2.1.2.2.1
  have Xru:=bk43.1.2.1.2.2.2
  have Xrx:=bk43.1.2.1.2.1.1
  have Xrz:=bk45.1.2.2.2.2.2
  have XrE:=bk43.2.1.2.1.2.2
  have XrH:=bk45.2.1.1.1.2.1
  have XrM:=bk43.2.1.2.2.2.2
  have XrQ:=bk45.2.2.1.1.2.1
  have XrS:=bk43.2.2.1.2.1.1
  have XrW:=bk43.2.2.1.1.1
  have XrZ:=bk49.1.1.2.1.1
  have Xsm:=bk49.1.2.1.2.2.1
  have Xss:=bk43.2.1.2.2.1.2
  have Xst:=bk45.2.2.1.1.1
  have Xsu:=bk49.2.1.2.1.2.1
  have Xsz:=bk43.2.1.1.2.1.2
  have XsG:=bk1.2.1.2.2.1.2
  have XsQ:=bk43.2.1.2.2.1.1
  have XsR:=bk45.2.1.1.2.2.2
  have XsT:=bk43.2.2.1.2.1.2
  have XsW:=bk43.2.1.1.2.2.2
  have XsY:=bk45.2.2.1.1.2.2
  have Xti:=bk45.1.2.1.1.2.1
  have Xtl:=bk49.1.2.1.2.2.2
  have Xtr:=bk43.1.1.2.2.1.1
  have Xtu:=bk49.1.1.1.1.2.2
  have Xtz:=bk45.2.1.2.2.2.2
  by_cases h56 : (∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
    have u63 := (R u64 (R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62) 64)
    have u60 := (R u64 (R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62) 64)
    have u48 := (R u64 (R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62) 64)
    have good : Claims4 f s24557 := ⟨⟨⟨⟨⟨⟨XkQ,XtE,XkQ,XkQ⟩,⟨(R u96 XkR 96),(R (R (R XtF u60 60) u63 63) u124 124),(R u96 XkR 96),(R u96 XkR 96)⟩,⟨Xaa,XtG,Xaa,Xaa⟩,⟨Xab,XtH,Xab,Xab⟩⟩,⟨⟨XkS,(R (R (zp true [25,59] [32] 0 1 (by decide)) u60 60) u124 124),XkS,XkS⟩,⟨(R u92 Xac 92),XtI,(R u92 Xac 92),(R u92 Xac 92)⟩,⟨Xad,(R XtJ u16 16),Xad,Xad⟩,⟨Xae,(R XtK u95 95),Xae,Xae⟩⟩,⟨⟨XkT,(R (R (R XtL u48 48) u60 60) u124 124),XkT,XkT⟩,⟨Xaf,XtM,Xaf,Xaf⟩,⟨Xag,(R (R XtN u16 16) u95 95),Xag,Xag⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨XkU,(R (R XtO u48 48) u78 78),XkU,XkU⟩,⟨(R Xah u120 120),XtP,(R Xah u120 120),(R Xah u120 120)⟩,⟨Xai,(R XtQ u16 16),Xai,Xai⟩,XtR⟩⟩,⟨⟨⟨(R u65 XkV 65),XtS,(R u65 XkV 65),(R u65 XkV 65)⟩,⟨Xaj,(R (R XtT u60 60) u124 124),Xaj,Xaj⟩,⟨Xak,(R (R XtU u16 16) u95 95),Xak,Xak⟩,⟨Xal,XtV,Xal,Xal⟩⟩,⟨⟨XkW,(zp true [7,11,26] [] 0 0 (by decide)),XkW,XkW⟩,⟨Xam,XtW,Xam,Xam⟩,⟨Xan,XtX,Xan,Xan⟩,⟨(R (R Xao u120 120) u124 124),XtY,(R (R Xao u120 120) u124 124),(R (R Xao u120 120) u124 124)⟩⟩,⟨⟨(R XkX u16 16),(R XtZ u63 63),(R XkX u16 16),(R XkX u16 16)⟩,⟨Xap,(R (R Xua u16 16) u95 95),Xap,Xap⟩,⟨Xaq,Xub,Xaq,Xaq⟩,XpY⟩,⟨⟨(R XkY u28 28),(R (R Xuc u60 60) u124 124),(R XkY u28 28),(R XkY u28 28)⟩,⟨Xar,(R Xud u95 95),Xar,Xar⟩,⟨Xas,(R (R Xue u16 16) u95 95),Xas,Xas⟩,Xuf⟩⟩,⟨⟨⟨XkZ,Xug,XkZ,XkZ⟩,⟨Xat,(R (R Xuh u60 60) u124 124),Xat,Xat⟩,⟨(R (R Xau u78 78) u126 126),Xui,(R (R Xau u78 78) u126 126),(R (R Xau u78 78) u126 126)⟩,⟨Xav,Xuj,Xav,Xav⟩⟩,⟨⟨Xla,Xuk,Xla,Xla⟩,⟨Xaw,Xul,Xaw,Xaw⟩,⟨Xax,Xum,Xax,Xax⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Xlb,(R (zp true [11,35,62] [] 0 0 (by decide)) u63 63),Xlb,Xlb⟩,⟨Xay,(R Xun u95 95),Xay,Xay⟩,⟨Xaz,(zp false [9,53,54] [] 0 0 (by decide)),Xaz,Xaz⟩,Xuo⟩,⟨⟨Xlc,(R Xup u63 63),Xlc,Xlc⟩,⟨XaA,(R Xuq u95 95),XaA,XaA⟩,⟨XaB,Xur,XaB,XaB⟩,Xus⟩⟩,⟨⟨⟨Xld,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u60 60) u78 78) u124 124),Xld,Xld⟩,⟨XaC,(R (R (R Xut u48 48) u60 60) u124 124),XaC,XaC⟩,⟨XaD,(zp false [5,6,20] [] 0 0 (by decide)),XaD,XaD⟩,⟨XaE,Xuu,XaE,XaE⟩⟩,⟨⟨Xle,(R (R Xuv u60 60) u124 124),Xle,Xle⟩,⟨XaF,Xuw,XaF,XaF⟩,⟨XaG,Xux,XaG,XaG⟩,XpZ⟩,⟨⟨Xlf,(R (R Xuy u63 63) u78 78),Xlf,Xlf⟩,⟨(R u56 XqU 56),Xuz,(R u56 XqU 56),(R u56 XqU 56)⟩,⟨(R u109 XaH 109),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),(R u109 XaH 109),(R u109 XaH 109)⟩,(R u64 (R u62 XuA 62) 64)⟩,⟨⟨Xlg,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u124 124),Xlg,Xlg⟩,⟨(R u92 XaI 92),(R XuB u95 95),(R u92 XaI 92),(R u92 XaI 92)⟩,⟨XaJ,(zp false [17,23,39] [] 0 0 (by decide)),XaJ,XaJ⟩,XuC⟩⟩⟩,⟨⟨⟨⟨Xlh,XuD,Xlh,Xlh⟩,⟨(R u96 Xli 96),(R XuE u63 63),(R u96 Xli 96),(R u96 Xli 96)⟩,⟨XaK,XuF,XaK,XaK⟩,⟨(R u45 XaL 45),XuG,(R u45 XaL 45),(R u45 XaL 45)⟩⟩,⟨⟨Xlj,(R (R (zp true [26,59] [32] 0 1 (by decide)) u60 60) u124 124),Xlj,Xlj⟩,⟨XaM,XuH,XaM,XaM⟩,⟨XaN,XuI,XaN,XaN⟩,⟨XaO,XuJ,XaO,XaO⟩⟩,⟨⟨Xlk,XuK,Xlk,Xlk⟩,⟨XaP,XuL,XaP,XaP⟩,⟨XaQ,(R XuM u16 16),XaQ,XaQ⟩,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64)⟩,⟨⟨Xll,(R (R (R XuN u60 60) u78 78) u124 124),Xll,Xll⟩,⟨XaR,(R XuO u95 95),XaR,XaR⟩,⟨XaS,(R XuP u16 16),XaS,XaS⟩,XuQ⟩⟩,⟨⟨⟨Xlm,XuR,Xlm,Xlm⟩,⟨XaT,XuS,XaT,XaT⟩,⟨XaU,XuT,XaU,XaU⟩,⟨XaV,XuU,XaV,XaV⟩⟩,⟨⟨Xln,XuV,Xln,Xln⟩,⟨XaW,XuW,XaW,XaW⟩,⟨XaX,XuX,XaX,XaX⟩,Xqa⟩,⟨⟨Xlo,(zp true [11,22,25] [] 0 0 (by decide)),Xlo,Xlo⟩,⟨XaY,(R XuY u16 16),XaY,XaY⟩,⟨XaZ,XuZ,XaZ,XaZ⟩,Xqb⟩,⟨⟨Xlp,(R (R Xva u60 60) u124 124),Xlp,Xlp⟩,⟨Xba,Xvb,Xba,Xba⟩,⟨Xbb,(R (R Xvc u16 16) u95 95),Xbb,Xbb⟩,Xvd⟩⟩,⟨⟨⟨Xlq,Xve,Xlq,Xlq⟩,⟨Xbc,(R (R Xvf u60 60) u124 124),Xbc,Xbc⟩,⟨Xbd,(R Xvg u95 95),Xbd,Xbd⟩,⟨Xbe,Xvh,Xbe,Xbe⟩⟩,⟨⟨Xlr,Xvi,Xlr,Xlr⟩,⟨Xbf,Xvj,Xbf,Xbf⟩,⟨Xbg,Xvk,Xbg,Xbg⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56)⟩,⟨⟨Xls,(R (R Xvl u60 60) u124 124),Xls,Xls⟩,⟨Xbh,Xvm,Xbh,Xbh⟩,⟨Xbi,(R Xvn u16 16),Xbi,Xbi⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Xlt,(R (R Xvp u60 60) u124 124),Xlt,Xlt⟩,⟨(R u92 Xbj 92),Xvq,(R u92 Xbj 92),(R u92 Xbj 92)⟩,⟨Xbk,Xvr,Xbk,Xbk⟩,Xvs⟩⟩,⟨⟨⟨Xlu,(zp true [14,26] [16] 1 0 (by decide)),Xlu,Xlu⟩,⟨Xbl,(R (R (R Xvt u48 48) u60 60) u124 124),Xbl,Xbl⟩,⟨Xbm,Xvu,Xbm,Xbm⟩,⟨Xbn,Xvv,Xbn,Xbn⟩⟩,⟨⟨Xlv,Xvw,Xlv,Xlv⟩,⟨Xbo,(R Xvx u16 16),Xbo,Xbo⟩,⟨Xbp,Xvy,Xbp,Xbp⟩,(R Xqc u120 120)⟩,⟨⟨Xlw,(R (R (R Xvz u60 60) u78 78) u124 124),Xlw,Xlw⟩,⟨Xbq,XvA,Xbq,Xbq⟩,⟨Xbr,(R XvB u16 16),Xbr,Xbr⟩,(R XvC u128 128)⟩,⟨⟨(R Xlx u16 16),(R (R XvD u60 60) u124 124),(R Xlx u16 16),(R Xlx u16 16)⟩,⟨(R Xbs u95 95),XvE,(R Xbs u95 95),(R Xbs u95 95)⟩,⟨Xbt,XvF,Xbt,Xbt⟩,XvG⟩⟩⟩,⟨⟨⟨⟨Xly,XvH,Xly,Xly⟩,⟨(R u49 Xlz 49),(R (R XvI u60 60) u124 124),(R u49 Xlz 49),(R u49 Xlz 49)⟩,⟨XqV,(R XvJ u16 16),XqV,XqV⟩,⟨(R u109 Xbu 109),XvK,(R u109 Xbu 109),(R u109 Xbu 109)⟩⟩,⟨⟨XlA,(R (R XvL u60 60) u124 124),XlA,XlA⟩,⟨Xbv,XvM,Xbv,Xbv⟩,⟨XqW,XvN,XqW,XqW⟩,⟨Xbw,XvO,Xbw,Xbw⟩⟩,⟨⟨XlB,(R XvP u48 48),XlB,XlB⟩,⟨Xbx,(R XvQ u16 16),Xbx,Xbx⟩,⟨Xby,XvR,Xby,Xby⟩,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64)⟩,⟨⟨XlC,(R (R (R (R XvS u60 60) u63 63) u78 78) u124 124),XlC,XlC⟩,⟨Xbz,XvT,Xbz,Xbz⟩,⟨XbA,(R XvU u16 16),XbA,XbA⟩,XvV⟩⟩,⟨⟨⟨XlD,XvW,XlD,XlD⟩,⟨XbB,(R (R (R XvX u48 48) u60 60) u124 124),XbB,XbB⟩,⟨(R u62 XbC 62),XvY,(R u62 XbC 62),(R u62 XbC 62)⟩,⟨XbD,(zp false [20,23,39] [] 0 0 (by decide)),XbD,XbD⟩⟩,⟨⟨XlE,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),XlE,XlE⟩,⟨XbE,XvZ,XbE,XbE⟩,⟨XbF,Xwa,XbF,XbF⟩,Xqd⟩,⟨⟨XlF,(R (R Xwb u60 60) u124 124),XlF,XlF⟩,⟨XbG,Xwc,XbG,XbG⟩,⟨XbH,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),XbH,XbH⟩,(R u62 Xwd 62)⟩,⟨⟨(R u92 XlG 92),(R (R (R Xwe u48 48) u60 60) u124 124),(R u92 XlG 92),(R u92 XlG 92)⟩,⟨XbI,(R Xwf u95 95),XbI,XbI⟩,⟨XbJ,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),XbJ,XbJ⟩,Xwg⟩⟩,⟨⟨⟨XlH,(R (R (zp true [7,59] [32] 0 1 (by decide)) u60 60) u124 124),XlH,XlH⟩,⟨XbK,(R (R (R Xwh u48 48) u60 60) u124 124),XbK,XbK⟩,⟨(R u96 (R u92 XbL 92) 96),Xwi,(R u96 (R u92 XbL 92) 96),(R u96 (R u92 XbL 92) 96)⟩,⟨XbM,Xwj,XbM,XbM⟩⟩,⟨⟨XlI,(R Xwk u63 63),XlI,XlI⟩,⟨XbN,Xwl,XbN,XbN⟩,⟨XbO,(R Xwm u16 16),XbO,XbO⟩,(R (R Xqe u120 120) u126 126)⟩,⟨⟨XlJ,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),XlJ,XlJ⟩,⟨XbP,(zp false [17,54] [46] 0 1 (by decide)),XbP,XbP⟩,⟨(R XbQ u120 120),(R Xwn u16 16),(R XbQ u120 120),(R XbQ u120 120)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R XlK u78 78),(R (R Xwp u60 60) u124 124),(R XlK u78 78),(R XlK u78 78)⟩,⟨XbR,Xwq,XbR,XbR⟩,⟨(R u45 XbS 45),(zp false [17,20,39] [] 0 0 (by decide)),(R u45 XbS 45),(R u45 XbS 45)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨XlL,(zp true [22,25] [16] 1 0 (by decide)),XlL,XlL⟩,⟨XbT,(R (R (R Xwr u48 48) u60 60) u124 124),XbT,XbT⟩,⟨XbU,Xws,XbU,XbU⟩,⟨XbV,Xwt,XbV,XbV⟩⟩,⟨⟨XlM,(zp true [7,35,37] [] 0 0 (by decide)),XlM,XlM⟩,⟨XbW,Xwu,XbW,XbW⟩,⟨XbX,Xwv,XbX,XbX⟩,(R Xqf u120 120)⟩,⟨⟨XlN,(R (R Xww u63 63) u78 78),XlN,XlN⟩,⟨(R XbY u32 32),Xwx,(R XbY u32 32),(R XbY u32 32)⟩,⟨XbZ,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),XbZ,XbZ⟩,(R Xwy u95 95)⟩,⟨⟨XlO,(zp true [21,37,38] [] 0 0 (by decide)),XlO,XlO⟩,⟨(R u96 (R u92 Xca 92) 96),(zp false [39,54] [46] 0 1 (by decide)),(R u96 (R u92 Xca 92) 96),(R u96 (R u92 Xca 92) 96)⟩,⟨Xcb,(R Xwz u95 95),Xcb,Xcb⟩,XwA⟩⟩⟩,⟨⟨⟨⟨XlP,XwB,XlP,XlP⟩,⟨(R u113 XlQ 113),(R XwC u63 63),(R u113 XlQ 113),(R u113 XlQ 113)⟩,⟨(R Xcc u95 95),(R XwD u16 16),(R Xcc u95 95),(R Xcc u95 95)⟩,⟨(R Xcd u128 128),XwE,(R Xcd u128 128),(R Xcd u128 128)⟩⟩,⟨⟨XlR,(R (R (R XwF u48 48) u60 60) u124 124),XlR,XlR⟩,⟨Xce,XwG,Xce,Xce⟩,⟨Xcf,XwH,Xcf,Xcf⟩,⟨(R (R Xcg u120 120) u124 124),XwI,(R (R Xcg u120 120) u124 124),(R (R Xcg u120 120) u124 124)⟩⟩,⟨⟨XlS,XwJ,XlS,XlS⟩,⟨Xch,(R XwK u16 16),Xch,Xch⟩,⟨Xci,XwL,Xci,Xci⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨XlT,(R (R XwM u60 60) u124 124),XlT,XlT⟩,⟨Xcj,XwN,Xcj,Xcj⟩,⟨Xck,(R XwO u16 16),Xck,Xck⟩,XwP⟩⟩,⟨⟨⟨XlU,XwQ,XlU,XlU⟩,⟨Xcl,(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),Xcl,Xcl⟩,⟨(R u96 Xcm 96),XwR,(R u96 Xcm 96),(R u96 Xcm 96)⟩,⟨Xcn,XwS,Xcn,Xcn⟩⟩,⟨⟨XlV,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),XlV,XlV⟩,⟨Xco,XwT,Xco,Xco⟩,⟨Xcp,XwU,Xcp,Xcp⟩,Xqg⟩,⟨⟨XlW,(R (R XwV u60 60) u124 124),XlW,XlW⟩,⟨Xcq,XwW,Xcq,Xcq⟩,⟨(R u56 XqX 56),(R XwX u95 95),(R u56 XqX 56),(R u56 XqX 56)⟩,(R (R XwY u124 124) u126 126)⟩,⟨⟨XlX,(R XwZ u63 63),XlX,XlX⟩,⟨(R u92 Xcr 92),Xxa,(R u92 Xcr 92),(R u92 Xcr 92)⟩,⟨Xcs,(R Xxb u16 16),Xcs,Xcs⟩,Xxc⟩⟩,⟨⟨⟨XlY,(R Xxd u48 48),XlY,XlY⟩,⟨Xct,(R (R Xxe u60 60) u124 124),Xct,Xct⟩,⟨(R u113 Xcu 113),(zp false [3,53,54] [] 0 0 (by decide)),(R u113 Xcu 113),(R u113 Xcu 113)⟩,⟨Xcv,Xxf,Xcv,Xcv⟩⟩,⟨⟨XlZ,Xxg,XlZ,XlZ⟩,⟨Xcw,Xxh,Xcw,Xcw⟩,⟨Xcx,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Xcx,Xcx⟩,(R Xqh u126 126)⟩,⟨⟨Xma,(R Xxi u78 78),Xma,Xma⟩,⟨(R Xcy u95 95),Xxj,(R Xcy u95 95),(R Xcy u95 95)⟩,⟨(R u45 Xcz 45),(R Xxk u16 16),(R u45 Xcz 45),(R u45 Xcz 45)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R Xmb u16 16),(R Xxm u63 63),(R Xmb u16 16),(R Xmb u16 16)⟩,⟨XcA,(R Xxn u95 95),XcA,XcA⟩,⟨XcB,Xxo,XcB,XcB⟩,Xxp⟩⟩,⟨⟨⟨Xmc,(zp true [25,26] [16] 1 0 (by decide)),Xmc,Xmc⟩,⟨XcC,(R (R (R (R Xxq u48 48) u60 60) u63 63) u124 124),XcC,XcC⟩,⟨XcD,(R Xxr u16 16),XcD,XcD⟩,⟨XcE,Xxs,XcE,XcE⟩⟩,⟨⟨Xmd,(R (zp true [7,35,62] [] 0 0 (by decide)) u63 63),Xmd,Xmd⟩,⟨XcF,(R Xxt u95 95),XcF,XcF⟩,⟨XcG,(R Xxu u16 16),XcG,XcG⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨(R Xme u78 78),(R Xxv u78 78),(R Xme u78 78),(R Xme u78 78)⟩,⟨(R u96 XcH 96),Xxw,(R u96 XcH 96),(R u96 XcH 96)⟩,⟨XcI,(R Xxx u16 16),XcI,XcI⟩,Xqi⟩,⟨⟨(R Xmf u95 95),(R Xxy u63 63),(R Xmf u95 95),(R Xmf u95 95)⟩,⟨(R (R u92 XcJ 92) u124 124),Xxz,(R (R u92 XcJ 92) u124 124),(R (R u92 XcJ 92) u124 124)⟩,⟨(R u62 XcK 62),XxA,(R u62 XcK 62),(R u62 XcK 62)⟩,XqY⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xmg,XxB,Xmg,Xmg⟩,⟨(R u96 Xmh 96),XxC,(R u96 Xmh 96),(R u96 Xmh 96)⟩,⟨XcL,XxD,XcL,XcL⟩,⟨XcM,XxE,XcM,XcM⟩⟩,⟨⟨Xmi,(zp true [26,41] [16] 1 0 (by decide)),Xmi,Xmi⟩,⟨(R u92 XcN 92),XxF,(R u92 XcN 92),(R u92 XcN 92)⟩,⟨XcO,(R XxG u16 16),XcO,XcO⟩,⟨XcP,(R XxH u95 95),XcP,XcP⟩⟩,⟨⟨Xmj,(R (R (R XxI u60 60) u63 63) u124 124),Xmj,Xmj⟩,⟨XcQ,XxJ,XcQ,XcQ⟩,⟨XcR,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),XcR,XcR⟩,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64)⟩,⟨⟨Xmk,(R (R (R XxK u60 60) u78 78) u124 124),Xmk,Xmk⟩,⟨XcS,XxL,XcS,XcS⟩,⟨XcT,(R XxM u16 16),XcT,XcT⟩,XxN⟩⟩,⟨⟨⟨Xml,XxO,Xml,Xml⟩,⟨XcU,(R XxP u48 48),XcU,XcU⟩,⟨XcV,(R XxQ u16 16),XcV,XcV⟩,⟨XcW,(R XxR u95 95),XcW,XcW⟩⟩,⟨⟨Xmm,XxS,Xmm,Xmm⟩,⟨XcX,XxT,XcX,XcX⟩,⟨XcY,(zp false [5,20,51] [] 0 0 (by decide)),XcY,XcY⟩,⟨XcZ,(zp false [51,54,57] [] 0 0 (by decide)),XcZ,XcZ⟩⟩,⟨⟨(R Xmn u16 16),XxU,(R Xmn u16 16),(R Xmn u16 16)⟩,⟨Xda,(R (R XxV u16 16) u95 95),Xda,Xda⟩,⟨Xdb,XxW,Xdb,Xdb⟩,Xqj⟩,⟨⟨(R (R Xmo u16 16) u28 28),XxX,(R (R Xmo u16 16) u28 28),(R (R Xmo u16 16) u28 28)⟩,⟨Xdc,XxY,Xdc,Xdc⟩,⟨Xdd,(R (R XxZ u16 16) u95 95),Xdd,Xdd⟩,Xya⟩⟩,⟨⟨⟨Xmp,Xyb,Xmp,Xmp⟩,⟨Xde,(R (R Xyc u60 60) u124 124),Xde,Xde⟩,⟨Xdf,(R Xyd u95 95),Xdf,Xdf⟩,⟨Xdg,Xye,Xdg,Xdg⟩⟩,⟨⟨XqZ,Xyf,XqZ,XqZ⟩,⟨Xdh,Xyg,Xdh,Xdh⟩,⟨Xdi,Xyh,Xdi,Xdi⟩,Xqk⟩,⟨⟨Xmq,(R (R Xyi u60 60) u124 124),Xmq,Xmq⟩,⟨Xdj,Xyj,Xdj,Xdj⟩,⟨Xdk,(zp false [9,53,57] [] 0 0 (by decide)),Xdk,Xdk⟩,bk107.2.2.2.1.1⟩,⟨⟨Xmr,Xyl,Xmr,Xmr⟩,⟨(R u92 Xdl 92),Xym,(R u92 Xdl 92),(R u92 Xdl 92)⟩,⟨(R Xdm u124 124),Xyn,(R Xdm u124 124),(R Xdm u124 124)⟩,Xyo⟩⟩,⟨⟨⟨Xms,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u60 60) u78 78) u124 124),Xms,Xms⟩,⟨Xdn,(R (R (R Xyp u60 60) u63 63) u124 124),Xdn,Xdn⟩,⟨Xdo,Xyq,Xdo,Xdo⟩,⟨Xdp,(R (zp false [23,30,54] [] 0 0 (by decide)) u95 95),Xdp,Xdp⟩⟩,⟨⟨Xmt,Xyr,Xmt,Xmt⟩,⟨Xdq,Xys,Xdq,Xdq⟩,⟨Xdr,Xyt,Xdr,Xdr⟩,Xql⟩,⟨⟨Xmu,(R Xyu u78 78),Xmu,Xmu⟩,⟨Xds,Xyv,Xds,Xds⟩,⟨(R u109 Xdt 109),(R Xyw u16 16),(R u109 Xdt 109),(R u109 Xdt 109)⟩,(R u62 Xyx 62)⟩,⟨⟨(R Xmv u16 16),(R (R Xyy u60 60) u124 124),(R Xmv u16 16),(R Xmv u16 16)⟩,⟨(R u92 Xdu 92),(R Xyz u95 95),(R u92 Xdu 92),(R u92 Xdu 92)⟩,⟨Xdv,XyA,Xdv,Xdv⟩,XyB⟩⟩⟩,⟨⟨⟨⟨Xmw,XyC,Xmw,Xmw⟩,⟨(R u96 Xmx 96),(R (R XyD u60 60) u124 124),(R u96 Xmx 96),(R u96 Xmx 96)⟩,⟨Xdw,XyE,Xdw,Xdw⟩,⟨(R u109 Xdx 109),XyF,(R u109 Xdx 109),(R u109 Xdx 109)⟩⟩,⟨⟨Xmy,(R (R XyG u60 60) u124 124),Xmy,Xmy⟩,⟨Xdy,XyH,Xdy,Xdy⟩,⟨Xdz,XyI,Xdz,Xdz⟩,⟨XdA,XyJ,XdA,XdA⟩⟩,⟨⟨Xmz,(zp true [11,14,22] [] 0 0 (by decide)),Xmz,Xmz⟩,⟨XdB,XyK,XdB,XdB⟩,⟨XdC,XyL,XdC,XdC⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨XmA,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78),XmA,XmA⟩,⟨XdD,XyM,XdD,XdD⟩,⟨XdE,(R XyN u16 16),XdE,XdE⟩,XyO⟩⟩,⟨⟨⟨XmB,XyP,XmB,XmB⟩,⟨XdF,(R (R XyQ u60 60) u124 124),XdF,XdF⟩,⟨(R u62 XdG 62),XyR,(R u62 XdG 62),(R u62 XdG 62)⟩,⟨XdH,XyS,XdH,XdH⟩⟩,⟨⟨XmC,(R (zp true [7,11,47] [] 0 0 (by decide)) u48 48),XmC,XmC⟩,⟨XdI,XyT,XdI,XdI⟩,⟨XdJ,XyU,XdJ,XdJ⟩,Xqm⟩,⟨⟨XmD,(zp true [11,22,26] [] 0 0 (by decide)),XmD,XmD⟩,⟨XdK,(R XyV u16 16),XdK,XdK⟩,⟨(R u56 Xra 56),XyW,(R u56 Xra 56),(R u56 Xra 56)⟩,Xqn⟩,⟨⟨(R u92 XmE 92),(R (R XyX u60 60) u124 124),(R u92 XmE 92),(R u92 XmE 92)⟩,⟨XdL,XyY,XdL,XdL⟩,⟨XdM,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),XdM,XdM⟩,XyZ⟩⟩,⟨⟨⟨XmF,(zp true [7,14] [32] 0 1 (by decide)),XmF,XmF⟩,⟨XdN,(R (R Xza u60 60) u124 124),XdN,XdN⟩,⟨(R u96 (R u92 XdO 92) 96),Xzb,(R u96 (R u92 XdO 92) 96),(R u96 (R u92 XdO 92) 96)⟩,⟨XdP,(zp false [20,53,54] [] 0 0 (by decide)),XdP,XdP⟩⟩,⟨⟨XmG,Xzc,XmG,XmG⟩,⟨XdQ,Xzd,XdQ,XdQ⟩,⟨XdR,(zp false [5,53,54] [] 0 0 (by decide)),XdR,XdR⟩,(R u62 Xqo 62)⟩,⟨⟨XmH,(R (R (R Xze u48 48) u60 60) u124 124),XmH,XmH⟩,⟨XdS,Xzf,XdS,XdS⟩,⟨XdT,(R Xzg u16 16),XdT,XdT⟩,(R Xzh u124 124)⟩,⟨⟨XmI,(R (zp true [19,35,62] [] 0 0 (by decide)) u63 63),XmI,XmI⟩,⟨(R u92 XdU 92),Xzi,(R u92 XdU 92),(R u92 XdU 92)⟩,⟨Xrb,Xzj,Xrb,Xrb⟩,Xzk⟩⟩,⟨⟨⟨XmJ,(R Xzl u48 48),XmJ,XmJ⟩,⟨XdV,(R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),XdV,XdV⟩,⟨XdW,Xzm,XdW,XdW⟩,⟨XdX,(zp false [23,51,54] [] 0 0 (by decide)),XdX,XdX⟩⟩,⟨⟨XmK,Xzn,XmK,XmK⟩,⟨XdY,Xzo,XdY,XdY⟩,⟨XdZ,Xzp,XdZ,XdZ⟩,(R Xqp u120 120)⟩,⟨⟨XmL,(R (R Xzq u63 63) u78 78),XmL,XmL⟩,⟨(R u56 Xrc 56),Xzr,(R u56 Xrc 56),(R u56 Xrc 56)⟩,⟨Xea,(R Xzs u16 16),Xea,Xea⟩,(R (R Xzt u95 95) u128 128)⟩,⟨⟨XmM,(R Xzu u63 63),XmM,XmM⟩,⟨(R u96 (R u92 Xeb 92) 96),Xzv,(R u96 (R u92 Xeb 92) 96),(R u96 (R u92 Xeb 92) 96)⟩,⟨Xec,Xzw,Xec,Xec⟩,Xzx⟩⟩⟩,⟨⟨⟨⟨XmN,Xzy,XmN,XmN⟩,⟨(R u49 XmO 49),(R (zp true [22,37,47] [] 0 0 (by decide)) u48 48),(R u49 XmO 49),(R u49 XmO 49)⟩,⟨Xed,Xzz,Xed,Xed⟩,⟨Xee,(zp false [18,23,53] [] 0 0 (by decide)),Xee,Xee⟩⟩,⟨⟨XmP,(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),XmP,XmP⟩,⟨(R u92 Xef 92),XzA,(R u92 Xef 92),(R u92 Xef 92)⟩,⟨Xeg,XzB,Xeg,Xeg⟩,⟨(R u56 Xrd 56),XzC,(R u56 Xrd 56),(R u56 Xrd 56)⟩⟩,⟨⟨XmQ,(R (R XzD u60 60) u124 124),XmQ,XmQ⟩,⟨Xeh,(R XzE u16 16),Xeh,Xeh⟩,⟨Xei,XzF,Xei,Xei⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨XmR,(R (R XzG u60 60) u124 124),XmR,XmR⟩,⟨Xej,XzH,Xej,Xej⟩,⟨Xek,(R (R XzI u16 16) u95 95),Xek,Xek⟩,XzJ⟩⟩,⟨⟨⟨XmS,Xqi,XmS,XmS⟩,⟨Xel,(R (R XzK u48 48) u63 63),Xel,Xel⟩,⟨(R u62 Xem 62),XzL,(R u62 Xem 62),(R u62 Xem 62)⟩,⟨Xen,XzM,Xen,Xen⟩⟩,⟨⟨XmT,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),XmT,XmT⟩,⟨Xeo,XzN,Xeo,Xeo⟩,⟨Xep,XzO,Xep,Xep⟩,Xqq⟩,⟨⟨XmU,(R XzP u48 48),XmU,XmU⟩,⟨Xeq,(zp false [17,20] [46] 0 1 (by decide)),Xeq,Xeq⟩,⟨(R u56 Xre 56),XzQ,(R u56 Xre 56),(R u56 Xre 56)⟩,(R u62 XzR 62)⟩,⟨⟨(R u92 XmV 92),(R (R (R XzS u60 60) u63 63) u124 124),(R u92 XmV 92),(R u92 XmV 92)⟩,⟨(R Xer u28 28),XzT,(R Xer u28 28),(R Xer u28 28)⟩,⟨Xes,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Xes,Xes⟩,XzU⟩⟩,⟨⟨⟨XmW,XzV,XmW,XmW⟩,⟨Xet,(R (R XzW u48 48) u63 63),Xet,Xet⟩,⟨(R (R u96 (R Xeu u95 95) 96) u128 128),XzX,(R (R u96 (R Xeu u95 95) 96) u128 128),(R (R u96 (R Xeu u95 95) 96) u128 128)⟩,⟨Xev,XzY,Xev,Xev⟩⟩,⟨⟨(R XmX u78 78),XzZ,(R XmX u78 78),(R XmX u78 78)⟩,⟨Xew,XAa,Xew,Xew⟩,⟨Xex,(R XAb u16 16),Xex,Xex⟩,(R (R Xqr u120 120) u126 126)⟩,⟨⟨XmY,(R (R XAc u48 48) u78 78),XmY,XmY⟩,⟨(R Xey u95 95),XAd,(R Xey u95 95),(R Xey u95 95)⟩,⟨(R Xez u120 120),(R XAe u16 16),(R Xez u120 120),(R Xez u120 120)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨XmZ,(R XAg u63 63),XmZ,XmZ⟩,⟨XeA,XAh,XeA,XeA⟩,⟨XeB,(zp false [17,20,51] [] 0 0 (by decide)),XeB,XeB⟩,XAi⟩⟩,⟨⟨⟨Xna,(zp true [22,26] [16] 1 0 (by decide)),Xna,Xna⟩,⟨XeC,(R (R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),XeC,XeC⟩,⟨XeD,(R XAj u16 16),XeD,XeD⟩,⟨XeE,(R XAk u95 95),XeE,XeE⟩⟩,⟨⟨Xnb,(zp true [7,35,38] [] 0 0 (by decide)),Xnb,Xnb⟩,⟨XeF,XAl,XeF,XeF⟩,⟨XeG,(zp false [6,51,53] [] 0 0 (by decide)),XeG,XeG⟩,Xqs⟩,⟨⟨Xnc,(R XAm u78 78),Xnc,Xnc⟩,⟨(R u96 XeH 96),XAn,(R u96 XeH 96),(R u96 XeH 96)⟩,⟨XeI,(R XAo u16 16),XeI,XeI⟩,XAp⟩,⟨⟨Xnd,XAq,Xnd,Xnd⟩,⟨(R u96 (R u92 XeJ 92) 96),XAr,(R u96 (R u92 XeJ 92) 96),(R u96 (R u92 XeJ 92) 96)⟩,⟨XeK,XAs,XeK,XeK⟩,XAt⟩⟩⟩,⟨⟨⟨⟨Xne,XAu,Xne,Xne⟩,⟨(R u113 XeL 113),(R (R XAv u60 60) u124 124),(R u113 XeL 113),(R u113 XeL 113)⟩,⟨(R XeM u95 95),(R XAw u16 16),(R XeM u95 95),(R XeM u95 95)⟩,⟨(R XeN u128 128),XAx,(R XeN u128 128),(R XeN u128 128)⟩⟩,⟨⟨Xnf,(R (R (R XAy u48 48) u60 60) u124 124),Xnf,Xnf⟩,⟨XeO,XAz,XeO,XeO⟩,⟨XeP,XAA,XeP,XeP⟩,⟨(R XeQ u120 120),XAB,(R XeQ u120 120),(R XeQ u120 120)⟩⟩,⟨⟨Xng,(zp true [11,19,37] [] 0 0 (by decide)),Xng,Xng⟩,⟨XeR,(R XAC u16 16),XeR,XeR⟩,⟨XeS,XAD,XeS,XeS⟩,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64)⟩,⟨⟨(R (R Xnh u16 16) u28 28),(R (R XAE u60 60) u124 124),(R (R Xnh u16 16) u28 28),(R (R Xnh u16 16) u28 28)⟩,⟨XeT,XAF,XeT,XeT⟩,⟨XeU,(R XAG u16 16),XeU,XeU⟩,XAH⟩⟩,⟨⟨⟨Xni,Xrf,Xni,Xni⟩,⟨XeV,(R XAI u48 48),XeV,XeV⟩,⟨(R u96 XeW 96),(zp false [3,18,53] [] 0 0 (by decide)),(R u96 XeW 96),(R u96 XeW 96)⟩,⟨XeX,(R XAJ u95 95),XeX,XeX⟩⟩,⟨⟨Xnj,(R (R (R XAK u60 60) u78 78) u124 124),Xnj,Xnj⟩,⟨XeY,XAL,XeY,XeY⟩,⟨XeZ,XAM,XeZ,XeZ⟩,Xqt⟩,⟨⟨Xnk,(zp true [11,35,38] [] 0 0 (by decide)),Xnk,Xnk⟩,⟨Xfa,XAN,Xfa,Xfa⟩,⟨Xfb,XAO,Xfb,Xfb⟩,(R (R XAP u124 124) u126 126)⟩,⟨⟨(R u92 Xnl 92),(zp true [19,25,35] [] 0 0 (by decide)),(R u92 Xnl 92),(R u92 Xnl 92)⟩,⟨(R u92 Xfc 92),XAQ,(R u92 Xfc 92),(R u92 Xfc 92)⟩,⟨Xfd,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Xfd,Xfd⟩,XAR⟩⟩,⟨⟨⟨Xnm,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124),Xnm,Xnm⟩,⟨Xfe,(R (R XAS u60 60) u124 124),Xfe,Xfe⟩,⟨(R u113 Xff 113),XAT,(R u113 Xff 113),(R u113 Xff 113)⟩,⟨Xfg,XAU,Xfg,Xfg⟩⟩,⟨⟨Xnn,(R XAV u48 48),Xnn,Xnn⟩,⟨Xfh,XAW,Xfh,Xfh⟩,⟨Xfi,XAX,Xfi,Xfi⟩,(R (R Xqu u120 120) u126 126)⟩,⟨⟨Xno,(R XAY u78 78),Xno,Xno⟩,⟨(R Xfj u95 95),XAZ,(R Xfj u95 95),(R Xfj u95 95)⟩,⟨(R u45 Xfk 45),(R XBa u16 16),(R u45 Xfk 45),(R u45 Xfk 45)⟩,(R XBb u126 126)⟩,⟨⟨(R Xnp u16 16),(R (R (R XBc u48 48) u60 60) u124 124),(R Xnp u16 16),(R Xnp u16 16)⟩,⟨Xfl,(R XBd u95 95),Xfl,Xfl⟩,⟨Xfm,XBe,Xfm,Xfm⟩,XBf⟩⟩,⟨⟨⟨Xnq,XBg,Xnq,Xnq⟩,⟨(R u92 Xfn 92),XBh,(R u92 Xfn 92),(R u92 Xfn 92)⟩,⟨Xfo,(R XBi u16 16),Xfo,Xfo⟩,⟨Xfp,XBj,Xfp,Xfp⟩⟩,⟨⟨Xnr,(zp true [7,37,38] [] 0 0 (by decide)),Xnr,Xnr⟩,⟨Xfq,(R XBk u95 95),Xfq,Xfq⟩,⟨Xfr,(R XBl u16 16),Xfr,Xfr⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨(R Xns u78 78),(R (R (R XBm u60 60) u78 78) u124 124),(R Xns u78 78),(R Xns u78 78)⟩,⟨(R u96 Xfs 96),XBn,(R u96 Xfs 96),(R u96 Xfs 96)⟩,⟨Xft,(R XBo u16 16),Xft,Xft⟩,XBp⟩,⟨⟨(R Xnt u95 95),(R (R XBq u60 60) u124 124),(R Xnt u95 95),(R Xnt u95 95)⟩,⟨Xfu,XBr,Xfu,Xfu⟩,⟨Xfv,XBs,Xfv,Xfv⟩,Xqv⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xnu 1),XBt,(R u1 Xnu 1),(R u1 Xnu 1)⟩,⟨(R u96 Xnv 96),(R (R XBu u60 60) u124 124),(R u96 Xnv 96),(R u96 Xnv 96)⟩,⟨Xfw,XBv,Xfw,Xfw⟩,⟨(R (R Xfx u78 78) u126 126),(zp false [17,53,54] [] 0 0 (by decide)),(R (R Xfx u78 78) u126 126),(R (R Xfx u78 78) u126 126)⟩⟩,⟨⟨Xnw,(R XBw u48 48),Xnw,Xnw⟩,⟨Xfy,(R XBx u16 16),Xfy,Xfy⟩,⟨Xfz,(R XBy u16 16),Xfz,Xfz⟩,⟨XfA,(R XBz u95 95),XfA,XfA⟩⟩,⟨⟨Xnx,(R (R XBA u48 48) u78 78),Xnx,Xnx⟩,⟨XfB,XBB,XfB,XfB⟩,⟨XfC,(R XBC u16 16),XfC,XfC⟩,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64)⟩,⟨⟨Xny,(R (R (R XBD u60 60) u78 78) u124 124),Xny,Xny⟩,⟨XfD,XBE,XfD,XfD⟩,⟨XfE,(R XBF u16 16),XfE,XfE⟩,XBG⟩⟩,⟨⟨⟨Xnz,XBH,Xnz,Xnz⟩,⟨XfF,(R (R XBI u60 60) u124 124),XfF,XfF⟩,⟨XfG,(R XBJ u16 16),XfG,XfG⟩,⟨XfH,(zp false [18,51,53] [] 0 0 (by decide)),XfH,XfH⟩⟩,⟨⟨XnA,(zp true [7,11,35] [] 0 0 (by decide)),XnA,XnA⟩,⟨XfI,XBK,XfI,XfI⟩,⟨XfJ,XBL,XfJ,XfJ⟩,⟨XfK,(zp false [53,54,57] [] 0 0 (by decide)),XfK,XfK⟩⟩,⟨⟨(R XnB u16 16),(zp true [11,21,37] [] 0 0 (by decide)),(R XnB u16 16),(R XnB u16 16)⟩,⟨XfL,(R XBM u16 16),XfL,XfL⟩,⟨XfM,XBN,XfM,XfM⟩,Xqw⟩,⟨⟨(R (R XnC u16 16) u28 28),(R (R XBO u60 60) u124 124),(R (R XnC u16 16) u28 28),(R (R XnC u16 16) u28 28)⟩,⟨XfN,XBP,XfN,XfN⟩,⟨XfO,(R (R XBQ u16 16) u95 95),XfO,XfO⟩,XBR⟩⟩,⟨⟨⟨XnD,XBS,XnD,XnD⟩,⟨XfP,(R (R (R XBT u48 48) u60 60) u124 124),XfP,XfP⟩,⟨XfQ,XBU,XfQ,XfQ⟩,⟨XfR,(R XBV u95 95),XfR,XfR⟩⟩,⟨⟨XnE,(R (R XBW u60 60) u124 124),XnE,XnE⟩,⟨XfS,XBX,XfS,XfS⟩,⟨XfT,XBY,XfT,XfT⟩,(R u62 (R u56 (zu 53 0 [55,61,37] (by decide)) 56) 62)⟩,⟨⟨XnF,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),XnF,XnF⟩,⟨XfU,XBZ,XfU,XfU⟩,⟨XfV,(R XCa u16 16),XfV,XfV⟩,bk107.2.2.2.2.2.2⟩,⟨⟨XnG,(R (R XCc u60 60) u124 124),XnG,XnG⟩,⟨(R u92 XfW 92),XCd,(R u92 XfW 92),(R u92 XfW 92)⟩,⟨XfX,XCe,XfX,XfX⟩,XCf⟩⟩,⟨⟨⟨XnH,(zp true [14,22] [16] 1 0 (by decide)),XnH,XnH⟩,⟨XfY,(R (R XCg u60 60) u124 124),XfY,XfY⟩,⟨XfZ,(R XCh u16 16),XfZ,XfZ⟩,⟨Xga,(zp false [23,33,51] [] 0 0 (by decide)),Xga,Xga⟩⟩,⟨⟨XnI,(R (R XCi u60 60) u124 124),XnI,XnI⟩,⟨Xgb,XCj,Xgb,Xgb⟩,⟨Xgc,(R XCk u95 95),Xgc,Xgc⟩,Xqx⟩,⟨⟨XnJ,(R XCl u78 78),XnJ,XnJ⟩,⟨(R u56 Xrg 56),(R XCm u95 95),(R u56 Xrg 56),(R u56 Xrg 56)⟩,⟨Xgd,(R XCn u16 16),Xgd,Xgd⟩,(R u62 XCo 62)⟩,⟨⟨(R XnK u16 16),(zp true [21,26,28] [] 0 0 (by decide)),(R XnK u16 16),(R XnK u16 16)⟩,⟨(R u92 Xge 92),XCp,(R u92 Xge 92),(R u92 Xge 92)⟩,⟨Xgf,XCq,Xgf,Xgf⟩,XCr⟩⟩⟩,⟨⟨⟨⟨XnL,XCs,XnL,XnL⟩,⟨(R XnM u78 78),(R XCt u63 63),(R XnM u78 78),(R XnM u78 78)⟩,⟨Xgg,XCu,Xgg,Xgg⟩,⟨(R u109 Xgh 109),(R XCv u95 95),(R u109 Xgh 109),(R u109 Xgh 109)⟩⟩,⟨⟨XnN,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),XnN,XnN⟩,⟨(R u92 Xgi 92),XCw,(R u92 Xgi 92),(R u92 Xgi 92)⟩,⟨Xgj,XCx,Xgj,Xgj⟩,⟨Xgk,XCy,Xgk,Xgk⟩⟩,⟨⟨XnO,(zp true [11,14,25] [] 0 0 (by decide)),XnO,XnO⟩,⟨Xgl,(R XCz u16 16),Xgl,Xgl⟩,⟨Xgm,XCA,Xgm,Xgm⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨XnP,(R (R (R XCB u60 60) u78 78) u124 124),XnP,XnP⟩,⟨Xgn,XCC,Xgn,Xgn⟩,⟨Xgo,(R (R XCD u16 16) u95 95),Xgo,Xgo⟩,XCE⟩⟩,⟨⟨⟨XnQ,Xqy,XnQ,XnQ⟩,⟨Xgp,(R (R XCF u60 60) u124 124),Xgp,Xgp⟩,⟨(R u62 Xgq 62),XCG,(R u62 Xgq 62),(R u62 Xgq 62)⟩,⟨Xgr,XCH,Xgr,Xgr⟩⟩,⟨⟨XnR,(R (R XCI u60 60) u124 124),XnR,XnR⟩,⟨Xgs,XCJ,Xgs,Xgs⟩,⟨Xgt,XCK,Xgt,Xgt⟩,Xqz⟩,⟨⟨XnS,(R XCL u48 48),XnS,XnS⟩,⟨Xgu,XCM,Xgu,Xgu⟩,⟨Xgv,XCN,Xgv,Xgv⟩,XqA⟩,⟨⟨(R u92 XnT 92),(R (R XCO u60 60) u124 124),(R u92 XnT 92),(R u92 XnT 92)⟩,⟨Xgw,XCP,Xgw,Xgw⟩,⟨(R u107 Xgx 107),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u107 Xgx 107),(R u107 Xgx 107)⟩,XCQ⟩⟩,⟨⟨⟨XnU,(zp true [7,26] [16] 1 0 (by decide)),XnU,XnU⟩,⟨Xgy,(R (R XCR u60 60) u124 124),Xgy,Xgy⟩,⟨(R u96 (R u92 Xgz 92) 96),XCS,(R u96 (R u92 Xgz 92) 96),(R u96 (R u92 Xgz 92) 96)⟩,⟨XgA,XCT,XgA,XgA⟩⟩,⟨⟨(R XnV u78 78),XCU,(R XnV u78 78),(R XnV u78 78)⟩,⟨XgB,XCV,XgB,XgB⟩,⟨XgC,XCW,XgC,XgC⟩,XqB⟩,⟨⟨XnW,(R (R XCX u48 48) u63 63),XnW,XnW⟩,⟨XgD,XCY,XgD,XgD⟩,⟨XgE,(R XCZ u16 16),XgE,XgE⟩,XDa⟩,⟨⟨XnX,XDb,XnX,XnX⟩,⟨(R u92 XgF 92),XDc,(R u92 XgF 92),(R u92 XgF 92)⟩,⟨Xrh,XDd,Xrh,Xrh⟩,XDe⟩⟩,⟨⟨⟨XnY,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),XnY,XnY⟩,⟨XgG,(R (R (zp true [38,41,59] [] 0 0 (by decide)) u60 60) u124 124),XgG,XgG⟩,⟨XgH,XDf,XgH,XgH⟩,⟨XgI,(zp false [23,51,57] [] 0 0 (by decide)),XgI,XgI⟩⟩,⟨⟨XnZ,(R (R XDg u60 60) u124 124),XnZ,XnZ⟩,⟨XgJ,XDh,XgJ,XgJ⟩,⟨XgK,XDi,XgK,XgK⟩,(R XqC u120 120)⟩,⟨⟨Xoa,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Xoa,Xoa⟩,⟨(R u56 Xri 56),XDj,(R u56 Xri 56),(R u56 Xri 56)⟩,⟨XgL,(R (R XDk u16 16) u95 95),XgL,XgL⟩,(R (R XDl u95 95) u128 128)⟩,⟨⟨Xob,XDm,Xob,Xob⟩,⟨(R u92 XgM 92),XDn,(R u92 XgM 92),(R u92 XgM 92)⟩,⟨XgN,XDo,XgN,XgN⟩,(zb 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xoc,XDp,Xoc,Xoc⟩,⟨(R u49 Xod 49),(R XDq u63 63),(R u49 Xod 49),(R u49 Xod 49)⟩,⟨(R XgO u95 95),(R XDr u16 16),(R XgO u95 95),(R XgO u95 95)⟩,⟨(R XgP u128 128),XDs,(R XgP u128 128),(R XgP u128 128)⟩⟩,⟨⟨Xoe,(R (R (zp true [41,59] [32] 0 1 (by decide)) u60 60) u124 124),Xoe,Xoe⟩,⟨Xrj,XDt,Xrj,Xrj⟩,⟨XgQ,(zp false [5,17,54] [] 0 0 (by decide)),XgQ,XgQ⟩,⟨XgR,XDu,XgR,XgR⟩⟩,⟨⟨Xof,XDv,Xof,Xof⟩,⟨XgS,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),XgS,XgS⟩,⟨XgT,XDw,XgT,XgT⟩,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64)⟩,⟨⟨Xog,(R XDx u63 63),Xog,Xog⟩,⟨XgU,XDy,XgU,XgU⟩,⟨XgV,(R XDz u16 16),XgV,XgV⟩,XDA⟩⟩,⟨⟨⟨Xoh,XDB,Xoh,Xoh⟩,⟨XgW,(R (R (R XDC u60 60) u63 63) u124 124),XgW,XgW⟩,⟨(R u62 XgX 62),XDD,(R u62 XgX 62),(R u62 XgX 62)⟩,⟨XgY,XDE,XgY,XgY⟩⟩,⟨⟨Xoi,(R XDF u78 78),Xoi,Xoi⟩,⟨XgZ,XDG,XgZ,XgZ⟩,⟨Xha,XDH,Xha,Xha⟩,XqD⟩,⟨⟨Xoj,(R (R XDI u60 60) u124 124),Xoj,Xoj⟩,⟨Xhb,(zp false [17,23] [40] 1 0 (by decide)),Xhb,Xhb⟩,⟨(R u56 Xrk 56),XDJ,(R u56 Xrk 56),(R u56 Xrk 56)⟩,XDK⟩,⟨⟨(R u92 Xok 92),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u60 60) u124 124),(R u92 Xok 92),(R u92 Xok 92)⟩,⟨(R Xhc u28 28),XDL,(R Xhc u28 28),(R Xhc u28 28)⟩,⟨Xhd,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Xhd,Xhd⟩,XDM⟩⟩,⟨⟨⟨Xol,XDN,Xol,Xol⟩,⟨Xhe,(R (R (R XDO u60 60) u63 63) u124 124),Xhe,Xhe⟩,⟨(R u49 Xhf 49),(zp false [3,51,53] [] 0 0 (by decide)),(R u49 Xhf 49),(R u49 Xhf 49)⟩,⟨Xhg,(R XDP u95 95),Xhg,Xhg⟩⟩,⟨⟨(R Xom u78 78),(R (R XDQ u60 60) u124 124),(R Xom u78 78),(R Xom u78 78)⟩,⟨Xhh,(R XDR u95 95),Xhh,Xhh⟩,⟨Xhi,(R (R XDS u16 16) u95 95),Xhi,Xhi⟩,(R XqE u120 120)⟩,⟨⟨Xon,(R (R (R XDT u60 60) u78 78) u124 124),Xon,Xon⟩,⟨(R Xhj u95 95),XDU,(R Xhj u95 95),(R Xhj u95 95)⟩,⟨(R Xhk u120 120),(R XDV u16 16),(R Xhk u120 120),(R Xhk u120 120)⟩,bk109.2.2.2.2.1⟩,⟨⟨(R Xoo u16 16),(R XDX u48 48),(R Xoo u16 16),(R Xoo u16 16)⟩,⟨Xhl,(R XDY u95 95),Xhl,Xhl⟩,⟨Xhm,XDZ,Xhm,Xhm⟩,XEa⟩⟩,⟨⟨⟨Xop,(R (zp true [22,47] [16] 1 0 (by decide)) u48 48),Xop,Xop⟩,⟨(R u92 Xhn 92),(R (R (R XEb u48 48) u60 60) u124 124),(R u92 Xhn 92),(R u92 Xhn 92)⟩,⟨Xho,(R XEc u16 16),Xho,Xho⟩,⟨Xhp,XEd,Xhp,Xhp⟩⟩,⟨⟨Xoq,XEe,Xoq,Xoq⟩,⟨Xhq,XEf,Xhq,Xhq⟩,⟨Xhr,(R XEg u16 16),Xhr,Xhr⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨Xor,(R (R XEh u48 48) u78 78),Xor,Xor⟩,⟨Xhs,XEi,Xhs,Xhs⟩,⟨Xht,(R XEj u16 16),Xht,Xht⟩,XEk⟩,⟨⟨(R Xos u95 95),(R (zp true [21,37,47] [] 0 0 (by decide)) u48 48),(R Xos u95 95),(R Xos u95 95)⟩,⟨(R u96 (R u92 Xhu 92) 96),XEl,(R u96 (R u92 Xhu 92) 96),(R u96 (R u92 Xhu 92) 96)⟩,⟨(R u62 Xhv 62),XEm,(R u62 Xhv 62),(R u62 Xhv 62)⟩,XEn⟩⟩⟩,⟨⟨⟨⟨Xot,XEo,Xot,Xot⟩,⟨(R u113 Xhw 113),(R (R (R XEp u48 48) u60 60) u124 124),(R u113 Xhw 113),(R u113 Xhw 113)⟩,⟨Xhx,(R XEq u16 16),Xhx,Xhx⟩,⟨(R Xhy u128 128),XEr,(R Xhy u128 128),(R Xhy u128 128)⟩⟩,⟨⟨Xou,(R (R (R XEs u48 48) u60 60) u124 124),Xou,Xou⟩,⟨Xhz,(R XEt u95 95),Xhz,Xhz⟩,⟨XhA,XEu,XhA,XhA⟩,⟨(R XhB u124 124),(zp false [33,39,53] [] 0 0 (by decide)),(R XhB u124 124),(R XhB u124 124)⟩⟩,⟨⟨Xov,XEv,Xov,Xov⟩,⟨XhC,(R XEw u16 16),XhC,XhC⟩,⟨XhD,XEx,XhD,XhD⟩,XqF⟩,⟨⟨(R Xow u16 16),(R XEy u63 63),(R Xow u16 16),(R Xow u16 16)⟩,⟨XhE,XEz,XhE,XhE⟩,⟨XhF,(R XEA u16 16),XhF,XhF⟩,XEB⟩⟩,⟨⟨⟨Xox,Xrl,Xox,Xox⟩,⟨XhG,(R (R XEC u60 60) u124 124),XhG,XhG⟩,⟨XhH,XED,XhH,XhH⟩,⟨XhI,XEE,XhI,XhI⟩⟩,⟨⟨Xoy,(R (R XEF u63 63) u78 78),Xoy,Xoy⟩,⟨XhJ,XEG,XhJ,XhJ⟩,⟨XhK,XEH,XhK,XhK⟩,XqG⟩,⟨⟨Xoz,XEI,Xoz,Xoz⟩,⟨Xrm,XEJ,Xrm,Xrm⟩,⟨XhL,(zp false [9,39,57] [] 0 0 (by decide)),XhL,XhL⟩,(R XEK u126 126)⟩,⟨⟨(R u92 XoA 92),(R (R XEL u60 60) u124 124),(R u92 XoA 92),(R u92 XoA 92)⟩,⟨(R u92 XhM 92),XEM,(R u92 XhM 92),(R u92 XhM 92)⟩,⟨XhN,(R XEN u16 16),XhN,XhN⟩,XEO⟩⟩,⟨⟨⟨XoB,(R XEP u78 78),XoB,XoB⟩,⟨XhO,(R (R (zp true [35,41,59] [] 0 0 (by decide)) u60 60) u124 124),XhO,XhO⟩,⟨XhP,(R XEQ u16 16),XhP,XhP⟩,⟨XhQ,XER,XhQ,XhQ⟩⟩,⟨⟨XoC,(R (R XES u60 60) u124 124),XoC,XoC⟩,⟨XhR,XET,XhR,XhR⟩,⟨XhS,XEU,XhS,XhS⟩,XqH⟩,⟨⟨XoD,(R XEV u78 78),XoD,XoD⟩,⟨XhT,XEW,XhT,XhT⟩,⟨(R u109 XhU 109),(R XEX u16 16),(R u109 XhU 109),(R u109 XhU 109)⟩,(R u64 (R u62 XEY 62) 64)⟩,⟨⟨XoE,(R (R XEZ u48 48) u63 63),XoE,XoE⟩,⟨(R XhV u28 28),(R XFa u95 95),(R XhV u28 28),(R XhV u28 28)⟩,⟨XhW,XFb,XhW,XhW⟩,XFc⟩⟩,⟨⟨⟨XoF,(R (zp true [25,47] [16] 1 0 (by decide)) u48 48),XoF,XoF⟩,⟨XhX,XFd,XhX,XhX⟩,⟨XhY,(R (R XFe u16 16) u95 95),XhY,XhY⟩,⟨XhZ,(R XFf u95 95),XhZ,XhZ⟩⟩,⟨⟨XoG,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u60 60) u124 124),XoG,XoG⟩,⟨Xia,XFg,Xia,Xia⟩,⟨Xib,(R XFh u16 16),Xib,Xib⟩,(R u64 (R u56 (zu 55 0 [54,51,63] (by decide)) 56) 64)⟩,⟨⟨(R XoH u78 78),(R XFi u78 78),(R XoH u78 78),(R XoH u78 78)⟩,⟨(R u96 Xic 96),XFj,(R u96 Xic 96),(R u96 Xic 96)⟩,⟨Xid,(R (R XFk u16 16) u95 95),Xid,Xid⟩,Xqy⟩,⟨⟨XoI,(R (R XFl u60 60) u124 124),XoI,XoI⟩,⟨Xie,(zp false [53,54] [40] 1 0 (by decide)),Xie,Xie⟩,⟨(R u62 Xif 62),(zp false [17,39,53] [] 0 0 (by decide)),(R u62 Xif 62),(R u62 Xif 62)⟩,XFm⟩⟩⟩⟩,⟨⟨⟨⟨⟨XoJ,XFn,XoJ,XoJ⟩,⟨XoK,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),XoK,XoK⟩,⟨Xig,(R XFo u16 16),Xig,Xig⟩,⟨(R u45 Xih 45),XFp,(R u45 Xih 45),(R u45 Xih 45)⟩⟩,⟨⟨XoL,(R (R XFq u60 60) u124 124),XoL,XoL⟩,⟨(R u92 Xii 92),XFr,(R u92 Xii 92),(R u92 Xii 92)⟩,⟨Xij,(R XFs u16 16),Xij,Xij⟩,⟨Xik,XFt,Xik,Xik⟩⟩,⟨⟨XoM,(R (R (R XFu u60 60) u78 78) u124 124),XoM,XoM⟩,⟨Xil,XFv,Xil,Xil⟩,⟨Xim,(R XFw u16 16),Xim,Xim⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨XoN,(R (R (R XFx u60 60) u78 78) u124 124),XoN,XoN⟩,⟨Xin,(R XFy u95 95),Xin,Xin⟩,⟨Xio,(R XFz u16 16),Xio,Xio⟩,XFA⟩⟩,⟨⟨⟨XoO,XFB,XoO,XoO⟩,⟨Xip,(R (R XFC u60 60) u124 124),Xip,Xip⟩,⟨(R u62 Xiq 62),(R XFD u16 16),(R u62 Xiq 62),(R u62 Xiq 62)⟩,⟨Xir,XFE,Xir,Xir⟩⟩,⟨⟨XoP,(zp true [7,11,38] [] 0 0 (by decide)),XoP,XoP⟩,⟨Xis,XFF,Xis,Xis⟩,⟨Xit,(zp false [5,20,54] [] 0 0 (by decide)),Xit,Xit⟩,XqI⟩,⟨⟨XoQ,(R (R XFG u60 60) u124 124),XoQ,XoQ⟩,⟨Xiu,(R XFH u16 16),Xiu,Xiu⟩,⟨Xiv,XFI,Xiv,Xiv⟩,XqJ⟩,⟨⟨(R u92 XoR 92),(R (R XFJ u60 60) u124 124),(R u92 XoR 92),(R u92 XoR 92)⟩,⟨Xiw,XFK,Xiw,Xiw⟩,⟨Xix,(R (R XFL u16 16) u95 95),Xix,Xix⟩,XFM⟩⟩,⟨⟨⟨XoS,XFN,XoS,XoS⟩,⟨Xiy,(R (R (R XFO u60 60) u63 63) u124 124),Xiy,Xiy⟩,⟨Xiz,XFP,Xiz,Xiz⟩,⟨XiA,(zp false [20,39,53] [] 0 0 (by decide)),XiA,XiA⟩⟩,⟨⟨XoT,(R XFQ u63 63),XoT,XoT⟩,⟨XiB,XFR,XiB,XiB⟩,⟨XiC,(zp false [5,39,53] [] 0 0 (by decide)),XiC,XiC⟩,(R u62 (R u56 (zu 53 0 [55,61,21] (by decide)) 56) 62)⟩,⟨⟨XoU,(R XFS u48 48),XoU,XoU⟩,⟨XiD,XFT,XiD,XiD⟩,⟨XiE,(R XFU u16 16),XiE,XiE⟩,bk107.2.2.2.2.2.1⟩,⟨⟨XoV,XFW,XoV,XoV⟩,⟨(R u92 XiF 92),XFX,(R u92 XiF 92),(R u92 XiF 92)⟩,⟨XiG,XFY,XiG,XiG⟩,XFZ⟩⟩,⟨⟨⟨XoW,XGa,XoW,XoW⟩,⟨XiH,(R (R XGb u60 60) u124 124),XiH,XiH⟩,⟨XiI,XGc,XiI,XiI⟩,⟨XiJ,XGd,XiJ,XiJ⟩⟩,⟨⟨XoX,(R XGe u63 63),XoX,XoX⟩,⟨XiK,(R XGf u16 16),XiK,XiK⟩,⟨XiL,(R XGg u95 95),XiL,XiL⟩,XqK⟩,⟨⟨XoY,(R XGh u78 78),XoY,XoY⟩,⟨(R u56 Xrn 56),(R XGi u95 95),(R u56 Xrn 56),(R u56 Xrn 56)⟩,⟨Xro,(R XGj u16 16),Xro,Xro⟩,XGk⟩,⟨⟨(R XoZ u16 16),(R (R (zp true [21,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R XoZ u16 16),(R XoZ u16 16)⟩,⟨(R u92 XiM 92),XGl,(R u92 XiM 92),(R u92 XiM 92)⟩,⟨XiN,XGm,XiN,XiN⟩,XGn⟩⟩⟩,⟨⟨⟨⟨Xpa,XGo,Xpa,Xpa⟩,⟨(R u49 Xpb 49),(zp true [22,35,37] [] 0 0 (by decide)),(R u49 Xpb 49),(R u49 Xpb 49)⟩,⟨XiO,XGp,XiO,XiO⟩,⟨(R u109 XiP 109),XGq,(R u109 XiP 109),(R u109 XiP 109)⟩⟩,⟨⟨Xpc,(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),Xpc,Xpc⟩,⟨(R u92 XiQ 92),XGr,(R u92 XiQ 92),(R u92 XiQ 92)⟩,⟨XiR,(zp false [5,17,39] [] 0 0 (by decide)),XiR,XiR⟩,⟨XiS,XGs,XiS,XiS⟩⟩,⟨⟨Xpd,XGt,Xpd,Xpd⟩,⟨XiT,(R XGu u16 16),XiT,XiT⟩,⟨XiU,XGv,XiU,XiU⟩,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64)⟩,⟨⟨Xpe,(R (R (R (R XGw u48 48) u60 60) u78 78) u124 124),Xpe,Xpe⟩,⟨XiV,XGx,XiV,XiV⟩,⟨(R u43 XiW 43),(R XGy u16 16),(R u43 XiW 43),(R u43 XiW 43)⟩,XGz⟩⟩,⟨⟨⟨Xpf,XGA,Xpf,Xpf⟩,⟨XiX,(R (R XGB u60 60) u124 124),XiX,XiX⟩,⟨XiY,XGC,XiY,XiY⟩,⟨(R u49 XiZ 49),(R XGD u95 95),(R u49 XiZ 49),(R u49 XiZ 49)⟩⟩,⟨⟨Xpg,(R XGE u63 63),Xpg,Xpg⟩,⟨Xja,(R XGF u16 16),Xja,Xja⟩,⟨Xjb,(zp false [5,23,39] [] 0 0 (by decide)),Xjb,Xjb⟩,XqL⟩,⟨⟨Xph,(R (R XGG u60 60) u124 124),Xph,Xph⟩,⟨Xjc,XGH,Xjc,Xjc⟩,⟨(R u56 Xrp 56),XGI,(R u56 Xrp 56),(R u56 Xrp 56)⟩,XqM⟩,⟨⟨Xpi,(R (zp true [14,41,62] [] 0 0 (by decide)) u63 63),Xpi,Xpi⟩,⟨Xjd,(R XGJ u95 95),Xjd,Xjd⟩,⟨Xje,(R XGK u16 16),Xje,Xje⟩,XGL⟩⟩,⟨⟨⟨Xpj,(zp true [7,26] [32] 0 1 (by decide)),Xpj,Xpj⟩,⟨Xjf,(R (R XGM u60 60) u124 124),Xjf,Xjf⟩,⟨(R u96 Xjg 96),XGN,(R u96 Xjg 96),(R u96 Xjg 96)⟩,⟨(R u113 Xjh 113),(zp false [23,24,39] [] 0 0 (by decide)),(R u113 Xjh 113),(R u113 Xjh 113)⟩⟩,⟨⟨(R Xpk u78 78),(R (R XGO u60 60) u124 124),(R Xpk u78 78),(R Xpk u78 78)⟩,⟨Xji,XGP,Xji,Xji⟩,⟨Xjj,(zp false [6,9,29] [] 0 0 (by decide)),Xjj,Xjj⟩,XqN⟩,⟨⟨Xpl,(R (R (R XGQ u60 60) u63 63) u124 124),Xpl,Xpl⟩,⟨Xjk,XGR,Xjk,Xjk⟩,⟨(R Xjl u120 120),(R (R XGS u16 16) u95 95),(R Xjl u120 120),(R Xjl u120 120)⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨Xpm,(R XGU u48 48),Xpm,Xpm⟩,⟨Xjm,XGV,Xjm,Xjm⟩,⟨Xjn,XGW,Xjn,Xjn⟩,XGX⟩⟩,⟨⟨⟨Xpn,(zp true [21,37] [32] 0 1 (by decide)),Xpn,Xpn⟩,⟨Xjo,(R (zp true [38,41,62] [] 0 0 (by decide)) u63 63),Xjo,Xjo⟩,⟨Xjp,XGY,Xjp,Xjp⟩,⟨Xjq,(zp false [23,53,54] [] 0 0 (by decide)),Xjq,Xjq⟩⟩,⟨⟨Xpo,(R XGZ u63 63),Xpo,Xpo⟩,⟨Xjr,XHa,Xjr,Xjr⟩,⟨Xjs,XHb,Xjs,Xjs⟩,(R XqO u120 120)⟩,⟨⟨Xpp,(R (R (R XHc u60 60) u78 78) u124 124),Xpp,Xpp⟩,⟨(R u56 Xrq 56),XHd,(R u56 Xrq 56),(R u56 Xrq 56)⟩,⟨Xjt,(R XHe u16 16),Xjt,Xjt⟩,(R (R XHf u95 95) u128 128)⟩,⟨⟨Xpq,(R (R XHg u60 60) u124 124),Xpq,Xpq⟩,⟨(R u96 (R u92 Xju 92) 96),XHh,(R u96 (R u92 Xju 92) 96),(R u96 (R u92 Xju 92) 96)⟩,⟨(R u109 Xjv 109),XHi,(R u109 Xjv 109),(R u109 Xjv 109)⟩,XHj⟩⟩⟩,⟨⟨⟨⟨Xpr,XHk,Xpr,Xpr⟩,⟨(R u113 Xps 113),(R (R XHl u60 60) u124 124),(R u113 Xps 113),(R u113 Xps 113)⟩,⟨(R Xjw u95 95),XHm,(R Xjw u95 95),(R Xjw u95 95)⟩,⟨Xjx,(R XHn u95 95),Xjx,Xjx⟩⟩,⟨⟨Xpt,(R (R (R XHo u48 48) u60 60) u124 124),Xpt,Xpt⟩,⟨(R u92 Xjy 92),XHp,(R u92 Xjy 92),(R u92 Xjy 92)⟩,⟨Xjz,XHq,Xjz,Xjz⟩,⟨(R (R XjA u120 120) u124 124),XHr,(R (R XjA u120 120) u124 124),(R (R XjA u120 120) u124 124)⟩⟩,⟨⟨Xpu,XHs,Xpu,Xpu⟩,⟨XjB,(R XHt u16 16),XjB,XjB⟩,⟨XjC,XHu,XjC,XjC⟩,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64)⟩,⟨⟨Xpv,XHv,Xpv,Xpv⟩,⟨XjD,XHw,XjD,XjD⟩,⟨XjE,(R XHx u16 16),XjE,XjE⟩,XHy⟩⟩,⟨⟨⟨Xpw,XqP,Xpw,Xpw⟩,⟨XjF,(R (R XHz u60 60) u124 124),XjF,XjF⟩,⟨(R XjG u32 32),XHA,(R XjG u32 32),(R XjG u32 32)⟩,⟨XjH,XHB,XjH,XjH⟩⟩,⟨⟨Xpx,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Xpx,Xpx⟩,⟨XjI,XHC,XjI,XjI⟩,⟨XjJ,(R XHD u95 95),XjJ,XjJ⟩,XqQ⟩,⟨⟨Xpy,XHE,Xpy,Xpy⟩,⟨XjK,XHF,XjK,XjK⟩,⟨(R u56 Xrr 56),XHG,(R u56 Xrr 56),(R u56 Xrr 56)⟩,(R (R XHH u124 124) u126 126)⟩,⟨⟨(R u92 Xpz 92),(R (R XHI u60 60) u124 124),(R u92 Xpz 92),(R u92 Xpz 92)⟩,⟨(R u92 XjL 92),XHJ,(R u92 XjL 92),(R u92 XjL 92)⟩,⟨XjM,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XjM,XjM⟩,XHK⟩⟩,⟨⟨⟨XpA,XHL,XpA,XpA⟩,⟨XjN,(zp true [35,37,38] [] 0 0 (by decide)),XjN,XjN⟩,⟨(R u113 XjO 113),XHM,(R u113 XjO 113),(R u113 XjO 113)⟩,⟨XjP,XHN,XjP,XjP⟩⟩,⟨⟨(R XpB u78 78),XHO,(R XpB u78 78),(R XpB u78 78)⟩,⟨XjQ,(R XHP u95 95),XjQ,XjQ⟩,⟨XjR,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),XjR,XjR⟩,(R (R XqR u120 120) u126 126)⟩,⟨⟨XpC,(R XHQ u78 78),XpC,XpC⟩,⟨(R XjS u95 95),XHR,(R XjS u95 95),(R XjS u95 95)⟩,⟨(R XjT u120 120),(R XHS u16 16),(R XjT u120 120),(R XjT u120 120)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R XpD u16 16),(R (R (zp true [19,41,59] [] 0 0 (by decide)) u60 60) u124 124),(R XpD u16 16),(R XpD u16 16)⟩,⟨XjU,(R XHU u95 95),XjU,XjU⟩,⟨XjV,(zp false [17,20,54] [] 0 0 (by decide)),XjV,XjV⟩,XHV⟩⟩,⟨⟨⟨XpE,(R (R (zp true [22,59] [32] 0 1 (by decide)) u60 60) u124 124),XpE,XpE⟩,⟨XjW,(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u60 60) u63 63) u124 124),XjW,XjW⟩,⟨XjX,(R XHW u16 16),XjX,XjX⟩,⟨XjY,(zp false [24,29,51] [] 0 0 (by decide)),XjY,XjY⟩⟩,⟨⟨XpF,(R (R XHX u60 60) u124 124),XpF,XpF⟩,⟨XjZ,XHY,XjZ,XjZ⟩,⟨Xka,(R XHZ u16 16),Xka,Xka⟩,(R u64 (R u56 (zu 55 0 [54,53,63] (by decide)) 56) 64)⟩,⟨⟨(R XpG u78 78),(R (R (R XIa u60 60) u78 78) u124 124),(R XpG u78 78),(R XpG u78 78)⟩,⟨(R u96 Xkb 96),XIb,(R u96 Xkb 96),(R u96 Xkb 96)⟩,⟨Xkc,(R XIc u16 16),Xkc,Xkc⟩,XqP⟩,⟨⟨(R XpH u95 95),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u60 60) u124 124),(R XpH u95 95),(R XpH u95 95)⟩,⟨(R u96 (R u92 Xkd 92) 96),(zp false [51,54] [40] 1 0 (by decide)),(R u96 (R u92 Xkd 92) 96),(R u96 (R u92 Xkd 92) 96)⟩,⟨Xke,XId,Xke,Xke⟩,XIe⟩⟩⟩,⟨⟨⟨⟨XpI,XIf,XpI,XpI⟩,⟨Xkf,(R (R XIg u48 48) u63 63),Xkf,Xkf⟩,⟨(R Xkg u95 95),(R XIh u16 16),(R Xkg u95 95),(R Xkg u95 95)⟩,⟨Xkh,XIi,Xkh,Xkh⟩⟩,⟨⟨XpJ,(R (R (R XIj u60 60) u63 63) u124 124),XpJ,XpJ⟩,⟨Xki,XIk,Xki,Xki⟩,⟨Xkj,XIl,Xkj,Xkj⟩,⟨(R (R Xkk u120 120) u124 124),(zp false [33,53,54] [] 0 0 (by decide)),(R (R Xkk u120 120) u124 124),(R (R Xkk u120 120) u124 124)⟩⟩,⟨⟨(R XpK u16 16),(R (R XIm u60 60) u124 124),(R XpK u16 16),(R XpK u16 16)⟩,⟨Xkl,(R XIn u16 16),Xkl,Xkl⟩,⟨Xkm,XIo,Xkm,Xkm⟩,XqS⟩,⟨⟨(R (R XpL u16 16) u28 28),(R (R XIp u60 60) u124 124),(R (R XpL u16 16) u28 28),(R (R XpL u16 16) u28 28)⟩,⟨Xkn,XIq,Xkn,Xkn⟩,⟨Xko,(R (R XIr u16 16) u95 95),Xko,Xko⟩,XIs⟩⟩,⟨⟨⟨XpM,(zb 61 0 (by decide)),XpM,XpM⟩,⟨Xkp,(R XIt u63 63),Xkp,Xkp⟩,⟨(R u96 Xkq 96),(zp false [3,20,53] [] 0 0 (by decide)),(R u96 Xkq 96),(R u96 Xkq 96)⟩,⟨Xkr,XIu,Xkr,Xkr⟩⟩,⟨⟨XpN,XIv,XpN,XpN⟩,⟨Xks,XIw,Xks,Xks⟩,⟨Xkt,XIx,Xkt,Xkt⟩,XqT⟩,⟨⟨XpO,(R (R XIy u60 60) u124 124),XpO,XpO⟩,⟨Xku,(R XIz u95 95),Xku,Xku⟩,⟨Xkv,XIA,Xkv,Xkv⟩,(R (R XIB u124 124) u126 126)⟩,⟨⟨XpP,(R (R XIC u60 60) u124 124),XpP,XpP⟩,⟨Xkw,(R XID u95 95),Xkw,Xkw⟩,⟨Xkx,XIE,Xkx,Xkx⟩,XIF⟩⟩,⟨⟨⟨XpQ,(R XIG u78 78),XpQ,XpQ⟩,⟨Xky,(R (zp true [35,41,62] [] 0 0 (by decide)) u63 63),Xky,Xky⟩,⟨Xkz,(zp false [5,6,17] [] 0 0 (by decide)),Xkz,Xkz⟩,⟨XkA,XIH,XkA,XkA⟩⟩,⟨⟨XpR,(R XII u63 63),XpR,XpR⟩,⟨XkB,XIJ,XkB,XkB⟩,⟨XkC,XIK,XkC,XkC⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨XpS,(R (R (R XIL u60 60) u78 78) u124 124),XpS,XpS⟩,⟨XkD,XIM,XkD,XkD⟩,⟨(R u109 XkE 109),(R (R XIN u16 16) u95 95),(R u109 XkE 109),(R u109 XkE 109)⟩,(R u64 (R u62 XIO 62) 64)⟩,⟨⟨(R XpT u16 16),(R (R (R XIP u60 60) u63 63) u124 124),(R XpT u16 16),(R XpT u16 16)⟩,⟨(R XkF u28 28),(R XIQ u95 95),(R XkF u28 28),(R XkF u28 28)⟩,⟨XkG,(R XIR u95 95),XkG,XkG⟩,XIS⟩⟩,⟨⟨⟨XpU,(R (R XIT u60 60) u124 124),XpU,XpU⟩,⟨XkH,XIU,XkH,XkH⟩,⟨XkI,(R XIV u16 16),XkI,XkI⟩,⟨XkJ,(R XIW u95 95),XkJ,XkJ⟩⟩,⟨⟨XpV,(R (R XIX u60 60) u124 124),XpV,XpV⟩,⟨XkK,XIY,XkK,XkK⟩,⟨XkL,(R XIZ u16 16),XkL,XkL⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨(R XpW u78 78),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R XpW u78 78),(R XpW u78 78)⟩,⟨(R u96 XkM 96),XJa,(R u96 XkM 96),(R u96 XkM 96)⟩,⟨XkN,(R XJb u16 16),XkN,XkN⟩,Xqv⟩,⟨⟨(R u96 XpX 96),(R (R (R XJc u48 48) u60 60) u124 124),(R u96 XpX 96),(R u96 XpX 96)⟩,⟨XkO,XJd,XkO,XkO⟩,⟨XkP,XJe,XkP,XkP⟩,XJf⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s38333 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u62 (zu 57 0 [59,61,41] (by decide)) 62),XGN,bk1.1.1.1.1.2.1⟩,⟨bk45.1.1.1.1.2.2,(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),(R XBV u95 95),bk45.1.1.1.1.2.2⟩,⟨Xcj,(zp true [14,21,28] [] 0 0 (by decide)),Xcj,Xcj⟩,⟨(R Xhk u120 120),XBh,(R Xhk u120 120),(R Xhk u120 120)⟩⟩,⟨⟨XJi,(zb 0 5 (by decide)),XIx,XJi⟩,⟨Xrs,(zp true [7,19,35] [] 0 0 (by decide)),Xrs,Xrs⟩,⟨Xfw,(zp true [19,26,38] [] 0 0 (by decide)),Xfw,Xfw⟩,⟨XhN,XAl,XhN,XhN⟩⟩,⟨⟨XoC,XEa,XHG,XoC⟩,⟨XdI,XHs,XdI,XdI⟩,⟨XbU,(R XBu u124 124),XbU,XbU⟩,⟨Xir,XAn,Xir,Xir⟩⟩,⟨⟨Xma,XuR,Xyn,Xma⟩,⟨XfL,(R (R XIL u78 78) u124 124),XfL,XfL⟩,⟨Xcx,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Xcx,Xcx⟩,⟨(R (R XjA u120 120) u124 124),XDn,(R (R XjA u120 120) u124 124),(R (R XjA u120 120) u124 124)⟩⟩⟩,⟨⟨⟨XmN,bk43.2.2.2.1.2.1,Xzm,XmN⟩,⟨Xlg,(R XFq u124 124),Xwt,Xlg⟩,⟨(R u92 XjL 92),(zp true [14,25,41] [] 0 0 (by decide)),(R u92 XjL 92),(R u92 XjL 92)⟩,⟨Xrt,XAz,Xrt,Xrt⟩⟩,⟨⟨XoF,XuQ,XIK,XoF⟩,⟨Xjf,XHO,Xjf,Xjf⟩,⟨XcV,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),XcV,XcV⟩,⟨Xfm,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Xfm,Xfm⟩⟩,⟨⟨Xnr,XvG,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Xnr⟩,⟨XdQ,(zp true [11,25,47] [] 0 0 (by decide)),XdQ,XdQ⟩,⟨Xdz,(R XHl u124 124),Xdz,Xdz⟩,⟨XfR,XzH,XfR,XfR⟩⟩,⟨⟨Xpp,(zb 51 5 (by decide)),XGm,Xpp⟩,⟨XfU,(R XAm u78 78),XfU,XfU⟩,⟨XcG,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),XcG,XcG⟩,⟨XqQ,XGp,XqQ,XqQ⟩⟩⟩,⟨⟨⟨XmB,bk109.2.2.2.2.2.1,(R XBy u16 16),XmB⟩,⟨(R u96 XkR 96),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(zp false [29,33,54] [] 0 0 (by decide)),(R u96 XkR 96)⟩,⟨XeA,(zp true [14,37,47] [] 0 0 (by decide)),XeA,XeA⟩,⟨Xru,XDG,Xru,Xru⟩⟩,⟨⟨Xou,XEB,(R XFh u16 16),Xou⟩,⟨Xjo,Xzn,Xjo,Xjo⟩,⟨Xdf,(zp true [21,25,47] [] 0 0 (by decide)),Xdf,Xdf⟩,⟨XeK,XGH,XeK,XeK⟩⟩,⟨⟨Xng,XJf,(R XBo u16 16),Xng⟩,⟨Xbo,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Xbo,Xbo⟩,⟨Xrv,(zp true [25,28,62] [] 0 0 (by decide)),Xrv,Xrv⟩,⟨XaE,XzT,XaE,XaE⟩⟩,⟨⟨XoN,(zb 59 1 (by decide)),XFp,XoN⟩,⟨Xbq,(R XtO u78 78),Xbq,Xbq⟩,⟨XjC,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),XjC,XjC⟩,⟨(R (R Xqu u120 120) u126 126),(R XIh u16 16),(R (R Xqu u120 120) u126 126),(R (R Xqu u120 120) u126 126)⟩⟩⟩,⟨⟨⟨XmF,(R (R XDl u95 95) u128 128),XtX,XmF⟩,⟨Xkf,(R XCI u124 124),Xkf,Xkf⟩,⟨(R u96 (R u92 Xeb 92) 96),(zp true [19,22,35] [] 0 0 (by decide)),(R u96 (R u92 Xeb 92) 96),(R u96 (R u92 Xeb 92) 96)⟩,⟨Xbb,(R XDR u95 95),Xbb,Xbb⟩⟩,⟨⟨Xoy,XAR,XAD,Xoy⟩,⟨(R u92 XiQ 92),(R XxI u124 124),(R u92 XiQ 92),(R u92 XiQ 92)⟩,⟨(R (R u96 (R Xeu u95 95) 96) u128 128),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u96 (R Xeu u95 95) 96) u128 128),(R (R u96 (R Xeu u95 95) 96) u128 128)⟩,⟨(R u109 XiP 109),XAd,(R u109 XiP 109),(R u109 XiP 109)⟩⟩,⟨⟨Xnk,Xzy,(R XwO u16 16),Xnk⟩,⟨XfB,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),XfB,XfB⟩,⟨XeZ,(R XGB u124 124),XeZ,XeZ⟩,⟨XkJ,XGV,XkJ,XkJ⟩⟩,⟨⟨(R u92 XoR 92),XzV,(R XxR u95 95),(R u92 XoR 92)⟩,⟨XcS,(R (R XGw u78 78) u124 124),XcS,XcS⟩,⟨Xrw,(R Xvt u124 124),Xrw,Xrw⟩,⟨(R XqC u120 120),XwR,(R XqC u120 120),(R XqC u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨XkQ,(R u62 Xwd 62),(zp false [3,33,39] [] 0 0 (by decide)),XkQ⟩,⟨Xlt,(zp true [25,37] [32] 0 1 (by decide)),Xwj,Xlt⟩,⟨Xar,(zp true [14,21,41] [] 0 0 (by decide)),Xar,Xar⟩,⟨(R u45 Xrx 45),XxF,(R u45 Xrx 45),(R u45 Xrx 45)⟩⟩,⟨⟨XmJ,(zb 3 2 (by decide)),XBY,XmJ⟩,⟨XhG,(R XGO u124 124),XhG,XhG⟩,⟨Xry,Xup,Xry,Xry⟩,⟨Xrz,(R XBk u95 95),Xrz,Xrz⟩⟩,⟨⟨Xmt,XBf,(R XCa u16 16),Xmt⟩,⟨Xeo,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Xeo,Xeo⟩,⟨XcD,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),XcD,XcD⟩,⟨Xgr,XBn,Xgr,Xgr⟩⟩,⟨⟨XpS,(zb 47 1 (by decide)),Xvr,XpS⟩,⟨Xgu,(R Xyu u78 78),Xgu,Xgu⟩,⟨XaG,(R Xyc u124 124),XaG,XaG⟩,⟨(R (R Xkk u120 120) u124 124),Xxz,(R (R Xkk u120 120) u124 124),(R (R Xkk u120 120) u124 124)⟩⟩⟩,⟨⟨⟨XlP,bk107.2.2.2.2.2.2,Xws,XlP⟩,⟨(R Xlx u16 16),(zp true [28,62] [32] 0 1 (by decide)),XBj,(R Xlx u16 16)⟩,⟨Xkw,(zp true [14,26,28] [] 0 0 (by decide)),Xkw,Xkw⟩,⟨Xht,(zp false [3,39] [46] 0 1 (by decide)),Xht,Xht⟩⟩,⟨⟨Xnw,XGz,(R XCk u95 95),Xnw⟩,⟨XjN,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),XjN,XjN⟩,⟨(R u62 XdG 62),XDX,(R u62 XdG 62),(R u62 XdG 62)⟩,⟨Xdv,(R XwK u16 16),Xdv,Xdv⟩⟩,⟨⟨Xmj,XwA,(R Xyw u16 16),Xmj⟩,⟨Xew,(zp true [11,26,28] [] 0 0 (by decide)),Xew,Xew⟩,⟨XrA,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),XrA,XrA⟩,⟨XgA,XAF,XgA,XgA⟩⟩,⟨⟨Xor,(zb 53 4 (by decide)),XHi,Xor⟩,⟨XgD,(R (R XIa u78 78) u124 124),XgD,XgD⟩,⟨Xag,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Xag,Xag⟩,⟨XqT,(zp false [3,6,23] [] 0 0 (by decide)),XqT,XqT⟩⟩⟩,⟨⟨⟨XmS,(R XBb u126 126),XyI,XmS⟩,⟨XoK,(R XEs u124 124),XGs,XoK⟩,⟨Xfl,(zp true [14,41,47] [] 0 0 (by decide)),Xfl,Xfl⟩,⟨XbA,XEG,XbA,XbA⟩⟩,⟨⟨XnA,XBR,(R XFw u16 16),XnA⟩,⟨XjW,XEe,XjW,XjW⟩,⟨XrB,(zp true [21,28,35] [] 0 0 (by decide)),XrB,XrB⟩,⟨Xfv,(zp false [17,24] [46] 0 1 (by decide)),Xfv,Xfv⟩⟩,⟨⟨(R Xmn u16 16),(zb 34 4 (by decide)),(R XxM u16 16),(R Xmn u16 16)⟩,⟨XbW,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),XbW,XbW⟩,⟨XfJ,(R XFC u124 124),XfJ,XfJ⟩,⟨Xbn,XAQ,Xbn,Xbn⟩⟩,⟨⟨Xpe,(zb 59 5 (by decide)),XGq,Xpe⟩,⟨(R (R XrC u32 32) u56 56),(R (R XBD u78 78) u124 124),(R (R XrC u32 32) u56 56),(R (R XrC u32 32) u56 56)⟩,⟨Xkm,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xkm,Xkm⟩,⟨(R XrD u56 56),(R XBJ u16 16),(R XrD u56 56),(R XrD u56 56)⟩⟩⟩,⟨⟨⟨XJj,(R u64 (R u62 (zu 63 0 [62,61,47] (by decide)) 62) 64),(zp false [5,23,24] [] 0 0 (by decide)),XJj⟩,⟨XfF,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),XfF,XfF⟩,⟨(R u96 (R u92 Xca 92) 96),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u92 Xca 92) 96),(R u96 (R u92 Xca 92) 96)⟩,⟨XrE,XET,XrE,XrE⟩⟩,⟨⟨XnE,Xyo,Xub,XnE⟩,⟨Xce,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Xce,Xce⟩,⟨(R u113 Xcu 113),(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 Xcu 113),(R u113 Xcu 113)⟩,⟨XrF,XAZ,XrF,XrF⟩⟩,⟨⟨Xmq,XwB,(R (R XIr u16 16) u95 95),Xmq⟩,⟨Xgl,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Xgl,Xgl⟩,⟨Xax,(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xax,Xax⟩,⟨Xik,(R XHU u95 95),Xik,Xik⟩⟩,⟨⟨Xpi,Xxd,XCH,Xpi⟩,⟨Xin,(R (R XvS u78 78) u124 124),Xin,Xin⟩,⟨XhL,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),XhL,XhL⟩,⟨XqF,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),XqF,XqF⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R (R XHH u124 124) u126 126),(zp false [3,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R XlK u78 78),(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),Xxf,(R XlK u78 78)⟩,⟨Xba,(zp true [14,22,26] [] 0 0 (by decide)),Xba,Xba⟩,⟨(R u109 XaH 109),XyH,(R u109 XaH 109),(R u109 XaH 109)⟩⟩,⟨⟨Xna,(zb 5 1 (by decide)),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Xna⟩,⟨XrG,XzZ,XrG,XrG⟩,⟨Xed,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Xed,Xed⟩,⟨XrH,XxJ,XrH,XrH⟩⟩,⟨⟨XmK,XyB,(R XCZ u16 16),XmK⟩,⟨XeY,(zp true [11,21,47] [] 0 0 (by decide)),XeY,XeY⟩,⟨Xad,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Xad,Xad⟩,⟨XgY,XxL,XgY,XgY⟩⟩,⟨⟨XnJ,(zb 48 0 (by decide)),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),XnJ⟩,⟨Xhb,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Xhb,Xhb⟩,⟨Xbp,(R (R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xbp,Xbp⟩,⟨XqI,XxD,XqI,XqI⟩⟩⟩,⟨⟨⟨(R u65 XkV 65),(R u64 (zu 59 0 [58,63,51] (by decide)) 64),(R XHW u16 16),(R u65 XkV 65)⟩,⟨XlO,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),XlO⟩,⟨(R u92 Xdl 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 Xdl 92),(R u92 Xdl 92)⟩,⟨Xid,XFF,Xid,Xid⟩⟩,⟨⟨XnN,(zb 9 3 (by decide)),XDi,XnN⟩,⟨Xky,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Xky,Xky⟩,⟨(R u62 Xem 62),(R XBc u124 124),(R u62 Xem 62),(R u62 Xem 62)⟩,⟨Xec,(R (R Xua u16 16) u95 95),Xec,Xec⟩⟩,⟨⟨Xmz,(zb 30 0 (by decide)),(R Xzs u16 16),Xmz⟩,⟨Xfh,(R XDI u124 124),Xfh,Xfh⟩,⟨XgQ,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),XgQ,XgQ⟩,⟨Xev,XxY,Xev,Xev⟩⟩,⟨⟨XJl,(zb 54 2 (by decide)),XEm,XJl⟩,⟨(R Xhj u95 95),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Xhj u95 95),(R Xhj u95 95)⟩,⟨XaQ,(R XGM u124 124),XaQ,XaQ⟩,⟨(R XrI u56 56),(R XDr u16 16),(R XrI u56 56),(R XrI u56 56)⟩⟩⟩,⟨⟨⟨Xni,(R u62 Xyx 62),XvN,Xni⟩,⟨(R u49 Xpb 49),(R (R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120) u124 124),XHr,(R u49 Xpb 49)⟩,⟨(R XkF u28 28),(R Xwe u124 124),(R XkF u28 28),(R XkF u28 28)⟩,⟨Xck,XBX,Xck,Xck⟩⟩,⟨⟨XnR,XCQ,XCA,XnR⟩,⟨XkH,(zp true [7,37,62] [] 0 0 (by decide)),XkH,XkH⟩,⟨XrJ,(zp true [21,28,47] [] 0 0 (by decide)),XrJ,XrJ⟩,⟨XcM,(R Xun u95 95),XcM,XcM⟩⟩,⟨⟨XmD,(zb 35 3 (by decide)),(R XyN u16 16),XmD⟩,⟨XcF,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),XcF,XcF⟩,⟨XdJ,(R XyQ u124 124),XdJ,XdJ⟩,⟨XbV,Xym,XbV,XbV⟩⟩,⟨⟨Xpv,Xug,(R XHn u95 95),Xpv⟩,⟨Xhs,(R (R XFx u78 78) u124 124),Xhs,Xhs⟩,⟨Xiv,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Xiv,Xiv⟩,⟨(R XrK u56 56),XCG,(R XrK u56 56),(R XrK u56 56)⟩⟩⟩,⟨⟨⟨XpA,Xrf,Xwa,XpA⟩,⟨XdF,XIv,XdF,XdF⟩,⟨(R u92 XrL 92),(zp true [19,25,28] [] 0 0 (by decide)),(R u92 XrL 92),(R u92 XrL 92)⟩,⟨XrM,XCj,XrM,XrM⟩⟩,⟨⟨(R XnV u78 78),XFZ,XuZ,(R XnV u78 78)⟩,⟨XrN,(zp true [11,14,37] [] 0 0 (by decide)),XrN,XrN⟩,⟨XaD,(R XJc u124 124),XaD,XaD⟩,⟨(R Xcd u128 128),Xyv,(R Xcd u128 128),(R Xcd u128 128)⟩⟩,⟨⟨XmH,XIf,(R (R XFL u16 16) u95 95),XmH⟩,⟨XgS,(R (R XDT u78 78) u124 124),XgS,XgS⟩,⟨Xbg,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Xbg,Xbg⟩,⟨XiS,(R XIQ u95 95),XiS,XiS⟩⟩,⟨⟨(R u92 Xpz 92),(R XEP u78 78),XHB,(R u92 Xpz 92)⟩,⟨XrO,(zp true [14,19,38] [] 0 0 (by decide)),XrO,XrO⟩,⟨XfV,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),XfV,XfV⟩,⟨Xqw,(zp false [3,23,39] [] 0 0 (by decide)),Xqw,Xqw⟩⟩⟩⟩,⟨⟨⟨⟨Xmw,(R XEK u126 126),Xyq,Xmw⟩,⟨(R Xmb u16 16),(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),Xuu,(R Xmb u16 16)⟩,⟨XbI,(R XAE u124 124),XbI,XbI⟩,⟨Xea,XzA,Xea,Xea⟩⟩,⟨⟨XpE,(zb 5 5 (by decide)),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),XpE⟩,⟨Xiy,(R XDQ u124 124),Xiy,Xiy⟩,⟨(R XeM u95 95),(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R XeM u95 95),(R XeM u95 95)⟩,⟨XeB,(zp false [9,57] [46] 0 0 (by decide)),XeB,XeB⟩⟩,⟨⟨Xnb,XCr,(R XDV u16 16),Xnb⟩,⟨Xdh,(zp true [11,22,35] [] 0 0 (by decide)),Xdh,Xdh⟩,⟨XrP,(R XvI u124 124),XrP,XrP⟩,⟨XhI,XyM,XhI,XhI⟩⟩,⟨⟨XJm,(zb 51 0 (by decide)),XFb,XJm⟩,⟨Xfa,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Xfa,Xfa⟩,⟨XbX,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),XbX,XbX⟩,⟨XqL,XuF,XqL,XqL⟩⟩⟩,⟨⟨⟨Xnz,(R u62 bk45.2.2.2.2.1.1 62),(R XIV u16 16),Xnz⟩,⟨(R Xmf u95 95),(zp true [41,47] [32] 0 1 (by decide)),(R XBz u95 95),(R Xmf u95 95)⟩,⟨(R u92 XdU 92),(R XBO u124 124),(R u92 XdU 92),(R u92 XdU 92)⟩,⟨XfE,(R XGF u16 16),XfE,XfE⟩⟩,⟨⟨Xoe,XwP,(R XEg u16 16),Xoe⟩,⟨XiH,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),XiH,XiH⟩,⟨(R u96 XeW 96),(R XIP u124 124),(R u96 XeW 96),(R u96 XeW 96)⟩,⟨XrQ,(R XFH u16 16),XrQ,XrQ⟩⟩,⟨⟨XmQ,XqY,(R XAo u16 16),XmQ⟩,⟨Xdq,(R XwV u124 124),Xdq,Xdq⟩,⟨XeP,(R XtT u124 124),XeP,XeP⟩,⟨Xcv,XyY,Xcv,Xcv⟩⟩,⟨⟨XkU,(zb 57 3 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),XkU⟩,⟨XhT,(R (R XBm u78 78) u124 124),XhT,XhT⟩,⟨XiU,(R (R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),XiU,XiU⟩,⟨(R (R Xqr u120 120) u126 126),(R XwD u16 16),(R (R Xqr u120 120) u126 126),(R (R Xqr u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Xmp,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),XAA,Xmp⟩,⟨(R u113 Xps 113),(zp true [7,11,22] [] 0 0 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),(R u113 Xps 113)⟩,⟨(R u92 XrR 92),(R XzS u124 124),(R u92 XrR 92),(R u92 XrR 92)⟩,⟨Xas,XCV,Xas,Xas⟩⟩,⟨⟨Xoi,XzU,XDw,Xoi⟩,⟨(R u92 Xii 92),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Xii 92),(R u92 Xii 92)⟩,⟨(R u96 (R u92 XdO 92) 96),XDm,(R u96 (R u92 XdO 92) 96),(R u96 (R u92 XdO 92) 96)⟩,⟨(R u45 XrS 45),Xvm,(R u45 XrS 45),(R u45 XrS 45)⟩⟩,⟨⟨XmU,(zb 37 4 (by decide)),(R XvU u16 16),XmU⟩,⟨XrT,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),XrT,XrT⟩,⟨Xep,(R XCF u124 124),Xep,Xep⟩,⟨XcE,Xvq,XcE,XcE⟩⟩,⟨⟨(R (R XpL u16 16) u28 28),Xve,XEr,(R (R XpL u16 16) u28 28)⟩,⟨(R u96 Xfs 96),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u96 Xfs 96),(R u96 Xfs 96)⟩,⟨XrU,(zp true [37,41,47] [] 0 0 (by decide)),XrU,XrU⟩,⟨Xqx,XzL,Xqx,Xqx⟩⟩⟩,⟨⟨⟨XpQ,XqP,(R XHD u95 95),XpQ⟩,⟨XrV,(R XBW u124 124),XrV,XrV⟩,⟨Xie,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u120 120),Xie,Xie⟩,⟨XrW,(zp false [9,17] [46] 0 1 (by decide)),XrW,XrW⟩⟩,⟨⟨(R Xom u78 78),XGX,XzQ,(R Xom u78 78)⟩,⟨XfI,(R XzD u124 124),XfI,XfI⟩,⟨Xbm,(R XtF u124 124),Xbm,Xbm⟩,⟨Xkh,Xzr,Xkh,Xkh⟩⟩,⟨⟨XJn,(zb 42 3 (by decide)),(R XEN u16 16),XJn⟩,⟨XhC,(R XAY u78 78),XhC,XhC⟩,⟨XbO,XAI,XbO,XbO⟩,⟨(R XrX u56 56),XCp,(R XrX u56 56),(R XrX u56 56)⟩⟩,⟨⟨XpP,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),XEE,XpP⟩,⟨XrY,(R XzG u124 124),XrY,XrY⟩,⟨XgE,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),XgE,XgE⟩,⟨XqA,(R Xvg u95 95),XqA,XqA⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u62 (zu 57 0 [59,61,25] (by decide)) 62),Xwi,bk1.1.1.1.2.1⟩,⟨Xmr,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),Xvh,Xmr⟩,⟨XeT,(zp true [14,21,35] [] 0 0 (by decide)),XeT,XeT⟩,⟨(R XjT u120 120),XFd,(R XjT u120 120),(R XjT u120 120)⟩⟩,⟨⟨XJp,XqY,Xum,XJp⟩,⟨XjF,(zp true [7,19,37] [] 0 0 (by decide)),XjF,XjF⟩,⟨Xig,(zp true [19,26,47] [] 0 0 (by decide)),Xig,Xig⟩,⟨Xkx,XEf,Xkx,Xkx⟩⟩,⟨⟨XpR,XHV,(R XwX u95 95),XpR⟩,⟨Xgs,XwJ,Xgs,Xgs⟩,⟨XeD,(zp true [22,25,62] [] 0 0 (by decide)),XeD,XeD⟩,⟨XrZ,XEi,XrZ,XrZ⟩⟩,⟨⟨Xno,XyP,(zp false [17,18,39] [] 0 0 (by decide)),Xno⟩,⟨Xiu,(R Xuy u78 78),Xiu,Xiu⟩,⟨Xfi,(R Xuh u124 124),Xfi,Xfi⟩,⟨(R (R Xcg u120 120) u124 124),XHh,(R (R Xcg u120 120) u124 124),(R (R Xcg u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,bk43.2.2.1.2.2.2,XDf,bk65.1.1.1.2.2.2⟩,⟨(R Xmv u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R XAk u95 95),(R Xmv u16 16)⟩,⟨(R u92 Xcr 92),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Xcr 92),(R u92 Xcr 92)⟩,⟨XbZ,(R XEt u95 95),XbZ,XbZ⟩⟩,⟨⟨XpU,XyO,(zp false [6,18,57] [] 0 0 (by decide)),XpU⟩,⟨XbK,(zp true [7,22,35] [] 0 0 (by decide)),XbK,XbK⟩,⟨XfG,(R Xwp u124 124),XfG,XfG⟩,⟨XhW,(R XvQ u16 16),XhW,XhW⟩⟩,⟨⟨XoG,Xzx,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),XoG⟩,⟨XgB,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),XgB,XgB⟩,⟨Xgj,XwC,Xgj,Xgj⟩,⟨XiA,XDy,XiA,XiA⟩⟩,⟨⟨XJr,(zb 53 0 (by decide)),XvF,XJr⟩,⟨XiD,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),XiD,XiD⟩,⟨Xfr,(R Xza u124 124),Xfr,Xfr⟩,⟨Xqg,(zp false [3,5,53] [] 0 0 (by decide)),Xqg,Xqg⟩⟩⟩,⟨⟨⟨XnQ,bk109.2.2.2.2.1,(R XFs u16 16),XnQ⟩,⟨XJs,(R XHo u124 124),(zp false [29,33,57] [] 0 0 (by decide)),XJs⟩,⟨Xhl,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Xhl,Xhl⟩,⟨Xgo,XHC,Xgo,Xgo⟩⟩,⟨⟨XpJ,XIs,(R XIZ u16 16),XpJ⟩,⟨XbT,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),XbT,XbT⟩,⟨XfQ,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u120 120),XfQ,XfQ⟩,⟨(R u62 Xhv 62),Xwc,(R u62 Xhv 62),(R u62 Xhv 62)⟩⟩,⟨⟨Xov,(zb 33 3 (by decide)),(R (R XFk u16 16) u95 95),Xov⟩,⟨XdY,(R XIy u124 124),XdY,XdY⟩,⟨Xan,(zp true [25,35,37] [] 0 0 (by decide)),Xan,Xan⟩,⟨Xdp,XDL,Xdp,Xdp⟩⟩,⟨⟨Xll,(zb 59 2 (by decide)),XuG,Xll⟩,⟨(R XbY u32 32),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R XbY u32 32),(R XbY u32 32)⟩,⟨Xci,(R Xxe u124 124),Xci,Xci⟩,⟨XqH,(R (R XtU u16 16) u95 95),XqH,XqH⟩⟩⟩,⟨⟨⟨XnU,(R (R XHf u95 95) u128 128),(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),XnU⟩,⟨Xaj,XGE,Xaj,Xaj⟩,⟨(R u92 XgM 92),(zp true [19,22,37] [] 0 0 (by decide)),(R u92 XgM 92),(R u92 XgM 92)⟩,⟨XdM,(R XHP u95 95),XdM,XdM⟩⟩,⟨⟨XJt,XEO,XEx,XJt⟩,⟨Xbv,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Xbv,Xbv⟩,⟨(R u49 Xhf 49),Xxy,(R u49 Xhf 49),(R u49 Xhf 49)⟩,⟨(R u109 Xbu 109),XDU,(R u109 Xbu 109),(R u109 Xbu 109)⟩⟩,⟨⟨Xoz,XDp,(R XAG u16 16),Xoz⟩,⟨Xil,(R XGQ u124 124),Xil,Xil⟩,⟨XhK,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),XhK,XhK⟩,⟨Xae,Xwq,Xae,Xae⟩⟩,⟨⟨Xlp,XDN,XFE,Xlp⟩,⟨XfD,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),XfD,XfD⟩,⟨Xsa,(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xsa,Xsa⟩,⟨(R XqO u120 120),XED,(R XqO u120 120),(R XqO u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨Xmg,(R u62 XzR 62),(zp false [3,39,51] [] 0 0 (by decide)),Xmg⟩,⟨XmI,XBg,XzY,XmI⟩,⟨Xdc,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Xdc,Xdc⟩,⟨(R u45 Xfk 45),(R XBx u16 16),(R u45 Xfk 45),(R u45 Xfk 45)⟩⟩,⟨⟨XnY,XtR,Xvk,XnY⟩,⟨Xkp,Xwk,Xkp,Xkp⟩,⟨Xsb,Xyl,Xsb,Xsb⟩,⟨XfX,XFg,XfX,XfX⟩⟩,⟨⟨XnI,XFc,(R XFU u16 16),XnI⟩,⟨XgZ,(R XIm u124 124),XgZ,XgZ⟩,⟨Xfo,XuE,Xfo,Xfo⟩,⟨(R u49 XiZ 49),XFj,(R u49 XiZ 49),(R u49 XiZ 49)⟩⟩,⟨⟨Xlf,(zb 47 2 (by decide)),Xzj,Xlf⟩,⟨Xjc,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Xjc,Xjc⟩,⟨Xdr,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Xdr,Xdr⟩,⟨(R (R Xao u120 120) u124 124),XBr,(R (R Xao u120 120) u124 124),(R (R Xao u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Xne,bk107.2.2.2.2.2.1,(R XAj u16 16),Xne⟩,⟨XmM,(zp true [35,41] [32] 0 1 (by decide)),(R XFf u95 95),XmM⟩,⟨Xsc,(zp true [14,26,35] [] 0 0 (by decide)),Xsc,Xsc⟩,⟨Xkc,XtW,Xkc,Xkc⟩⟩,⟨⟨XoL,XvV,(R XGg u95 95),XoL⟩,⟨Xct,(R XES u124 124),Xct,Xct⟩,⟨(R u62 Xgq 62),(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u62 Xgq 62),(R u62 Xgq 62)⟩,⟨Xgf,(R XAC u16 16),Xgf,Xgf⟩⟩,⟨⟨Xnx,XAt,(R XCn u16 16),Xnx⟩,⟨Xhh,(zp true [11,26,41] [] 0 0 (by decide)),Xhh,Xhh⟩,⟨Xsd,(R XEp u124 124),Xsd,Xsd⟩,⟨(R u113 Xjh 113),XEz,(R u113 Xjh 113),(R u113 Xjh 113)⟩⟩,⟨⟨(R XpG u78 78),(zb 53 5 (by decide)),(R Xwz u95 95),(R XpG u78 78)⟩,⟨Xjk,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Xjk,Xjk⟩,⟨XcR,(R XCR u124 124),XcR,XcR⟩,⟨Xqk,Xzz,Xqk,Xqk⟩⟩⟩,⟨⟨⟨Xoh,(R u64 (R u62 XEY 62) 64),(zp false [5,17,24] [] 0 0 (by decide)),Xoh⟩,⟨(R u96 Xli 96),(zp true [47,62] [16] 1 0 (by decide)),XvO,(R u96 Xli 96)⟩,⟨Xse,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xse,Xse⟩,⟨Xek,XIw,Xek,Xek⟩⟩,⟨⟨XoP,XFM,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),XoP⟩,⟨XcC,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),XcC,XcC⟩,⟨Xsf,(zp true [21,28,37] [] 0 0 (by decide)),Xsf,Xsf⟩,⟨(R u62 Xif 62),XAN,(R u62 Xif 62),(R u62 Xif 62)⟩⟩,⟨⟨(R XnB u16 16),(zb 35 0 (by decide)),(R XBF u16 16),(R XnB u16 16)⟩,⟨XeF,(R Xyi u124 124),XeF,XeF⟩,⟨Xsg,XuS,Xsg,Xsg⟩,⟨XdX,XEM,XdX,XdX⟩⟩,⟨⟨XlC,Xrf,XvK,XlC⟩,⟨(R (R Xsh u32 32) u56 56),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R Xsh u32 32) u56 56),(R (R Xsh u32 32) u56 56)⟩,⟨Xaq,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Xaq,Xaq⟩,⟨(R Xsi u56 56),(R XFD u16 16),(R Xsi u56 56),(R Xsi u56 56)⟩⟩⟩,⟨⟨⟨XlH,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),XyU,XlH⟩,⟨Xip,(R (R XAK u78 78) u124 124),Xip,Xip⟩,⟨(R u92 Xsj 92),(R XHI u124 124),(R u92 Xsj 92),(R u92 Xsj 92)⟩,⟨XbJ,XIJ,XbJ,XbJ⟩⟩,⟨⟨XoT,(zb 18 3 (by decide)),XxW,XoT⟩,⟨XeO,(R (R XFu u78 78) u124 124),XeO,XeO⟩,⟨(R u113 Xff 113),(R XFl u124 124),(R u113 Xff 113),(R u113 Xff 113)⟩,⟨Xee,XEW,Xee,Xee⟩⟩,⟨⟨XnF,XAu,(R (R Xue u16 16) u95 95),XnF⟩,⟨XiT,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XiT,XiT⟩,⟨Xdi,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Xdi,Xdi⟩,⟨XaO,(R Xxn u95 95),XaO,XaO⟩⟩,⟨⟨(R u92 XlG 92),(zp true [11,47] [32] 0 1 (by decide)),(R XGD u95 95),(R u92 XlG 92)⟩,⟨XaR,(zp true [14,19,22] [] 0 0 (by decide)),XaR,XaR⟩,⟨Xkv,(R Xwr u124 124),Xkv,Xkv⟩,⟨XqS,(zp false [3,20,39] [] 0 0 (by decide)),XqS,XqS⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xnu 1),(R (R XwY u124 124) u126 126),XHM,(R u1 Xnu 1)⟩,⟨XmZ,(R XIT u124 124),XAU,XmZ⟩,⟨XdL,(zp true [14,22,28] [] 0 0 (by decide)),XdL,XdL⟩,⟨(R u109 Xdt 109),XCw,(R u109 Xdt 109),(R u109 Xdt 109)⟩⟩,⟨⟨Xop,XxN,(R Xwm u16 16),Xop⟩,⟨Xde,(zp true [7,21,38] [] 0 0 (by decide)),Xde,Xde⟩,⟨(R XgO u95 95),(R XCc u124 124),(R XgO u95 95),(R XgO u95 95)⟩,⟨Xjn,XBB,Xjn,Xjn⟩⟩,⟨⟨XnZ,(zb 25 4 (by decide)),(R (R XGS u16 16) u95 95),XnZ⟩,⟨XhJ,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),XhJ,XhJ⟩,⟨Xsk,(R XyD u124 124),Xsk,Xsk⟩,⟨XjH,XBE,XjH,XjH⟩⟩,⟨⟨XoY,(zb 48 1 (by decide)),XDZ,XoY⟩,⟨XjK,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),XjK,XjK⟩,⟨XdZ,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),XdZ,XdZ⟩,⟨Xqa,XBv,Xqa,Xqa⟩⟩⟩,⟨⟨⟨XJu,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(R Xxr u16 16),XJu⟩,⟨Xnd,(R XvL u124 124),(R XIW u95 95),Xnd⟩,⟨(R u92 XfW 92),XxX,(R u92 XfW 92),(R u92 XfW 92)⟩,⟨XkN,XuW,XkN,XkN⟩⟩,⟨⟨Xpc,XzJ,XHb,Xpc⟩,⟨XaC,(R Xuv u124 124),XaC,XaC⟩,⟨(R u62 XgX 62),XEZ,(R u62 XgX 62),(R u62 XgX 62)⟩,⟨XgN,(R (R XxV u16 16) u95 95),XgN,XgN⟩⟩,⟨⟨XnO,(zb 30 1 (by decide)),(R (R XDk u16 16) u95 95),XnO⟩,⟨XhR,(zp true [11,26,62] [] 0 0 (by decide)),XhR,XhR⟩,⟨Xsl,(zp true [25,26,28] [] 0 0 (by decide)),Xsl,Xsl⟩,⟨Xsm,XBP,Xsm,Xsm⟩⟩,⟨⟨(R XoH u78 78),Xqi,XId,(R XoH u78 78)⟩,⟨(R XjS u95 95),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R XjS u95 95),(R XjS u95 95)⟩,⟨Xsn,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Xsn,Xsn⟩,⟨XqB,XHm,XqB,XqB⟩⟩⟩,⟨⟨⟨Xox,(R u62 XCo 62),XzB,Xox⟩,⟨(R u49 Xlz 49),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),XwI,(R u49 Xlz 49)⟩,⟨(R u92 XaI 92),(zp true [14,47,62] [] 0 0 (by decide)),(R u92 XaI 92),(R u92 XaI 92)⟩,⟨XeU,XFR,XeU,XeU⟩⟩,⟨⟨Xpg,XGL,XGv,Xpg⟩,⟨(R u92 Xac 92),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Xac 92),(R u92 Xac 92)⟩,⟨Xso,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Xso,Xso⟩,⟨(R (R Xfx u78 78) u126 126),Xyj,(R (R Xfx u78 78) u126 126),(R (R Xfx u78 78) u126 126)⟩⟩,⟨⟨XnS,XuD,(R (R XCD u16 16) u95 95),XnS⟩,⟨Xsp,XFS,Xsp,Xsp⟩,⟨Xgt,(zp true [25,37,62] [] 0 0 (by decide)),Xgt,Xgt⟩,⟨XeE,XCd,XeE,XeE⟩⟩,⟨⟨XlT,Xyb,(zp false [18,29,33] [] 0 0 (by decide)),XlT⟩,⟨(R u96 Xkb 96),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u96 Xkb 96),(R u96 Xkb 96)⟩,⟨XaZ,(R Xyp u124 124),XaZ,XaZ⟩,⟨Xsq,(zp false [3,17,39] [] 0 0 (by decide)),Xsq,Xsq⟩⟩⟩,⟨⟨⟨XlY,(zb 0 1 (by decide)),XzO,XlY⟩,⟨Xsr,Xuk,Xsr,Xsr⟩,⟨(R u96 (R u92 Xkd 92) 96),(zp true [19,25,37] [] 0 0 (by decide)),(R u96 (R u92 Xkd 92) 96),(R u96 (R u92 Xkd 92) 96)⟩,⟨Xss,(R XGf u16 16),Xss,Xss⟩⟩,⟨⟨(R Xpk u78 78),Xvs,XyW,(R Xpk u78 78)⟩,⟨Xki,XGt,Xki,Xki⟩,⟨Xdo,(zp true [21,47,62] [] 0 0 (by decide)),Xdo,Xdo⟩,⟨(R XeN u128 128),(R XCm u95 95),(R XeN u128 128),(R XeN u128 128)⟩⟩,⟨⟨XnW,XtS,(R (R Xvc u16 16) u95 95),XnW⟩,⟨XjB,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),XjB,XjB⟩,⟨XdR,(R XHz u124 124),XdR,XdR⟩,⟨Xbw,(R XuB u95 95),Xbw,Xbw⟩⟩,⟨⟨XlX,(R XIG u78 78),XwS,XlX⟩,⟨XiV,(zp true [14,19,41] [] 0 0 (by decide)),XiV,XiV⟩,⟨XiE,(R XEb u124 124),XiE,XiE⟩,⟨XqJ,XBU,XqJ,XqJ⟩⟩⟩⟩,⟨⟨⟨⟨XnL,(R (R XIB u124 124) u126 126),(R XCh u16 16),XnL⟩,⟨(R Xnp u16 16),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),(R Xnp u16 16)⟩,⟨(R Xer u28 28),XEy,(R Xer u28 28),(R Xer u28 28)⟩,⟨XgL,XDt,XgL,XgL⟩⟩,⟨⟨Xmc,(zb 6 0 (by decide)),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Xmc⟩,⟨Xbc,(zp true [7,21,62] [] 0 0 (by decide)),Xbc,Xbc⟩,⟨Xhx,(R Xvp u124 124),Xhx,Xhx⟩,⟨Xhm,XyK,Xhm,Xhm⟩⟩,⟨⟨Xoq,XGn,(R XHS u16 16),Xoq⟩,⟨XfS,XCL,XfS,XfS⟩,⟨Xfz,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u120 120),Xfz,Xfz⟩,⟨Xkr,XCC,Xkr,Xkr⟩⟩,⟨⟨XJv,(zb 51 1 (by decide)),(R XIR u95 95),XJv⟩,⟨Xku,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Xku,Xku⟩,⟨XeG,(R Xvf u124 124),XeG,XeG⟩,⟨Xqd,XyE,Xqd,Xqd⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u62 bk45.2.2.2.1.1 62),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨(R Xnt u95 95),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),XFt,(R Xnt u95 95)⟩,⟨(R u92 XgF 92),(zp true [14,28,62] [] 0 0 (by decide)),(R u92 XgF 92),(R u92 XgF 92)⟩,⟨Xio,(zp false [5,17] [46] 0 1 (by decide)),Xio,Xio⟩⟩,⟨⟨Xpt,(zb 11 3 (by decide)),(R XHZ u16 16),Xpt⟩,⟨Xbl,(R XCi u124 124),Xbl,Xbl⟩,⟨XhH,(zp true [21,22,38] [] 0 0 (by decide)),XhH,XhH⟩,⟨Xst,(R XuY u16 16),Xst,Xst⟩⟩,⟨⟨Xof,Xqv,(R XEj u16 16),Xof⟩,⟨Xgb,(zp true [11,28,62] [] 0 0 (by decide)),Xgb,Xgb⟩,⟨XhA,XxP,XhA,XhA⟩,⟨Xfg,XCP,Xfg,Xfg⟩⟩,⟨⟨Xmk,(zb 57 4 (by decide)),XJe,Xmk⟩,⟨XkD,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),XkD,XkD⟩,⟨Xby,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Xby,Xby⟩,⟨(R XqE u120 120),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R XqE u120 120),(R XqE u120 120)⟩⟩⟩,⟨⟨⟨XnD,XGk,XEu,XnD⟩,⟨(R u113 XlQ 113),XxS,XtY,(R u113 XlQ 113)⟩,⟨(R u92 XiM 92),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 XiM 92),(R u92 XiM 92)⟩,⟨Xdd,XGP,Xdd,Xdd⟩⟩,⟨⟨Xpx,XDM,XHu,Xpx⟩,⟨XaM,(R XtL u124 124),XaM,XaM⟩,⟨(R u96 (R u92 Xgz 92) 96),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 (R u92 Xgz 92) 96),(R u96 (R u92 Xgz 92) 96)⟩,⟨(R u45 XaL 45),Xzf,(R u45 XaL 45),(R u45 XaL 45)⟩⟩,⟨⟨Xoj,(zb 37 5 (by decide)),(R (R XzI u16 16) u95 95),Xoj⟩,⟨XkK,(R Xze u124 124),XkK,XkK⟩,⟨Xha,(zp true [25,38,62] [] 0 0 (by decide)),Xha,Xha⟩,⟨Xsu,(zp false [29,53] [46] 0 0 (by decide)),Xsu,Xsu⟩⟩,⟨⟨(R XkY u28 28),(zp true [7,35] [32] 0 1 (by decide)),XIi,(R XkY u28 28)⟩,⟨(R u96 Xic 96),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u96 Xic 96),(R u96 Xic 96)⟩,⟨XbH,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),XbH,XbH⟩,⟨XqK,XDD,XqK,XqK⟩⟩⟩,⟨⟨⟨Xld,Xqi,XwU,Xld⟩,⟨XbB,XFQ,XbB,XbB⟩,⟨XkO,(R XEL u124 124),XkO,XkO⟩,⟨XjM,XDh,XjM,XjM⟩⟩,⟨⟨(R XpB u78 78),(zb 20 5 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),(R XpB u78 78)⟩,⟨Xsv,(zp true [11,14,62] [] 0 0 (by decide)),Xsv,Xsv⟩,⟨XdW,(zp true [22,25,28] [] 0 0 (by decide)),XdW,XdW⟩,⟨Xal,XDj,Xal,Xal⟩⟩,⟨⟨XmY,XBH,(zp false [17,18,20] [] 0 0 (by decide)),XmY⟩,⟨Xkl,(R XEV u78 78),Xkl,Xkl⟩,⟨Xex,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Xex,Xex⟩,⟨(R Xsw u56 56),XGl,(R Xsw u56 56),(R Xsw u56 56)⟩⟩,⟨⟨XJx,XGa,XIu,XJx⟩,⟨Xej,XDx,Xej,Xej⟩,⟨(R Xjl u120 120),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Xjl u120 120),(R Xjl u120 120)⟩,⟨XqM,(zp false [3,29,33] [] 0 0 (by decide)),XqM,XqM⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 57 0 [59,49,41] (by decide)),XzX,bk1.1.1.1.2.2.1⟩,⟨XnG,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),XCT,XnG⟩,⟨XhE,XHv,XhE,XhE⟩,⟨Xsx,XIU,Xsx,Xsx⟩⟩,⟨⟨XoW,Xqv,Xyh,XoW⟩,⟨Xcl,XCU,Xcl,Xcl⟩,⟨XaK,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),XaK,XaK⟩,⟨XaB,XHY,XaB,XaB⟩⟩,⟨⟨Xle,Xxp,XAO,Xle⟩,⟨Xja,XEv,Xja,Xja⟩,⟨Xho,(zp true [22,26,28] [] 0 0 (by decide)),Xho,Xho⟩,⟨XaV,XIb,XaV,XaV⟩⟩,⟨⟨XoD,Xqy,XCe,XoD⟩,⟨XaY,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),XaY,XaY⟩,⟨XhS,(zp true [26,41,47] [] 0 0 (by decide)),XhS,XhS⟩,⟨(R XeQ u120 120),XAr,(R XeQ u120 120),(R XeQ u120 120)⟩⟩⟩,⟨⟨⟨Xoc,bk43.2.2.2.2.2.1,(zp false [5,9,39] [] 0 0 (by decide)),Xoc⟩,⟨(R XnK u16 16),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),XEd,(R XnK u16 16)⟩,⟨(R u92 Xfc 92),(R XIp u124 124),(R u92 Xfc 92),(R u92 Xfc 92)⟩,⟨Xsy,XIk,Xsy,Xsy⟩⟩,⟨⟨XkS,(zb 7 2 (by decide)),Xux,XkS⟩,⟨Xet,Xxg,Xet,Xet⟩,⟨(R u62 Xiq 62),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R u62 Xiq 62),(R u62 Xiq 62)⟩,⟨XkG,(R XzE u16 16),XkG,XkG⟩⟩,⟨⟨XpV,(zb 28 2 (by decide)),(R XEX u16 16),XpV⟩,⟨Xji,(R Xwb u124 124),Xji,Xji⟩,⟨XiR,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),XiR,XiR⟩,⟨Xbe,XHw,Xbe,Xbe⟩⟩,⟨⟨XlN,(zb 53 1 (by decide)),Xzw,XlN⟩,⟨Xbh,(R XEh u78 78),Xbh,Xbh⟩,⟨Xib,(zp true [28,37,62] [] 0 0 (by decide)),Xib,Xib⟩,⟨Xqt,(R XvJ u16 16),Xqt,Xqt⟩⟩⟩,⟨⟨⟨Xpf,bk109.2.2.1.2.2.1,(zp false [5,17,18] [] 0 0 (by decide)),Xpf⟩,⟨(R u96 Xmh 96),(R XwF u124 124),XyJ,(R u96 Xmh 96)⟩,⟨XjU,(R Xva u124 124),XjU,XjU⟩,⟨Xsz,XwT,Xsz,Xsz⟩⟩,⟨⟨XkW,Xuf,(R (R XtN u16 16) u95 95),XkW⟩,⟨XeC,(R XDg u124 124),XeC,XeC⟩,⟨XsA,(R Xyy u124 124),XsA,XsA⟩,⟨Xke,XHF,Xke,Xke⟩⟩,⟨⟨(R XpK u16 16),XtE,(R XJb u16 16),(R XpK u16 16)⟩,⟨XgJ,(zp true [11,37,41] [] 0 0 (by decide)),XgJ,XgJ⟩,⟨XsB,(zp true [25,35,41] [] 0 0 (by decide)),XsB,XsB⟩,⟨Xga,XHJ,Xga,Xga⟩⟩,⟨⟨XmA,XwQ,XyF,XmA⟩,⟨(R (R XsC u32 32) u56 56),(R (R XxK u78 78) u124 124),(R (R XsC u32 32) u56 56),(R (R XsC u32 32) u56 56)⟩,⟨XeS,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),XeS,XeS⟩,⟨XsD,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),XsD,XsD⟩⟩⟩,⟨⟨⟨Xpj,(R Xwy u95 95),XBL,Xpj⟩,⟨XsE,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),XsE,XsE⟩,⟨(R u92 XsF 92),(zp true [19,22,38] [] 0 0 (by decide)),(R u92 XsF 92),(R u92 XsF 92)⟩,⟨(R u107 Xgx 107),Xxh,(R u107 Xgx 107),(R u107 Xgx 107)⟩⟩,⟨⟨XpN,XIF,(zp false [9,20,29] [] 0 0 (by decide)),XpN⟩,⟨(R u92 Xef 92),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u92 Xef 92),(R u92 Xef 92)⟩,⟨(R u49 XsG 49),(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 XsG 49),(R u49 XsG 49)⟩,⟨XsH,XHR,XsH,XsH⟩⟩,⟨⟨XpO,(zb 39 2 (by decide)),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),XpO⟩,⟨XaP,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),XaP,XaP⟩,⟨Xkt,(R XvX u124 124),Xkt,Xkt⟩,⟨XcP,XAh,XcP,XcP⟩⟩,⟨⟨(R u92 XmE 92),XHL,XuU,(R u92 XmE 92)⟩,⟨XsI,(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u124 124),XsI,XsI⟩,⟨(R XsJ u56 56),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R XsJ u56 56),(R XsJ u56 56)⟩,⟨(R Xqf u120 120),(zp false [3,20,23] [] 0 0 (by decide)),(R Xqf u120 120),(R Xqf u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zl 57 0 [56,59,49,41,25] (by decide)),(zp false [3,39,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨XnX,(zp true [25,41] [32] 0 1 (by decide)),(R XDP u95 95),XnX⟩,⟨XfN,(R XwM u124 124),XfN,XfN⟩,⟨(R u109 XhU 109),XFr,(R u109 XhU 109),(R u109 XhU 109)⟩⟩,⟨⟨Xpn,(zb 3 5 (by decide)),XCW,Xpn⟩,⟨XsK,(zp true [7,21,22] [] 0 0 (by decide)),XsK,XsK⟩,⟨Xgg,(zp true [19,28,41] [] 0 0 (by decide)),Xgg,Xgg⟩,⟨XiG,XIY,XiG,XiG⟩⟩,⟨⟨XoX,XIS,(R Xvn u16 16),XoX⟩,⟨XjI,XtZ,XjI,XjI⟩,⟨XhY,(zp true [22,28,38] [] 0 0 (by decide)),XhY,XhY⟩,⟨XbD,XJa,XbD,XbD⟩⟩,⟨⟨Xmu,XGA,XDd,Xmu⟩,⟨XbG,(R XCl u78 78),XbG,XbG⟩,⟨Xgc,(R XBT u124 124),Xgc,Xgc⟩,⟨XcZ,XJd,XcZ,XcZ⟩⟩⟩,⟨⟨⟨Xot,bk107.2.2.1.2.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Xot⟩,⟨Xob,(zp true [35,47] [32] 0 1 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),Xob⟩,⟨XaA,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),XaA,XaA⟩,⟨XcI,XxT,XcI,XcI⟩⟩,⟨⟨Xlj,(zb 9 0 (by decide)),Xvy,Xlj⟩,⟨Xfe,XII,Xfe,Xfe⟩,⟨XiY,Xxm,XiY,XiY⟩,⟨XiN,(R XEw u16 16),XiN,XiN⟩⟩,⟨⟨XoM,XEn,(R XGj u16 16),XoM⟩,⟨XjQ,XzP,XjQ,XjQ⟩,⟨XsL,XIg,XsL,XsL⟩,⟨XbM,XIq,XbM,XbM⟩⟩,⟨⟨(R Xme u78 78),(zb 54 0 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),(R Xme u78 78)⟩,⟨XbP,(R Xxv u78 78),XbP,XbP⟩,⟨XfC,(zp true [28,41,47] [] 0 0 (by decide)),XfC,XfC⟩,⟨XsM,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),XsM,XsM⟩⟩⟩,⟨⟨⟨Xpw,(R u64 (R u62 XIO 62) 64),XCx,Xpw⟩,⟨(R u96 Xmx 96),(zp true [47,62] [32] 0 1 (by decide)),XzC,(R u96 Xmx 96)⟩,⟨(R XhV u28 28),(R XCO u124 124),(R XhV u28 28),(R XhV u28 28)⟩,⟨XgV,Xul,XgV,XgV⟩⟩,⟨⟨Xln,Xvd,(R XuM u16 16),Xln⟩,⟨(R u92 Xfn 92),(R XHX u124 124),(R u92 Xfn 92),(R u92 Xfn 92)⟩,⟨Xbd,(zp true [21,28,38] [] 0 0 (by decide)),Xbd,Xbd⟩,⟨XkP,XEJ,XkP,XkP⟩⟩,⟨⟨XoQ,XBt,(R XFz u16 16),XoQ⟩,⟨Xhq,(zp true [11,37,62] [] 0 0 (by decide)),Xhq,Xhq⟩,⟨Xit,(zp true [25,37,47] [] 0 0 (by decide)),Xit,Xit⟩,⟨XgI,(R XID u95 95),XgI,XgI⟩⟩,⟨⟨XmR,Xrl,(zp false [18,23,57] [] 0 0 (by decide)),XmR⟩,⟨(R (R XsN u32 32) u56 56),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R (R XsN u32 32) u56 56),(R (R XsN u32 32) u56 56)⟩,⟨Xdb,(R Xut u124 124),Xdb,Xdb⟩,⟨(R XsO u56 56),XuT,(R XsO u56 56),(R XsO u56 56)⟩⟩⟩,⟨⟨⟨XmW,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64),(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),XmW⟩,⟨XsP,(R XEF u78 78),XsP,XsP⟩,⟨(R u96 (R u92 XeJ 92) 96),XwZ,(R u96 (R u92 XeJ 92) 96),(R u96 (R u92 XeJ 92) 96)⟩,⟨XsQ,Xuw,XsQ,XsQ⟩⟩,⟨⟨Xlr,XCf,XBN,Xlr⟩,⟨Xhz,XuK,Xhz,Xhz⟩,⟨XhP,(zp true [21,41,62] [] 0 0 (by decide)),XhP,XhP⟩,⟨(R XgP u128 128),XIM,(R XgP u128 128),(R XgP u128 128)⟩⟩,⟨⟨XoU,XEo,(R (R XxZ u16 16) u95 95),XoU⟩,⟨Xbx,(R XAc u78 78),Xbx,Xbx⟩,⟨XfT,(R XDC u124 124),XfT,XfT⟩,⟨XdA,(R XBd u95 95),XdA,XdA⟩⟩,⟨⟨(R u92 XmV 92),(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),XzM,(R u92 XmV 92)⟩,⟨XdD,(zp true [14,19,26] [] 0 0 (by decide)),XdD,XdD⟩,⟨Xaz,(R (R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xaz,Xaz⟩,⟨XpY,Xui,XpY,XpY⟩⟩⟩⟩,⟨⟨⟨⟨XoJ,(R (R XAP u124 124) u126 126),XAT,XoJ⟩,⟨(R Xoo u16 16),XBw,XER,(R Xoo u16 16)⟩,⟨Xgw,(zp true [14,22,47] [] 0 0 (by decide)),Xgw,Xgw⟩,⟨Xgd,XGr,Xgd,Xgd⟩⟩,⟨⟨XJA,XBG,(R XAb u16 16),XJA⟩,⟨XfP,(zp true [7,21,47] [] 0 0 (by decide)),XfP,XfP⟩,⟨(R Xjw u95 95),(zp true [19,28,62] [] 0 0 (by decide)),(R Xjw u95 95),(R Xjw u95 95)⟩,⟨XsR,XFv,XsR,XsR⟩⟩,⟨⟨Xpo,(zb 25 5 (by decide)),(R Xwn u16 16),Xpo⟩,⟨Xks,(R XFG u124 124),Xks,Xks⟩,⟨XcO,XCt,XcO,XcO⟩,⟨Xcn,(R XFy u95 95),Xcn,Xcn⟩⟩,⟨⟨Xlw,(zb 48 2 (by decide)),Xxo,Xlw⟩,⟨Xcq,(R (R Xvz u78 78) u124 124),Xcq,Xcq⟩,⟨XgK,(R XFO u124 124),XgK,XgK⟩,⟨Xqm,(R XFo u16 16),Xqm,Xqm⟩⟩⟩,⟨⟨⟨Xml,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28),(R XBi u16 16),Xml⟩,⟨(R Xos u95 95),(zp true [37,62] [32] 0 1 (by decide)),(R XtK u95 95),(R Xos u95 95)⟩,⟨(R u92 XiF 92),(zp true [14,28,47] [] 0 0 (by decide)),(R u92 XiF 92),(R u92 XiF 92)⟩,⟨Xai,XyT,Xai,Xai⟩⟩,⟨⟨XlA,XDA,Xwv,XlA⟩,⟨Xdn,(zp true [7,25,62] [] 0 0 (by decide)),Xdn,Xdn⟩,⟨(R XjG u32 32),(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R XjG u32 32),(R XjG u32 32)⟩,⟨(R u109 Xjv 109),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u109 Xjv 109),(R u109 Xjv 109)⟩⟩,⟨⟨Xpd,(zb 30 2 (by decide)),(R XHe u16 16),Xpd⟩,⟨XkB,XHE,XkB,XkB⟩,⟨Xjz,(zp true [25,26,47] [] 0 0 (by decide)),Xjz,Xjz⟩,⟨Xhg,XFK,Xhg,Xhg⟩⟩,⟨⟨(R XpW u78 78),(zb 54 5 (by decide)),XxA,(R XpW u78 78)⟩,⟨(R Xcy u95 95),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Xcy u95 95),(R Xcy u95 95)⟩,⟨XdC,(R Xwh u124 124),XdC,XdC⟩,⟨XqN,(zp false [3,9,39] [] 0 0 (by decide)),XqN,XqN⟩⟩⟩,⟨⟨⟨XpM,(zs 62 (by decide)),XHq,XpM⟩,⟨(R u49 XmO 49),(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),XAB,(R u49 XmO 49)⟩,⟨(R u92 Xdu 92),(R (R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R u92 Xdu 92),(R u92 Xdu 92)⟩,⟨XhF,Xvj,XhF,XhF⟩⟩,⟨⟨XlE,(zb 14 4 (by decide)),XvR,XlE⟩,⟨(R u92 XcN 92),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 XcN 92),(R u92 XcN 92)⟩,⟨(R XsS u32 32),(R XvD u124 124),(R XsS u32 32),(R XsS u32 32)⟩,⟨(R u45 XsT 45),XBZ,(R u45 XsT 45),(R u45 XsT 45)⟩⟩,⟨⟨Xph,XyC,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Xph⟩,⟨Xfq,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xfq,Xfq⟩,⟨Xjb,(zp true [25,38,47] [] 0 0 (by decide)),Xjb,Xjb⟩,⟨Xhp,XFX,Xhp,Xhp⟩⟩,⟨⟨(R (R Xnh u16 16) u28 28),XBS,XwE,(R (R Xnh u16 16) u28 28)⟩,⟨XsU,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),XsU,XsU⟩,⟨XsV,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),XsV,XsV⟩,⟨XpZ,XGC,XpZ,XpZ⟩⟩⟩,⟨⟨⟨Xnm,Xrl,XDH,Xnm⟩,⟨Xgp,Xyf,Xgp,Xgp⟩,⟨(R (R u92 XcJ 92) u124 124),(zp true [19,25,41] [] 0 0 (by decide)),(R (R u92 XcJ 92) u124 124),(R (R u92 XcJ 92) u124 124)⟩,⟨XsW,(R Xvx u16 16),XsW,XsW⟩⟩,⟨⟨XlI,Xzk,XCN,XlI⟩,⟨Xam,XvP,Xam,Xam⟩,⟨XfZ,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),XfZ,XfZ⟩,⟨(R Xhy u128 128),(R XGi u95 95),(R Xhy u128 128),(R Xhy u128 128)⟩⟩,⟨⟨Xpl,(zb 42 1 (by decide)),(R XGK u16 16),Xpl⟩,⟨Xch,(R XHQ u78 78),Xch,Xch⟩,⟨XgC,(zp true [26,28,62] [] 0 0 (by decide)),XgC,XgC⟩,⟨XsX,(R Xyz u95 95),XsX,XsX⟩⟩,⟨⟨(R u92 Xnl 92),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R XAJ u95 95),(R u92 Xnl 92)⟩,⟨Xbz,(zp true [14,19,47] [] 0 0 (by decide)),Xbz,Xbz⟩,⟨Xbi,(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xbi,Xbi⟩,⟨Xqb,XFP,Xqb,Xqb⟩⟩⟩⟩,⟨⟨⟨⟨Xpa,Xuo,XGc,Xpa⟩,⟨XoE,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),XGd,XoE⟩,⟨(R Xhc u28 28),(zp true [14,25,26] [] 0 0 (by decide)),(R Xhc u28 28),(R Xhc u28 28)⟩,⟨Xjt,XHp,Xjt,Xjt⟩⟩,⟨⟨Xnq,(zb 6 1 (by decide)),XAX,Xnq⟩,⟨XdN,(zp true [7,22,25] [] 0 0 (by decide)),XdN,XdN⟩,⟨(R Xkg u95 95),XDb,(R Xkg u95 95),(R Xkg u95 95)⟩,⟨XjV,(R XCz u16 16),XjV,XjV⟩⟩,⟨⟨XpF,(zb 26 4 (by decide)),(R Xxk u16 16),XpF⟩,⟨XiB,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),XiB,XiB⟩,⟨Xij,XDq,Xij,Xij⟩,⟨Xav,XGx,Xav,Xav⟩⟩,⟨⟨XJB,(zb 51 2 (by decide)),XyA,XJB⟩,⟨Xay,(R (R XHc u78 78) u124 124),Xay,Xay⟩,⟨Xhr,(zp true [28,35,62] [] 0 0 (by decide)),Xhr,Xhr⟩,⟨Xqq,XCu,Xqq,Xqq⟩⟩⟩,⟨⟨⟨XoO,bk45.2.2.2.2.1.2,(R XtJ u16 16),XoO⟩,⟨XoI,(zp true [41,62] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),XoI⟩,⟨Xjm,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Xjm,Xjm⟩,⟨XaS,XvZ,XaS,XaS⟩⟩,⟨⟨XlR,(zb 11 4 (by decide)),(R Xxu u16 16),XlR⟩,⟨XdV,XGe,XdV,XdV⟩,⟨(R u96 Xkq 96),(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Xkq 96),(R u96 Xkq 96)⟩,⟨(R u62 XsY 62),(R XyV u16 16),(R u62 XsY 62),(R u62 XsY 62)⟩⟩,⟨⟨Xpu,XFm,(R XIc u16 16),Xpu⟩,⟨XiK,XEI,XiK,XiK⟩,⟨Xkj,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Xkj,Xkj⟩,⟨XhQ,(R XGJ u95 95),XhQ,XhQ⟩⟩,⟨⟨Xny,XqP,XtH,Xny⟩,⟨XsZ,(R XFi u78 78),XsZ,XsZ⟩,⟨Xei,(R XDO u124 124),Xei,Xei⟩,⟨(R (R XqR u120 120) u126 126),(R XAw u16 16),(R (R XqR u120 120) u126 126),(R (R XqR u120 120) u126 126)⟩⟩⟩,⟨⟨⟨XoS,(R XvC u128 128),XIl,XoS⟩,⟨(R u113 XeL 113),XuV,(R u113 XeL 113),(R u113 XeL 113)⟩,⟨Xta,(zp true [19,22,26] [] 0 0 (by decide)),Xta,Xta⟩,⟨XfO,Xwl,XfO,XfO⟩⟩,⟨⟨XlV,XHK,XwL,XlV⟩,⟨Xdy,(R (R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xdy,Xdy⟩,⟨(R u96 Xjg 96),(R XHg u124 124),(R u96 Xjg 96),(R u96 Xjg 96)⟩,⟨(R u109 Xdx 109),XCY,(R u109 Xdx 109),(R u109 Xdx 109)⟩⟩,⟨⟨Xpy,XGo,(R XDz u16 16),Xpy⟩,⟨Xaf,XCX,Xaf,Xaf⟩,⟨XjJ,(zp true [25,41,47] [] 0 0 (by decide)),XjJ,XjJ⟩,⟨Xfp,Xzi,Xfp,Xfp⟩⟩,⟨⟨(R (R Xmo u16 16) u28 28),(zp true [7,47] [32] 0 1 (by decide)),XtV,(R (R Xmo u16 16) u28 28)⟩,⟨(R u96 XkM 96),(R (R XCB u78 78) u124 124),(R u96 XkM 96),(R u96 XkM 96)⟩,⟨Xtb,(R XGb u124 124),Xtb,Xtb⟩,⟨(R Xqc u120 120),XHA,(R Xqc u120 120),(R Xqc u120 120)⟩⟩⟩,⟨⟨⟨Xms,XBp,XAM,Xms⟩,⟨Xel,Xvi,Xel,Xel⟩,⟨Xaa,(zp true [19,25,62] [] 0 0 (by decide)),Xaa,Xaa⟩,⟨Xcs,XHa,Xcs,Xcs⟩⟩,⟨⟨XlZ,(zb 21 3 (by decide)),(zp false [9,29,39] [] 0 0 (by decide)),XlZ⟩,⟨Xis,XDv,Xis,Xis⟩,⟨XgH,XxC,XgH,XgH⟩,⟨XcW,XHd,XcW,XcW⟩⟩,⟨⟨Xon,XFB,XIE,Xon⟩,⟨Xap,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Xap,Xap⟩,⟨Xhi,(R XEC u124 124),Xhi,Xhi⟩,⟨(R Xtc u56 56),XvE,(R Xtc u56 56),(R Xtc u56 56)⟩⟩,⟨⟨Xlc,Xzl,Xuj,Xlc⟩,⟨XgU,(zp true [14,21,25] [] 0 0 (by decide)),XgU,XgU⟩,⟨(R XbQ u120 120),(R Xxq u124 124),(R XbQ u120 120),(R XbQ u120 120)⟩,⟨(R u62 Xtd 62),Xzb,(R u62 Xtd 62),(R u62 Xtd 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 57 0 [59,41,25] (by decide)),(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk1.1.1.1.1.2.2⟩,⟨XoV,(zp true [25,35] [32] 0 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),XoV⟩,⟨Xkn,(zp true [14,21,38] [] 0 0 (by decide)),Xkn,Xkn⟩,⟨(R u45 Xcz 45),XtI,(R u45 Xcz 45),(R u45 Xcz 45)⟩⟩,⟨⟨Xlu,(zb 2 3 (by decide)),(R (zp false [5,30,53] [] 0 0 (by decide)) u95 95),Xlu⟩,⟨XeV,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),XeV,XeV⟩,⟨Xdw,(R XIC u124 124),Xdw,Xdw⟩,⟨(R Xdm u124 124),(R Xxt u95 95),(R Xdm u124 124),(R Xdm u124 124)⟩⟩,⟨⟨XJD,(zb 23 5 (by decide)),XIA,XJD⟩,⟨XbE,(zp true [11,19,47] [] 0 0 (by decide)),XbE,XbE⟩,⟨XjX,(zp true [22,26,38] [] 0 0 (by decide)),XjX,XjX⟩,⟨XdH,Xxw,XdH,XdH⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 47 0 (by decide)),XFY,bk65.2.2.2.2.1.1⟩,⟨XdK,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),XdK,XdK⟩,⟨XkC,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),XkC,XkC⟩,⟨(R XhB u124 124),XEl,(R XhB u124 124),(R XhB u124 124)⟩⟩⟩,⟨⟨⟨Xpr,bk107.2.2.2.1.1,XGY,Xpr⟩,⟨(R XoZ u16 16),(R XyG u124 124),Xxs,(R XoZ u16 16)⟩,⟨(R u92 XhM 92),(zp true [14,25,62] [] 0 0 (by decide)),(R u92 XhM 92),(R u92 XhM 92)⟩,⟨XeI,(zp false [3,39] [40] 1 0 (by decide)),XeI,XeI⟩⟩,⟨⟨Xmi,XCE,Xyt,Xmi⟩,⟨Xhe,XAV,Xhe,Xhe⟩,⟨XaU,XAg,XaU,XaU⟩,⟨XaJ,(R XHt u16 16),XaJ,XaJ⟩⟩,⟨⟨XkT,XHj,(R (R XIN u16 16) u95 95),XkT⟩,⟨XbN,(zp true [11,25,62] [] 0 0 (by decide)),XbN,XbN⟩,⟨Xte,(R XAv u124 124),Xte,Xte⟩,⟨XdP,XwN,XdP,XdP⟩⟩,⟨⟨Xnc,(zb 53 2 (by decide)),XDo,Xnc⟩,⟨XdS,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),XdS,XdS⟩,⟨XkL,(zp true [28,38,47] [] 0 0 (by decide)),XkL,XkL⟩,⟨XqG,(zp false [3,6,20] [] 0 0 (by decide)),XqG,XqG⟩⟩⟩,⟨⟨⟨XlD,bk109.2.2.1.2.1,XuI,XlD⟩,⟨(R u96 Xnv 96),(R XAy u124 124),XCy,(R u96 Xnv 96)⟩,⟨XcA,(R XyX u124 124),XcA,XcA⟩,⟨(R u43 XiW 43),XAL,(R u43 XiW 43),(R u43 XiW 43)⟩⟩,⟨⟨Xmm,Xya,(R XBC u16 16),Xmm⟩,⟨(R u92 Xhn 92),XGZ,(R u92 Xhn 92),(R u92 Xhn 92)⟩,⟨Xiz,(zp true [21,25,62] [] 0 0 (by decide)),Xiz,Xiz⟩,⟨(R u62 XcK 62),XwW,(R u62 XcK 62),(R u62 XcK 62)⟩⟩,⟨⟨(R XkX u16 16),XxB,(R XtQ u16 16),(R XkX u16 16)⟩,⟨Xjr,(zp true [11,37,47] [] 0 0 (by decide)),Xjr,Xjr⟩,⟨XcY,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),XcY,XcY⟩,⟨XiJ,Xxa,XiJ,XiJ⟩⟩,⟨⟨XnP,(zb 59 4 (by decide)),(R XCv u95 95),XnP⟩,⟨(R Xtf u56 56),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Xtf u56 56),(R Xtf u56 56)⟩,⟨XhD,(R XAS u124 124),XhD,XhD⟩,⟨Xtg,(R XxQ u16 16),Xtg,Xtg⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64),XuX,bk1.2.1.1.2.2.1⟩,⟨XcU,(R XDF u78 78),XcU,XcU⟩,⟨(R u96 (R u92 Xju 92) 96),(zp true [19,22,47] [] 0 0 (by decide)),(R u96 (R u92 Xju 92) 96),(R u96 (R u92 Xju 92) 96)⟩,⟨Xje,XAW,Xje,Xje⟩⟩,⟨⟨Xla,Xus,XIo,Xla⟩,⟨(R u92 Xjy 92),(R XBA u78 78),(R u92 Xjy 92),(R u92 Xjy 92)⟩,⟨(R u113 XjO 113),(R XBq u124 124),(R u113 XjO 113),(R u113 XjO 113)⟩,⟨(R Xth u16 16),Xxj,(R Xth u16 16),(R Xth u16 16)⟩⟩,⟨⟨Xlb,XHk,(R XEA u16 16),Xlb⟩,⟨XdB,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),XdB,XdB⟩,⟨Xti,XzK,Xti,Xti⟩,⟨XfA,(R XDY u95 95),XfA,XfA⟩⟩,⟨⟨(R u92 XnT 92),(zp true [11,35] [32] 0 1 (by decide)),XyS,(R u92 XnT 92)⟩,⟨Xtj,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Xtj,Xtj⟩,⟨Xfb,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xfb,Xfb⟩,⟨Xqs,(zp false [3,20,29] [] 0 0 (by decide)),Xqs,Xqs⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,XDK,(zp false [3,39,54] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Xpm,(zp true [25,47] [32] 0 1 (by decide)),XHN,Xpm⟩,⟨Xiw,(zp true [14,21,62] [] 0 0 (by decide)),Xiw,Xiw⟩,⟨(R u109 XkE 109),XuH,(R u109 XkE 109),(R u109 XkE 109)⟩⟩,⟨⟨XlL,(zb 5 0 (by decide)),(zp false [6,9,57] [] 0 0 (by decide)),XlL⟩,⟨Xat,(zp true [7,21,35] [] 0 0 (by decide)),Xat,Xat⟩,⟨XiO,(zp true [19,28,47] [] 0 0 (by decide)),XiO,XiO⟩,⟨Xbk,XtM,Xbk,Xbk⟩⟩,⟨⟨Xlv,XuC,(R Xzg u16 16),Xlv⟩,⟨Xco,XxU,Xco,Xco⟩,⟨XkI,(zp true [22,28,47] [] 0 0 (by decide)),XkI,XkI⟩,⟨Xen,XtP,Xen,Xen⟩⟩,⟨⟨XJH,(zb 47 5 (by decide)),XGW,XJH⟩,⟨Xeq,(R XGh u78 78),Xeq,Xeq⟩,⟨XiL,(zp true [26,47,62] [] 0 0 (by decide)),XiL,XiL⟩,⟨XfK,XtG,XfK,XfK⟩⟩⟩,⟨⟨⟨XpI,(R Xzh u124 124),(R XEc u16 16),XpI⟩,⟨Xpq,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(zp false [24,53,57] [] 0 0 (by decide)),Xpq⟩,⟨Xtk,(R Xuc u124 124),Xtk,Xtk⟩,⟨Xft,XBK,Xft,Xft⟩⟩,⟨⟨Xmy,(zb 9 2 (by decide)),Xzp,Xmy⟩,⟨XhO,(zp true [7,25,28] [] 0 0 (by decide)),XhO,XhO⟩,⟨(R u62 XbC 62),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u62 XbC 62),(R u62 XbC 62)⟩,⟨Xbt,(R XIn u16 16),Xbt,Xbt⟩⟩,⟨⟨Xlk,XIe,(R XvB u16 16),Xlk⟩,⟨Xcw,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Xcw,Xcw⟩,⟨Xeg,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),Xeg,Xeg⟩,⟨Xtl,(R Xud u95 95),Xtl,Xtl⟩⟩,⟨⟨(R Xns u78 78),(zb 54 1 (by decide)),XAs,(R Xns u78 78)⟩,⟨(R Xey u95 95),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R Xey u95 95),(R Xey u95 95)⟩,⟨Xim,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xim,Xim⟩,⟨(R u62 Xqo 62),(zp false [3,6,39] [] 0 0 (by decide)),(R u62 Xqo 62),(R u62 Xqo 62)⟩⟩⟩,⟨⟨⟨XlU,(R u64 (R u62 XuA 62) 64),(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),XlU⟩,⟨(R XnM u78 78),(R (R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120) u124 124),XDu,(R XnM u78 78)⟩,⟨(R Xtm u28 28),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Xtm u28 28),(R Xtm u28 28)⟩,⟨XjE,Xyg,XjE,XjE⟩⟩,⟨⟨XmC,XyZ,XyL,XmC⟩,⟨XhX,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),XhX,XhX⟩,⟨Xtn,(zp true [21,28,41] [] 0 0 (by decide)),Xtn,Xtn⟩,⟨Xab,(R XIz u95 95),Xab,Xab⟩⟩,⟨⟨Xlo,XFn,(R XuP u16 16),Xlo⟩,⟨XjZ,(zp true [11,38,47] [] 0 0 (by decide)),XjZ,XjZ⟩,⟨XaX,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),XaX,XaX⟩,⟨Xjq,(R Xuq u95 95),Xjq,Xjq⟩⟩,⟨⟨Xog,(zb 61 1 (by decide)),XDs,Xog⟩,⟨(R u96 XeH 96),(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u96 XeH 96),(R u96 XeH 96)⟩,⟨XfM,(R (R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),XfM,XfM⟩,⟨(R Xto u56 56),XyR,(R Xto u56 56),(R Xto u56 56)⟩⟩⟩,⟨⟨⟨Xol,XAp,XCK,Xol⟩,⟨XaT,(zp true [7,14,21] [] 0 0 (by decide)),XaT,XaT⟩,⟨(R u96 (R u92 Xhu 92) 96),(zp true [19,25,26] [] 0 0 (by decide)),(R u96 (R u92 Xhu 92) 96),(R u96 (R u92 Xhu 92) 96)⟩,⟨Xes,Xys,Xes,Xes⟩⟩,⟨⟨XmG,(zb 18 5 (by decide)),XFI,XmG⟩,⟨Xtp,(zp true [11,14,28] [] 0 0 (by decide)),Xtp,Xtp⟩,⟨Xkz,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Xkz,Xkz⟩,⟨Xjx,Xuz,Xjx,Xjx⟩⟩,⟨⟨Xls,(zb 41 4 (by decide)),(R (R XBQ u16 16) u95 95),Xls⟩,⟨Xeh,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Xeh,Xeh⟩,⟨XiC,(zp true [26,28,35] [] 0 0 (by decide)),XiC,XiC⟩,⟨Xgk,(R XFa u95 95),Xgk,Xgk⟩⟩,⟨⟨(R u92 Xok 92),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),XDE,(R u92 Xok 92)⟩,⟨Xgn,(zp true [14,19,28] [] 0 0 (by decide)),Xgn,Xgn⟩,⟨Xdk,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Xdk,Xdk⟩,⟨Xqj,(R Xyd u95 95),Xqj,Xqj⟩⟩⟩⟩,⟨⟨⟨⟨Xlh,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124),(R XEQ u16 16),Xlh⟩,⟨(R XpD u16 16),(zp true [26,47] [32] 0 1 (by decide)),XIH,(R XpD u16 16)⟩,⟨Xjd,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Xjd,Xjd⟩,⟨Xbr,XvM,Xbr,Xbr⟩⟩,⟨⟨XJI,XFA,(R (R XDS u16 16) u95 95),XJI⟩,⟨Xtq,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Xtq,Xtq⟩,⟨(R Xcc u95 95),XFW,(R Xcc u95 95),(R Xcc u95 95)⟩,⟨(R u45 XbS 45),XuL,(R u45 XbS 45),(R u45 XbS 45)⟩⟩,⟨⟨XlM,(zb 26 0 (by decide)),(R XAe u16 16),XlM⟩,⟨Xaw,(zp true [11,22,28] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨Xtr,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u120 120),Xtr,Xtr⟩,⟨XeX,(R XuO u95 95),XeX,XeX⟩⟩,⟨⟨XmL,XvW,XBe,XmL⟩,⟨Xts,(R Xzq u78 78),Xts,Xts⟩,⟨Xjs,(zp true [28,35,47] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨Xqz,(zp false [3,5,17] [] 0 0 (by decide)),Xqz,Xqz⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,XDa,(R (R XFe u16 16) u95 95),bk1.1.2.1.2.2.1⟩,⟨(R XpH u95 95),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R XxH u95 95),(R XpH u95 95)⟩,⟨(R u92 Xbj 92),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Xbj 92),(R u92 Xbj 92)⟩,⟨XcT,XCJ,XcT,XcT⟩⟩,⟨⟨XmP,XHy,(zp false [6,29,57] [] 0 0 (by decide)),XmP⟩,⟨XfY,Xyr,XfY,XfY⟩,⟨(R u96 Xcm 96),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u96 Xcm 96),(R u96 Xcm 96)⟩,⟨Xcb,(R XBM u16 16),Xcb,Xcb⟩⟩,⟨⟨XlB,(zb 30 3 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),XlB⟩,⟨XaF,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),XaF,XaF⟩,⟨Xcf,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Xcf,Xcf⟩,⟨XjP,Xvb,XjP,XjP⟩⟩,⟨⟨XJK,XDB,XBs,XJK⟩,⟨(R Xfj u95 95),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Xfj u95 95),(R Xfj u95 95)⟩,⟨Xgm,XzW,Xgm,Xgm⟩,⟨(R (R Xqe u120 120) u126 126),(zp false [3,9,57] [] 0 0 (by decide)),(R (R Xqe u120 120) u126 126),(R (R Xqe u120 120) u126 126)⟩⟩⟩,⟨⟨⟨XkZ,(R u64 (zu 62 0 [63,60,54] (by decide)) 64),XwH,XkZ⟩,⟨(R u49 Xod 49),(R XIj u124 124),(zp false [29,54,57] [] 0 0 (by decide)),(R u49 Xod 49)⟩,⟨(R u92 Xge 92),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Xge 92),(R u92 Xge 92)⟩,⟨Xko,Xzd,Xko,Xko⟩⟩,⟨⟨XmT,Xwg,XzF,XmT⟩,⟨Xfy,(R XIX u124 124),Xfy,Xfy⟩,⟨(R Xtt u32 32),Xzu,(R Xtt u32 32),(R Xtt u32 32)⟩,⟨(R u45 Xih 45),XFT,(R u45 Xih 45),(R u45 Xih 45)⟩⟩,⟨⟨XlF,XCs,(R XGy u16 16),XlF⟩,⟨Xia,(R Xvl u124 124),Xia,Xia⟩,⟨XbF,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),XbF,XbF⟩,⟨XjY,(zp false [29,53] [40] 0 0 (by decide)),XjY,XjY⟩⟩,⟨⟨(R Xow u16 16),XFN,XAx,(R Xow u16 16)⟩,⟨(R u96 XcH 96),(R (R XuN u78 78) u124 124),(R u96 XcH 96),(R u96 XcH 96)⟩,⟨Xgv,(R XCg u124 124),Xgv,Xgv⟩,⟨Xql,XvY,Xql,Xql⟩⟩⟩,⟨⟨⟨XoB,XEk,(zp false [5,24,57] [] 0 0 (by decide)),XoB⟩,⟨XiX,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),XiX,XiX⟩,⟨Xfu,(zp true [19,25,47] [] 0 0 (by decide)),Xfu,Xfu⟩,⟨Xhd,Xzo,Xhd,Xhd⟩⟩,⟨⟨(R XmX u78 78),XDe,XGI,(R XmX u78 78)⟩,⟨XcX,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),XcX,XcX⟩,⟨XiI,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),XiI,XiI⟩,⟨Xtu,XvA,Xtu,Xtu⟩⟩,⟨⟨XlJ,XxO,(R Xxb u16 16),XlJ⟩,⟨XeR,(R Xxi u78 78),XeR,XeR⟩,⟨Xjj,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Xjj,Xjj⟩,⟨Xtv,(zp false [33,39] [40] 1 0 (by decide)),Xtv,Xtv⟩⟩,⟨⟨(R u92 XoA 92),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(zp false [20,29,33] [] 0 0 (by decide)),(R u92 XoA 92)⟩,⟨Xtw,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Xtw,Xtw⟩,⟨XdT,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),XdT,XdT⟩,⟨Xqn,(zp false [3,24,39] [] 0 0 (by decide)),Xqn,Xqn⟩⟩⟩⟩,⟨⟨⟨⟨Xly,bk43.2.2.2.2.1.2,Xvu,Xly⟩,⟨(R XpT u16 16),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Xvv,(R XpT u16 16)⟩,⟨(R Xtx u28 28),(zp true [14,25,28] [] 0 0 (by decide)),(R Xtx u28 28),(R Xtx u28 28)⟩,⟨Xty,XwG,Xty,Xty⟩⟩,⟨⟨XJL,(zb 6 4 (by decide)),XEU,XJL⟩,⟨Xgy,(zp true [7,22,26] [] 0 0 (by decide)),Xgy,Xgy⟩,⟨Xak,XGU,Xak,Xak⟩,⟨XcB,(R XGu u16 16),XcB,XcB⟩⟩,⟨⟨Xmd,(zb 26 5 (by decide)),(R XBa u16 16),Xmd⟩,⟨Xbf,(R XGG u124 124),Xbf,Xbf⟩,⟨XaN,(zp true [22,38,47] [] 0 0 (by decide)),XaN,XaN⟩,⟨Xdg,XvT,Xdg,Xdg⟩⟩,⟨⟨Xoa,(zb 51 4 (by decide)),XCq,Xoa⟩,⟨Xdj,(R Xww u78 78),Xdj,Xdj⟩,⟨Xka,(zp true [28,37,47] [] 0 0 (by decide)),Xka,Xka⟩,⟨XqD,(zp false [3,5,39] [] 0 0 (by decide)),XqD,XqD⟩⟩⟩,⟨⟨⟨Xlm,bk109.2.2.2.2.2.2,(R XxG u16 16),Xlm⟩,⟨(R u96 XpX 96),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),XuJ,(R u96 XpX 96)⟩,⟨XbR,(R XFJ u124 124),XbR,XbR⟩,⟨XdE,XzN,XdE,XdE⟩⟩,⟨⟨Xnf,XAH,(R XBl u16 16),Xnf⟩,⟨XgG,Xvw,XgG,XgG⟩,⟨(R (R Xau u78 78) u126 126),(zp true [21,25,37] [] 0 0 (by decide)),(R (R Xau u78 78) u126 126),(R (R Xau u78 78) u126 126)⟩,⟨Xtz,XCM,Xtz,Xtz⟩⟩,⟨⟨XlS,(zb 33 1 (by decide)),(R Xxx u16 16),XlS⟩,⟨XtA,(zp true [11,35,47] [] 0 0 (by decide)),XtA,XtA⟩,⟨XtB,(R XBI u124 124),XtB,XtB⟩,⟨XkA,(R Xwf u95 95),XkA,XkA⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 59 0 (by decide)),XxE,bk43.1.1.1.2.2.2⟩,⟨Xds,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Xds,Xds⟩,⟨XgT,(zp true [35,37,47] [] 0 0 (by decide)),XgT,XgT⟩,⟨(R Xqh u126 126),(R XEq u16 16),(R Xqh u126 126),(R Xqh u126 126)⟩⟩⟩,⟨⟨⟨Xlq,(R (R Xzt u95 95) u128 128),(zp false [5,20,24] [] 0 0 (by decide)),Xlq⟩,⟨(R u113 Xhw 113),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 Xhw 113),(R u113 Xhw 113)⟩,⟨(R Xbs u95 95),(zp true [19,22,28] [] 0 0 (by decide)),(R Xbs u95 95),(R Xbs u95 95)⟩,⟨Xix,XAa,Xix,Xix⟩⟩,⟨⟨Xnj,Xxc,(zp false [9,18,29] [] 0 0 (by decide)),Xnj⟩,⟨(R u92 Xgi 92),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u92 Xgi 92),(R u92 Xgi 92)⟩,⟨(R u96 (R u92 XbL 92) 96),XAq,(R u96 (R u92 XbL 92) 96),(R u96 (R u92 XbL 92) 96)⟩,⟨(R u109 Xgh 109),XGR,(R u109 Xgh 109),(R u109 Xgh 109)⟩⟩,⟨⟨XlW,XvH,(R XHx u16 16),XlW⟩,⟨XcQ,(R (R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120) u124 124),XcQ,XcQ⟩,⟨Xcp,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xcp,Xcp⟩,⟨XhZ,XDc,XhZ,XhZ⟩⟩,⟨⟨(R (R XnC u16 16) u28 28),(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (zp false [18,30,51] [] 0 0 (by decide)) u95 95),(R (R XnC u16 16) u28 28)⟩,⟨(R Xah u120 120),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Xah u120 120),(R Xah u120 120)⟩,⟨XtC,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),XtC,XtC⟩,⟨(R Xqp u120 120),(zp false [3,18,39] [] 0 0 (by decide)),(R Xqp u120 120),(R Xqp u120 120)⟩⟩⟩,⟨⟨⟨XnH,Xqy,XEH,XnH⟩,⟨XgW,Xzc,XgW,XgW⟩,⟨XcL,(zp true [19,26,28] [] 0 0 (by decide)),XcL,XcL⟩,⟨Xfd,Xwu,Xfd,Xfd⟩⟩,⟨⟨Xnn,XAi,XDJ,Xnn⟩,⟨XaW,(zp true [11,19,25] [] 0 0 (by decide)),XaW,XaW⟩,⟨Xjp,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Xjp,Xjp⟩,⟨XfH,Xwx,XfH,XfH⟩⟩,⟨⟨XpC,(zb 44 2 (by decide)),Xur,XpC⟩,⟨Xda,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Xda,Xda⟩,⟨XjR,XIt,XjR,XjR⟩,⟨XgR,Xzv,XgR,XgR⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Xye,bk45.1.1.1.2.1⟩,⟨XjD,(zp true [14,21,26] [] 0 0 (by decide)),XjD,XjD⟩,⟨(R Xez u120 120),(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u124 124),(R Xez u120 120),(R Xez u120 120)⟩,⟨XtD,XCS,XtD,XtD⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
