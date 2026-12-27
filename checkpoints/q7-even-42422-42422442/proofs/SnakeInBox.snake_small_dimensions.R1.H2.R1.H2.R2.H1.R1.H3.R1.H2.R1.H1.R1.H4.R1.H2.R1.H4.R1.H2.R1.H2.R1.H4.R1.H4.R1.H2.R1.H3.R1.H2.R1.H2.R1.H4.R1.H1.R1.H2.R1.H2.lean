import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s15130 : Store4 := (node (node (node (node (node (node (lf 9518817189505810874372) (lf 8265096218100487585864) (lf 9518817189505810874372) (lf 9518817189505810874372)) (lf 97926681079912863791333380) (lf 3522875) (lf 774706000816341022)) (node (node (lf 1946378259) (lf 87970862743572) (lf 1946378259) (lf 1946378259)) (lf 9003002018649834406036) (lf 11543085084) (lf 92364077531176)) (node (node (lf 59926672416781) (lf 103358119936038) (lf 59926672416781) (lf 59926672416781)) (lf 1827023) (lf 17046683712) (lf 9150539918246993887276)) (node (lf 94902964506261946789871642) (lf 8255266875) (lf 954846689523925016) (lf 1117015860944044084))) (node (node (node (lf 1171471) (lf 9150593983432754987092) (lf 1171471) (lf 1171471)) (lf 8560262142083443769540) (lf 3440975) (lf 837756396002246686)) (node (node (lf 86441664369572064459407374) (lf 7231970434992514236436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1777753) (lf 136350046027806) (lf 6862972516317008347180)) (node (node (lf 61026184060943) (lf 9003074071839315427408) (lf 61026184060943) (lf 61026184060943)) (lf 7449927751) (lf 83567178907672) (lf 900815587818078254)) (node (lf 35738221912093) (lf 1148555359906676926) (lf 9372062965723380514840) (lf 1116992771199696950))) (node (node (node (lf 114358739894408) (lf 1044909887320358920) (lf 114358739894408) (lf 114358739894408)) (lf 100949364644900102929432590) (lf 3375457) (lf 8264979101420431556638)) (node (node (lf 10847144907794660253702) (lf 104464342564902) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 16711950553) (lf 123156845821996) (lf 8264961094718503436332)) (node (lf 11289920815357093109778) (lf 17114718383) (lf 6715389545532692463640) (lf 9371954891426951331886)) (node (lf 34638576148511) (lf 3490073) (lf 900815587817930780) (lf 8265042167208377647162))) (node (node (node (lf 3691192343) (lf 846753699786473484) (lf 3691192343) (lf 3691192343)) (lf 15101206735) (lf 3359103) (lf 9150539910550412492830)) (node (node (lf 1417261) (lf 3221569572) (lf 1417261) (lf 1417261)) (lf 2056347) (lf 12214337590) (lf 900814488574951468)) (node (lf 11437512784544503578662) (lf 2023543) (lf 927825091356950552) (lf 136347495432244)) (node (lf 140200551833759) (lf 3309867) (lf 5100797980) (lf 1117002666804314176)))) (node (node (node (node (lf 1122313) (lf 9372062992111659581512) (lf 1122313) (lf 1122313)) (lf 5302198343) (lf 3440961) (lf 7822194193255813709854)) (node (node (lf 12550660251) (lf 81367216193556) (lf 12550660251) (lf 12550660251)) (lf 581655) (lf 622620) (lf 1144006672785080360)) (node (node (lf 90673421238059478307602444) (lf 103358119936042) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12986944728738600517712) (lf 15033172044) (lf 9372062976718496792620)) (node (lf 138001528627387) (lf 16443613373) (lf 9150485864056349065240) (lf 7379535399074901999670))) (node (node (node (lf 13892837519) (lf 14161281072) (lf 13892837519) (lf 13892837519)) (lf 8560262142083443769480) (lf 3375445) (lf 954849988058710046)) (node (node (lf 8191210140627843104910) (lf 7674701299961603538964) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5973385241) (lf 95668786282536) (lf 9150368781461153497132)) (node (lf 61026049777679) (lf 13282196222757368004648) (lf 1116976278524887064) (lf 1116988373153087534)) (node (lf 1564735) (lf 8523817025) (lf 86866519113756) (lf 9371873831031705026614))) (node (node (node (lf 1220629) (lf 720657313635139596) (lf 1220629) (lf 1220629)) (lf 8191291231262545068174) (lf 3514795) (lf 86866519392286)) (node (node (lf 57727112241189) (lf 103364830920752) (lf 57727112241189) (lf 57727112241189)) (lf 16711884953) (lf 116559910174766) (lf 837764093791649836)) (node (lf 29140480991253) (lf 16040960209) (lf 7822194189957278826520) (lf 927841584031383604)) (node (lf 69823216705567) (lf 3440925) (lf 1008901980485435420) (lf 1116994970222952506))) (node (node (node (lf 10671562903) (lf 87970459992078) (lf 10671562903) (lf 10671562903)) (lf 1712329) (lf 3539327) (lf 9372062969021915398174)) (node (node (lf 59926672416811) (lf 103358119936036) (lf 59926672416811) (lf 59926672416811)) (lf 6510321693) (lf 139650191573046) (lf 9150485875051465343020)) (node (lf 135252682399894) (lf 8523800631) (lf 6863008534118911098904) (lf 1117002666804314164)) (node (lf 1144019321196298398) (lf 3162419) (lf 954873077803057180) (lf 139646433067072)))) (node (node (node (node (lf 13490135177) (lf 1117015860944044108) (lf 13490135177) (lf 13490135177)) (lf 44535120453701) (lf 3195205) (lf 783713200071098398)) (node (node (lf 10478164998020038606868) (lf 81367216209940) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1827033) (lf 16643981340) (lf 1144006672785178664)) (node (node (lf 15839109260) (lf 1062952873400696874) (lf 15839109260) (lf 15839109260)) (lf 1013431976714764448) (lf 136353267253326) (lf 819750793988456494)) (node (lf 1548349) (lf 137455329837244) (lf 1143997876692156440) (lf 9371783759039157452854))) (node (node (node (lf 10805698701) (lf 846751500763168776) (lf 10805698701) (lf 10805698701)) (lf 44535388921925) (lf 3490133) (lf 6863008537417445982238)) (node (node (lf 123705863954585) (lf 10737811492) (lf 123705863954585) (lf 123705863954585)) (lf 8120901705) (lf 136350717116456) (lf 900814488306352172)) (node (lf 130854635823246) (lf 7449960523) (lf 6862900447727854010392) (lf 1008901980485681198)) (node (lf 69823350956091) (lf 3293443) (lf 1144001175226662940) (lf 9371954895824997842998))) (node (node (node (lf 46732801155093) (lf 8559955859918876213260) (lf 46732801155093) (lf 46732801155093)) (lf 44535523156041) (lf 3178861) (lf 8265042151815214858270)) (node (node (lf 26940786647049) (lf 104464342564914) (lf 26940786647049) (lf 26940786647049)) (lf 104576584825608356753915930) (lf 12482723892) (lf 9150422824656682041388)) (node (lf 64325524299813) (lf 15839592656) (lf 783709901536215064) (lf 1008908577555300404)) (node (lf 105015911309487) (lf 3359007) (lf 113254932578332) (lf 9371873833230728282170))) (node (node (node (lf 1261021641035644936) (lf 846754799298101262) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1744981) (lf 100065759117336) (lf 1008898681950601256)) (node (node (lf 33538124898317) (lf 103358119952420) (lf 33538124898317) (lf 33538124898317)) (lf 15101305045) (lf 136351925076026) (lf 1008900880974053420)) (node (lf 16711491737) (lf 2039929) (lf 7379535382582227583000) (lf 139646433067060)) (node (lf 4362592305) (lf 3522869) (lf 954876376337989660) (lf 1008922871206674496)))) (node (node (node (node (lf 1155085) (lf 9150539936938691559502) (lf 1155085) (lf 1155085)) (lf 99135164195684672269221896) (lf 3457353) (lf 7822203200455068467230)) (node (node (lf 1302559) (lf 846758097833050132) (lf 1302559) (lf 1302559)) (lf 2023623) (lf 102265185058846) (lf 9371954888128416448552)) (node (node (lf 26941189349415) (lf 1071961172301299760) (lf 26941189349415) (lf 26941189349415)) (lf 7852597349) (lf 1144030862041055299) (lf 837765192497971246)) (node (lf 33539064504349) (lf 115457101795695841518534718) (lf 9150539907251877609496) (lf 8265042165009354391606))) (node (node (node (lf 10805682313) (lf 1044909887320277000) (lf 10805682313) (lf 10805682313)) (lf 44535388872717) (lf 3359067) (lf 9150404802561591132190)) (node (node (lf 29140078370853) (lf 10737762342) (lf 29140078370853) (lf 29140078370853)) (lf 14564368585) (lf 100067101294636) (lf 1116987273641361452)) (node (lf 35737416605737) (lf 1957999) (lf 9371657641756916432920) (lf 8265096203806836424750)) (node (lf 35738356146207) (lf 3375385) (lf 1008900880973791260) (lf 954865381221597242))) (node (node (node (lf 1736853) (lf 76969035464716) (lf 1736853) (lf 1736853)) (lf 1513262256791060552) (lf 3506553) (lf 1144001175227039774)) (node (node (lf 15637749897) (lf 1098981673909780540) (lf 15637749897) (lf 15637749897)) (lf 1810587) (lf 123151745310772) (lf 954857684640202796)) (node (lf 11363716799950764670996) (lf 66528305913909) (lf 837753097467363352) (lf 5100798004)) (node (lf 140200551866543) (lf 3490079) (lf 954865381221548060) (lf 9371954898024021098554))) (node (node (node (lf 10805780629) (lf 87970862628884) (lf 10805780629) (lf 10805780629)) (lf 102762974726248130400632852) (lf 123155503644696) (lf 837761893963087912)) (node (node (lf 26941055082509) (lf 1062952873400696868) (lf 26941055082509) (lf 26941055082509)) (lf 778319) (lf 13825065024) (lf 8265069181109560524844)) (node (lf 136351657033880) (lf 16712114409) (lf 9150422813661565763608) (lf 1144027563506122804)) (node (lf 1613893) (lf 3359035) (lf 756691602306826270) (lf 1008916274136842312))))) (node (node (node (node (node (lf 4630585349) (lf 9150539933640156676168) (lf 4630585349) (lf 4630585349)) (lf 14228717765) (lf 3350935) (lf 6862963501421172195358)) (node (node (lf 1946378251) (lf 846764700808478740) (lf 1946378251) (lf 1946378251)) (lf 729159) (lf 11677319196) (lf 927833887450071080)) (node (node (lf 33538124849165) (lf 127550328537126) (lf 33538124849165) (lf 33538124849165)) (lf 2089183) (lf 123158724870216) (lf 9371900847131911159852)) (node (lf 94905178124558541550665770) (lf 2089211) (lf 1116976278525181976) (lf 1144037459110920244))) (node (node (node (lf 25840603750411) (lf 9371954912317672259668) (lf 25840603750411) (lf 25840603750411)) (lf 7969930299079227113608) (lf 3457359) (lf 900806791724957726)) (node (node (lf 88521357582479) (lf 7674692292762348781588) (lf 88521357582479) (lf 88521357582479)) (lf 6510288981) (lf 1116979577060089886) (lf 783720898263105580)) (node (lf 34637770743847) (lf 7449927719) (lf 900803493189877784) (lf 95662612414510)) (node (lf 33538661785629) (lf 1148553160883421374) (lf 774706000279355420) (lf 1144014369366573110))) (node (node (node (lf 114359947870348) (lf 1062924286098276360) (lf 114359947870348) (lf 114359947870348)) (lf 131405532717199) (lf 3408225) (lf 9150422816960100646942)) (node (node (lf 1384489) (lf 130852622024742) (lf 1384489) (lf 1384489)) (lf 15101272217) (lf 136350985551916) (lf 9150404810258172526636)) (node (lf 33538661834789) (lf 16040714415) (lf 6862963498122637312024) (lf 9372062977818008420398)) (node (lf 69823216705591) (lf 3522841) (lf 95662612267036) (lf 9150485882748046737466))) (node (node (node (lf 2080563219) (lf 1062926485121482764) (lf 2080563219) (lf 2080563219)) (lf 1712335) (lf 3383707) (lf 9371900839435329765406)) (node (node (lf 26941055131685) (lf 103358119886884) (lf 26941055131685) (lf 26941055131685)) (lf 9224371956932425629850) (lf 116560447045686) (lf 7600959372857044434988)) (node (lf 11437512784544503578646) (lf 8523817079) (lf 1008889885857579032) (lf 139646432968756)) (node (lf 140200551768223) (lf 3457325) (lf 113254932676636) (lf 1144024264971190336)))) (node (node (node (node (lf 40134926082057) (lf 1117005965339246668) (lf 40134926082057) (lf 40134926082057)) (lf 98531217785703672605851654) (lf 3506497) (lf 8264916051025648255006)) (node (node (lf 12483543195) (lf 846758097832935444) (lf 12483543195) (lf 12483543195)) (lf 974871) (lf 13825064988) (lf 8265042157312772997160)) (node (node (lf 130304812884109) (lf 114354578391082) (lf 130304812884109) (lf 130304812884109)) (lf 123709622460577) (lf 17046683724) (lf 954858784151732270)) (node (lf 1126004373065261210) (lf 15906611389) (lf 9371846792941266337816) (lf 837769591349788726))) (node (node (node (lf 13892968591) (lf 116011094507580) (lf 13892968591) (lf 13892968591)) (lf 8560262142083443753096) (lf 3391829) (lf 1008893184392462366)) (node (node (lf 8191210140627843072142) (lf 8707800032884510294036) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6510288969) (lf 11274813480) (lf 9371729710346070769708)) (node (lf 91277957943850287122137102) (lf 16712016073) (lf 1143997876691763224) (lf 900815588086579246)) (node (lf 35738356244535) (lf 8523620417) (lf 927828389891653660) (lf 9150539923744552026166))) (node (node (node (lf 29139004465171) (lf 666609713215078412) (lf 29139004465171) (lf 29139004465171)) (lf 8781650092566125297806) (lf 3162467) (lf 954849988058808350)) (node (node (lf 26940786663433) (lf 129753110380592) (lf 26940786663433) (lf 26940786663433)) (lf 1007709) (lf 123156980039726) (lf 7600896322462261133356)) (node (lf 64324987412517) (lf 15973843176) (lf 8264916047727113371672) (lf 1008906378532012084)) (node (lf 34638307647519) (lf 3473693) (lf 4295393308) (lf 1144016568389828666))) (node (node (node (lf 12282175639) (lf 87970460073998) (lf 12282175639) (lf 12282175639)) (lf 1843409) (lf 548928) (lf 783718698434543656)) (node (node (lf 33538124898341) (lf 114354578391076) (lf 33538124898341) (lf 33538124898341)) (lf 6241820749) (lf 12482773050) (lf 9371846803936382615596)) (node (lf 12282306713) (lf 17114800375) (lf 8264961083723387158552) (lf 1144024264971190324)) (node (lf 1144019321196232862) (lf 3375413) (lf 1117002666804314140) (lf 954876376337989696)))) (node (node (node (node (lf 13490266249) (lf 1144037459110920268) (lf 13490266249) (lf 13490266249)) (lf 57729796874309) (lf 3342663) (lf 6715398556030482104350)) (node (node (lf 10478164998020038606860) (lf 846758097833033748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1777863) (lf 17046683676) (lf 9150512894450206359592)) (node (node (lf 129754989961356) (lf 936852081955274800) (lf 129754989961356) (lf 129754989961356)) (lf 1013431976714698912) (lf 123159530176596) (lf 8264961095818015064110)) (node (lf 35738222026805) (lf 137454792966332) (lf 7822347312344609701912) (lf 954863182198341686))) (node (node (node (lf 14026924173) (lf 1044909887320260616) (lf 14026924173) (lf 14026924173)) (lf 59928551710789) (lf 3539285) (lf 819741997895434270)) (node (node (lf 15100813471) (lf 10737827876) (lf 15100813471) (lf 15100813471)) (lf 5973286937) (lf 139649252048936) (lf 927836086473228332)) (node (lf 130854635823246) (lf 7181262891) (lf 7822131139562495524888) (lf 1116988373153185838)) (node (lf 35738356211759) (lf 3326211) (lf 783720896249823260) (lf 9372062982216054931510))) (node (node (node (lf 29139004465157) (lf 8707529812508821061644) (lf 29139004465157) (lf 29139004465157)) (lf 53331750412365) (lf 3482023) (lf 9150485867354883948574)) (node (node (lf 57727649128485) (lf 127554087092274) (lf 57727649128485) (lf 57727649128485)) (lf 1810643) (lf 524340) (lf 9371783753541599313964)) (node (lf 64325524299797) (lf 7852679219) (lf 7822203197156533583896) (lf 1116994970222805044)) (node (lf 105015911309471) (lf 3408159) (lf 116553870114844) (lf 9150539925943575281722))) (node (node (node (lf 1261056275853262868) (lf 846754799298150414) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 64327135043605) (lf 102264782405656) (lf 1144006672784982056)) (node (node (lf 59927477723179) (lf 134148203626532) (lf 59927477723179) (lf 59927477723179)) (lf 1843421) (lf 139650460008506) (lf 1116987273641558060)) (node (lf 12215189656) (lf 8121131113) (lf 837753098675372056) (lf 954876376337989684)) (node (lf 1441187619047702576) (lf 3359031) (lf 1117005965339246620) (lf 1117009263874179136)))) (node (node (node (node (lf 42333143932939) (lf 9150593980134220103758) (lf 42333143932939) (lf 42333143932939)) (lf 99135754527527676485877768) (lf 3539273) (lf 8264925058224903012382)) (node (node (lf 10551960982613777399830) (lf 1062930883168059412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1630359) (lf 10603724830) (lf 9372062974519473537064)) (node (node (lf 26941189349391) (lf 1098981670956531762) (lf 26941189349391) (lf 26941189349391)) (lf 7852630117) (lf 136354475212896) (lf 8264979110216524578862)) (node (lf 33539064438813) (lf 140204310388927) (lf 9371900836136794882072) (lf 9150485880549023481910))) (node (node (node (lf 14026907785) (lf 74770012258312) (lf 14026907785) (lf 14026907785)) (lf 100949364644900102929465414) (lf 3440987) (lf 9371765731446508404766)) (node (node (lf 30239724216359) (lf 10737811494) (lf 30239724216359) (lf 30239724216359)) (lf 16711885013) (lf 102266124582956) (lf 1144008871808237612)) (node (lf 1369121227842879528) (lf 69826438324303) (lf 8264898033328603856920) (lf 9150539919346505515054)) (node (lf 69823350956079) (lf 3408153) (lf 1116987273641295900) (lf 1008908577555349562))) (node (node (node (lf 14228324501) (lf 846753699786424332) (lf 14228324501) (lf 14228324501)) (lf 14027448521) (lf 3187075) (lf 7822347315643144585246)) (node (node (lf 15570641032) (lf 3221536804) (lf 15570641032) (lf 15570641032)) (lf 1728667) (lf 16643981364) (lf 1008900880973955116)) (node (lf 1499191) (lf 13724918087124272316468) (lf 83567179104280) (lf 113254932676660)) (node (lf 140200551866527) (lf 3522847) (lf 1008908577555300380) (lf 9372062984415078187066))) (node (node (node (lf 7969714099905612644488) (lf 87970862645268) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 134704470204565) (lf 136349643374616) (lf 8264979106917989695528)) (node (node (lf 59926672416805) (lf 1098981670956531748) (lf 59926672416805) (lf 59926672416805)) (lf 1040479) (lf 14227767360) (lf 9150512896649229615148)) (node (lf 16644374680) (lf 1121531563521933528) (lf 9371783742546483036184) (lf 1008922871206674484)) (node (lf 46734412161093) (lf 3391803) (lf 8264898036627138740254) (lf 1117002666804346952))))) (node (node (node (node (node (lf 2617368583) (lf 9150593976835685220424) (lf 2617368583) (lf 2617368583)) (lf 1638597) (lf 3375425) (lf 774706001621647390)) (node (node (lf 3959660571) (lf 855771900063236116) (lf 3959660571) (lf 3959660571)) (lf 974937) (lf 426012) (lf 1008898681950699560)) (node (node (lf 59927477723173) (lf 936852081955274790) (lf 59927477723173) (lf 59927477723173)) (lf 1826975) (lf 139651399532616) (lf 9150593961442522431532)) (node (lf 94905178124558541550665754) (lf 2056379) (lf 7822320290746845429784) (lf 1144050653250650164))) (node (node (node (lf 43433863667727) (lf 9372062998708729348180) (lf 43433863667727) (lf 43433863667727)) (lf 8560226109437932765320) (lf 3539279) (lf 86866519293982)) (node (node (lf 8191075032088930599054) (lf 8560136008302017871892) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5973385289) (lf 139648580960286) (lf 7822203208151649861676)) (node (lf 25841409253391) (lf 6912794663) (lf 83567984214040) (lf 954858784151830574)) (node (lf 12685107373) (lf 9408965512754617893054) (lf 86865713807388) (lf 8265069186607118663734))) (node (node (node (lf 114359947870344) (lf 8560136001704948105224) (lf 114359947870344) (lf 114359947870344)) (lf 131405532684431) (lf 3440993) (lf 9371783745845017919518)) (node (node (lf 26940786663461) (lf 10737811498) (lf 26940786663461) (lf 26940786663461)) (lf 16711885001) (lf 139649520484396) (lf 9371765739143089799212)) (node (lf 33538661834773) (lf 139654017433774) (lf 774702703086764056) (lf 100059853537332)) (node (lf 34638576082975) (lf 3375389) (lf 927837185984806940) (lf 9371846811632964010042))) (node (node (node (lf 2080563207) (lf 846753699786522636) (lf 2080563207) (lf 2080563207)) (lf 15101206729) (lf 3408255) (lf 9150593953745941037086)) (node (node (lf 33538393350187) (lf 114354578341924) (lf 33538393350187) (lf 33538393350187)) (lf 6510321749) (lf 123157516910646) (lf 7822320301741961707564)) (node (lf 11437512784544503480342) (lf 8121147447) (lf 1116976278525083672) (lf 954873077803057204)) (node (lf 860289795624386718) (lf 3359023) (lf 116553870213148) (lf 123151745384512)))) (node (node (node (node (lf 9740205143286557491204) (lf 1117009263874179148) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 13893181639) (lf 3522881) (lf 9150359766565317345310)) (node (node (lf 10478020865789331144716) (lf 1062930883167944724) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 103367511432038938879508502) (lf 14227767324) (lf 9371846801737359360040)) (node (node (lf 12617883788) (lf 129749620228138) (lf 12617883788) (lf 12617883788)) (lf 1013431976714764496) (lf 116562057658446) (lf 1008901980485484590)) (node (lf 137451571470490) (lf 137455329968348) (lf 1008889885857775640) (lf 8264979114614571089974))) (node (node (node (lf 113261375897743) (lf 74769341120520) (lf 113261375897743) (lf 113261375897743)) (lf 5302231115) (lf 3424597) (lf 1116979577059967006)) (node (node (lf 8191210140077751713934) (lf 10737729572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8120967257) (lf 116559507521576) (lf 837764092583641132)) (node (lf 15973466287) (lf 16712016041) (lf 6346391613663047041048) (lf 7600959373956556062766)) (node (lf 35738356244527) (lf 8120967233) (lf 954849988058529820) (lf 9371900852629469298742))) (node (node (node (lf 29139004497941) (lf 666609713886167052) (lf 29139004497941) (lf 29139004497941)) (lf 8781650092566125265038) (lf 3309923) (lf 1116979577060065310)) (node (node (lf 57727649128487) (lf 130852622024752) (lf 57727649128487) (lf 57727649128487)) (lf 761883) (lf 136351119769646) (lf 7822257251347178405932)) (node (lf 64324987412501) (lf 15973843152) (lf 9150359763266782461976) (lf 1144014369366392884)) (node (lf 69823216672799) (lf 3490077) (lf 109955995041820) (lf 8265069188806141919290))) (node (node (node (lf 12282224791) (lf 1071944681774759950) (lf 12282224791) (lf 12282224791)) (lf 696403) (lf 94568200896536) (lf 8264925063722461151272)) (node (node (lf 24741897609229) (lf 127550328537124) (lf 24741897609229) (lf 24741897609229)) (lf 6241820701) (lf 116560715481146) (lf 927836086473424940)) (node (lf 16711606441) (lf 16712130743) (lf 9371765728147973521432) (lf 123151745384500)) (node (lf 1144019320927797406) (lf 3424565) (lf 136347495530524) (lf 1117005965339246656)))) (node (node (node (node (lf 110512261243017) (lf 1144050653250650188) (lf 110512261243017) (lf 110512261243017)) (lf 44535120437257) (lf 3375433) (lf 6862972508620426952734)) (node (node (lf 85837127663780156267462668) (lf 855765297221992468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 2023641) (lf 94568603549726) (lf 9371900844932887904296)) (node (node (lf 129754989961356) (lf 1044938474622779440) (lf 129754989961356) (lf 129754989961356)) (lf 1013431976446263456) (lf 136353669906516) (lf 9150404811357684154414)) (node (lf 35738222026797) (lf 134156258083004) (lf 9150512885654113337368) (lf 1116992771199598646))) (node (node (node (lf 10805698697) (lf 74770012225544) (lf 10805698697) (lf 10805698697)) (lf 42336231399437) (lf 3359063) (lf 7822239229252087496734)) (node (node (lf 15100813465) (lf 103364830920740) (lf 15100813465) (lf 15100813465)) (lf 8120901657) (lf 95669054717996) (lf 954857684640104492)) (node (lf 35737416622125) (lf 13429720636300764741676) (lf 8264852997332330070040) (lf 1144009971320061998)) (node (lf 35738356211743) (lf 3547567) (lf 94561490010140) (lf 900822184887844922))) (node (node (node (lf 46732801187861) (lf 9002677717688710758412) (lf 46732801187861) (lf 46732801187861)) (lf 53331750412361) (lf 3178869) (lf 1008893184392658974)) (node (node (lf 57727112224777) (lf 134151156957234) (lf 57727112224777) (lf 57727112224777)) (lf 1810635) (lf 14227767348) (lf 900814488306450476)) (node (lf 64324987297813) (lf 2007157) (lf 9150368770466037219352) (lf 1144016568389681204)) (node (lf 140200551866551) (lf 3440927) (lf 136347495333916) (lf 9371900854828492554298))) (node (node (node (lf 1261056275853262856) (lf 855761998687125518) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 102762974726248130400632900) (lf 10201071640) (lf 8264961092519480180776)) (node (node (lf 59926403964941) (lf 936852081955274788) (lf 59926403964941) (lf 59926403964941)) (lf 1810645) (lf 13422362688) (lf 1144008871808434220)) (node (lf 16644489384) (lf 13872496543863466164312) (lf 7822257240352062128152) (lf 1008919572671742004)) (node (lf 565315) (lf 3424567) (lf 1117009263874179100) (lf 1144030862041055296)))) (node (node (node (node (lf 42334217805837) (lf 9371954909019137376334) (lf 42334217805837) (lf 42334217805837)) (lf 128106595147973) (lf 3359055) (lf 9150368773764572102686)) (node (node (lf 10551960982613777399822) (lf 1098959680723894292) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 2023575) (lf 116558836432926) (lf 783720896652492844)) (node (node (lf 26941189316623) (lf 8560226102284798001212) (lf 26941189316623) (lf 26941189316623)) (lf 7852564549) (lf 139653010145376) (lf 9150422825756193669166)) (node (lf 35738221977645) (lf 1148555360443678942) (lf 9150593950447406153752) (lf 9371846809433940754486))) (node (node (node (lf 14027071629) (lf 846751500763267080) (lf 14027071629) (lf 14027071629)) (lf 100948774286038799349235726) (lf 3539291) (lf 837756396404949022)) (node (node (lf 30239321546759) (lf 10737827878) (lf 30239321546759) (lf 30239321546759)) (lf 14564368537) (lf 11543248940) (lf 7379517379178834346028)) (node (lf 32439284441139) (lf 69826438094895) (lf 6420241640352802766872) (lf 9371900848231422787630)) (node (lf 69823350956063) (lf 3424537) (lf 1144008871808172060) (lf 1116994970222854202))) (node (node (node (lf 1677910035) (lf 1062926485121433612) (lf 1677910035) (lf 1677910035)) (lf 14027448521) (lf 3219847) (lf 9150512888952648220702)) (node (node (lf 32438747504683) (lf 103358119854116) (lf 32438747504683) (lf 32438747504683)) (lf 2056395) (lf 17046683700) (lf 1116987273641459756)) (node (lf 34638307680295) (lf 16712114389) (lf 900803493190074392) (lf 116553870213172)) (node (lf 105015642808479) (lf 3162407) (lf 1116994970222805020) (lf 109956263641152))) (node (node (node (lf 1269787) (lf 87970862678036) (lf 1269787) (lf 1269787)) (lf 9003002018649834406084) (lf 139648178307096) (lf 9150422822457658785832)) (node (node (lf 33538393350157) (lf 3221569574) (lf 33538393350157) (lf 33538393350157)) (lf 778271) (lf 15033172032) (lf 9371873825534146887724)) (node (lf 1531963) (lf 8523833451) (lf 900803493190172696) (lf 1117009263874179124)) (node (lf 55531042054213) (lf 3440955) (lf 9371702681051725103134) (lf 1144024264971223112))))) (node (node (node (node (node (lf 4765048839) (lf 9371954905720602493000) (lf 4765048839) (lf 4765048839)) (lf 1736901) (lf 3408193) (lf 7379472335485979164702)) (node (node (lf 3959676955) (lf 1062937482922655764) (lf 3959676955) (lf 3959676955)) (lf 729111) (lf 524316) (lf 1116985074618204200)) (node (node (lf 59926403915789) (lf 1044938474622779430) (lf 59926403915789) (lf 59926403915789)) (lf 1843297) (lf 14227767372) (lf 9371954890327439704108)) (node (lf 94905178124558541550600218) (lf 17114816699) (lf 8265042148516679974936) (lf 837769590544482358))) (node (node (node (lf 11745353871) (lf 9372063005305799114848) (lf 11745353871) (lf 11745353871)) (lf 8560262138234951729288) (lf 3211601) (lf 927828389891833886)) (node (node (lf 8191210140627843104918) (lf 9002857866071852417044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8120901717) (lf 94569274638376) (lf 8264925065921484406828)) (node (lf 61026049810447) (lf 66527500509225) (lf 927825091356753944) (lf 1008901980485582894)) (node (lf 12685099180) (lf 8523817057) (lf 900806791724777500) (lf 9150512902146787754038))) (node (node (node (lf 3422773267) (lf 5460875833932270125068) (lf 3422773267) (lf 3422773267)) (lf 8781650092566125297862) (lf 3490145) (lf 900806791725056030)) (node (node (lf 22542605918217) (lf 103364830920746) (lf 22542605918217) (lf 22542605918217)) (lf 14564270233) (lf 11677466670) (lf 7379535393577343860780)) (node (lf 64325524299827) (lf 16040960233) (lf 7600833261072361553944) (lf 100060658843700)) (node (lf 69823216705583) (lf 3391773) (lf 954858784151683100) (lf 1008908577555447866))) (node (node (node (lf 3691241495) (lf 1062926485121531916) (lf 3691241495) (lf 3691241495)) (lf 15101206729) (lf 3506559) (lf 9371954882630858309662)) (node (node (lf 26941055131661) (lf 129749620178980) (lf 26941055131661) (lf 26941055131661)) (lf 6510321741) (lf 136351656640566) (lf 8265042159511796252716)) (node (lf 12819292311) (lf 8523800679) (lf 1143997876691959832) (lf 1008916274136809524)) (node (lf 1144019321196298414) (lf 3178801) (lf 136347495432220) (lf 136347495530560)))) (node (node (node (node (lf 11342651529) (lf 1144030862041055308) (lf 11342651529) (lf 11342651529)) (lf 13826064583) (lf 3547567) (lf 9371720695450234617886)) (node (node (lf 10478164980977407000588) (lf 1098959680723779604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1777875) (lf 15033171996) (lf 1008898681950797864)) (node (node (lf 15839232173) (lf 936852081955274794) (lf 15839232173) (lf 15839232173)) (lf 8302034753247350751392) (lf 123159127523406) (lf 6863008546213539004462)) (node (lf 137451705688218) (lf 137455329968316) (lf 1116976278525280280) (lf 9150422830154240180278))) (node (node (node (lf 9597722761) (lf 74770012209160) (lf 9597722761) (lf 9597722761)) (lf 1687755) (lf 3473749) (lf 1144001175226843166)) (node (node (lf 10805829785) (lf 10737762340) (lf 10805829785) (lf 10805829785)) (lf 6510288921) (lf 123156577386536) (lf 94562295382060)) (node (lf 15973343374) (lf 15638012073) (lf 711652307498156056) (lf 8265042160611307880494)) (node (lf 35738356244511) (lf 3195139) (lf 1116979577059786780) (lf 9150593966940080570422))) (node (node (node (lf 46731190542357) (lf 7010429357724455305228) (lf 46731190542357) (lf 46731190542357)) (lf 1712209) (lf 3342697) (lf 7822320294045380313118)) (node (node (lf 57727112241161) (lf 103364830920754) (lf 57727112241161) (lf 57727112241161)) (lf 1007643) (lf 139649654702126) (lf 8264979109117012951084)) (node (lf 33538661720085) (lf 15973810384) (lf 9371720692151699734552) (lf 954865381221548084)) (node (lf 69823216607263) (lf 3522845) (lf 5100699676) (lf 9150512904345811009594))) (node (node (node (lf 1253401) (lf 846754799298068494) (lf 1253401) (lf 1253401)) (lf 1745107) (lf 10200973336) (lf 9371729708147047514152)) (node (node (lf 59926403964965) (lf 129749620228132) (lf 59926403964965) (lf 59926403964965)) (lf 6241755165) (lf 123157785346106) (lf 954857684640301100)) (node (lf 16711606425) (lf 17114783927) (lf 837753097870065688) (lf 136347495530548)) (node (lf 4362592317) (lf 3506485) (lf 139646433067036) (lf 1144027563506122816)))) (node (node (node (node (lf 109962438312073) (lf 8265096221399022469198) (lf 109962438312073) (lf 109962438312073)) (lf 99135754527527676485877828) (lf 3424585) (lf 783713200876404766)) (node (node (lf 10478164998020038557708) (lf 1062930883168043028) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1777815) (lf 10603626526) (lf 9150593959243499175976)) (node (node (lf 1433647) (lf 1062952873400696880) (lf 1433647) (lf 1433647)) (lf 13060808272824844976194) (lf 139652204838996) (lf 9371765740242601426990)) (node (lf 35738222026781) (lf 2089087) (lf 8265096191712208519192) (lf 1144014369366474806))) (node (node (node (lf 14027071631) (lf 846751500763185160) (lf 14027071631) (lf 14027071631)) (lf 59928820162629) (lf 3539287) (lf 8264961087021922041886)) (node (node (lf 123156108132504) (lf 134151156957220) (lf 123156108132504) (lf 123156108132504)) (lf 15101272277) (lf 11543150636) (lf 1008900880973856812)) (node (lf 35737416622121) (lf 1941677) (lf 9150296712871999160344) (lf 9150512897748741242926)) (node (lf 69823350956087) (lf 3211529) (lf 954857684640038940) (lf 102259682181178))) (node (node (node (lf 1245333) (lf 76968632811532) (lf 1245333) (lf 1245333)) (lf 53331750395977) (lf 3449251) (lf 1116979577060163614)) (node (node (lf 57727649128457) (lf 855787294031331388) (lf 57727649128457) (lf 57727649128457)) (lf 2056413) (lf 15033172020) (lf 927836086473326636)) (node (lf 11363716799950764785684) (lf 64329148440629) (lf 819738698689445912) (lf 109955995140148)) (node (lf 105015911243935) (lf 3473695) (lf 139646432870428) (lf 9150593969139103825978))) (node (node (node (lf 1261056275853246472) (lf 7674692289463813898254) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 102762089264516544363790356) (lf 116558433779736) (lf 9371765736944066543656)) (node (node (lf 33538393350181) (lf 1044938474622779428) (lf 33538393350181) (lf 33538393350181)) (lf 794719) (lf 622656) (lf 7822347323339725979692)) (node (lf 16644489368) (lf 16712130805) (lf 8264979098121896673304) (lf 1117005965339246644)) (node (lf 581699) (lf 3506487) (lf 1144030862041055260) (lf 1144050653250650176)))) (node (node (node (node (lf 1409165) (lf 9372062995410194464846) (lf 1409165) (lf 1409165)) (lf 128107668906181) (lf 3408207) (lf 819741997224329246)) (node (node (lf 10551960982613777367054) (lf 7010609506107596963860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 9076798002143725928598) (lf 123155906297886) (lf 6715398563727063498796)) (node (node (lf 61026184060967) (lf 8707800059272789360708) (lf 61026184060967) (lf 61026184060967)) (lf 7047274535) (lf 139654620758136) (lf 9371783754641110941742)) (node (lf 35738221977629) (lf 1148555360443547838) (lf 9371954879332323426328) (lf 1008906378532192310))) (node (node (node (lf 87970460827784) (lf 936823494652854280) (lf 87970460827784) (lf 87970460827784)) (lf 100949364644900102929465358) (lf 3318163) (lf 7822257243650597011486)) (node (node (lf 56628540203047) (lf 103364830920742) (lf 56628540203047) (lf 56628540203047)) (lf 15101272265) (lf 116559775957036) (lf 7600878308063751618604)) (node (lf 11289920813158069854226) (lf 17114718415) (lf 774702702281457688) (lf 9150593962542034059310)) (node (lf 34638576148527) (lf 3473689) (lf 95661001654300) (lf 1144016568389730362))) (node (node (node (lf 2080579607) (lf 76969035513868) (lf 2080579607) (lf 2080579607)) (lf 15101206735) (lf 3416479) (lf 8265096195010743402526)) (node (node (lf 10994736874783114616842) (lf 127550328455204) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1663131) (lf 102266795671606) (lf 1144008871808335916)) (node (lf 11437260579116744491030) (lf 16645005524) (lf 83567984410648) (lf 123151745286196)) (node (lf 140200551833775) (lf 3326247) (lf 109955995140124) (lf 954873077803057216))) (node (node (node (lf 2080612379) (lf 87970862727188) (lf 2080612379) (lf 2080612379)) (lf 8117540287063797563540) (lf 11274616860) (lf 900812289283194920)) (node (node (lf 59927477755949) (lf 103358119886886) (lf 59927477755949) (lf 59927477755949)) (lf 1843423) (lf 16643981376) (lf 8265096202707324796972)) (node (lf 34638576115755) (lf 8523833403) (lf 83567984508952) (lf 1144030862041055284)) (node (lf 46734412128261) (lf 3506491) (lf 6420241643651337650206) (lf 9150512912042392404040))))))
set_option maxRecDepth 524288 in
private def p15130 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1af615d898e868b129c01a818d097a273448c86bd0d5e0d1235ec9cd02e5150617e86bd0a82002c02f89af00e924661d5891905420a1c14282a3055e27742a786af097124661d5819f05d201fc48c86af0a9e017c026897692330eac0cf82e9070a275c15d8919009a01542a4491985fa25043628541123224ca4e6c035097a06344ec86b7059227340cf89e102de1b024f0c94113bf0bbc378494d85da25324eec3ab033e0ba40da8941107e01244c78703133a1a924ecc18d006a12f4253816f13b1276e02a894c93b30b2425b89d785d201fc17e819f075612e4493894107a2012402a8463131e1014381899d13961a9221fc05501210636253803500fe06344eb870505fa0ea43838303133a256c35386c1037202ec493836500ce0f544c681648763000421f83b093af275c1748035031a01fc17e8385094e2764384830312b61b0c49381b500ce0f441ea846308ae11041fa899d0d5202ec0b28361050a0e7418486f3067e094c37d499d870a26724ecc3ab0319275e1d6818c9377017c039499b84de0bd44cd49b9802209a4022499d83b2062a48cc303035206e44dd869e85030bd41c882810322012404846db85fa073449146af8606256a0c6c18d0db5125602f86ae831b1b7424a83030319125636e83a702ea256c36f407784da01541ac8278806b00d417f82f3130a00d403b860d05e611442968495094d10c62248430892b0ad417982ff04ca09ac303830d00160adc304826d05da013c03883bb08be10ac13c83590c01114617f82c3062302d4188407780ee107617f80b3129d05ee231841c80ef02c40bd407180ee0a1c03843e785e60c9c13286d486eb0d8c179839106aa09941ba83270da902c617982ff0162267201ac0350929062e18189ba806b062c01a83e6868b0eac35d4035897a06441c284a7006a11442a589d7137a1c1c0b989ab00da26e401486a70df204dc0dd833d068a24624ebc1a903b6074c0eb87070d821a9c1b489d580c220fe05d89cb02ca0fcc2024451860a20fc22849d3859e0b2c04849cd809201544c786fe907f00d425384bd011206440d481db03a6075c38386c10d4e04dc05d89cb080a118c1f28069060a02bc0528021005204ac19e86f8806b129c25e8385139a074c4d5895d00da26f40b789b9006e00a401a83ab0a9e1aac37e813713a620fc00586eb06560d141a749d384a61bd24e6c4bd139a05ca4e8c3bd0811263e137898e939b0c1422883ab03b613121f3c175060a12f40e989cd07ce1c124e7c26d054e01541ac82ed04f10f9e1d483e70e0d27360e98305075a0eac1f38708939704dc0d981f293930ea438349c7875a27161d587089387074c0c749c1845e0b8a4dfc29f06f60cac107418d874e1b7a0c5c18d092a0e140ed818a937b0c0c1b5839e93770d041d049b583b60c0c228418d898a26d40c6498f86ba263a0c5c089031526e604489b7860a009c05649b587561302302c2a9132d06360c6860493670d1c1bd49b1860a11460578450831b0e140c646af80e60134357418d8112063210fc25b043d26be213809a935b25cc03949ab860a01b404480ac935302140cc804d0121269e1aa838e934b015417683591299268e176804f00be25524d0c36f12d12576182895c933f117c1fd43f388c60fca4cec2c3062110d623184350519266e15e828084cb0bfc13282bf06191036207840c8847114c211499985fe0bcc4c142278532089a4cbc04f00e5265617f894492570d94495499384d60c4a12cc13d04b12646131824c931f0bd414043db881e0f6a4c6c45707e9262e22283bd88ae0ef24c4c2f3130f0bfc4c2c2c1130709ac186496585ee021c184844108c6017c0e2896492cf259c1e84981805209224bfc06712ad25f62058949013909f6137827c92f7017c154807292f302140cb809092ef01cc4bac09112e7251c1dd493380fe017c499809a92e3109c039496f80be255a1d1c30303c60d041d1496d809e2536136894c92d70dac4b4c30307060e7a4b3c463088125961e8809a92ab0aa4136895492c7111c4b0c4490815257e13682a900be014403983b90776118c22f83d10856026c166827888c3118c230495d83a601b4497495b83aa0f9a4acc2ff129d255e17e81af010e026a216c4570859119622f846492ab09e403989538856117c1dd49518856117c1e9494f858225124a6c279129710b422b83c90121252622483d8928f117c1e3494585e60c424a1c3d108c610124a0c07f126224ce048883387a2118c1e2445180d224ba1f4c2b500e90f9e1c383dd86de0e7a085c10b003d09ee149829504f50ebe1d78000876b116c1f44395876a0f0a1c7c38f05ae0e52122c245041d0cd61ee845b07cd0c2e228833485bb118c1e8427b85fe0c2c1ce82dd048d08ae06680c51065087e1808932843b087c10e829e844b08ac1498224840f09ec103493f88be10aa49ec2ed04ee023c49dc42d08ae0f2249cc3c708be110a49bc19f03e524d61c281a5031524ce106824c8bb70bf415a805f013e01d4213c3d108c60ee2208c3d90892119a12cc08503320612100c21504020964208845d084d16e649985db032a16e2499c19703421b3a498c2fd00fe249a497c089014d24b60d5892b827a058a00ac299052a00541134929827a064c0ab4927836a248a492c07b001e05d2491c0670135) (q (ReplayFast.packedGroup 6 0xf1e182892e814f0c1405340a9860a02a21cfc303073d0f0e0e989aa815b0c1405643bf841a097411443a3858a0e86195837a86eb0e0c18842bf80a2125215cc36b07450a46215845f077601c210cc97500e105e617e805f0135059e176804f12f100d62538035097a059c150817905920aec16282c1057e0ae41c1829505220e7419f8341137a06a41748219010a065c1ba83110786106c00586d50d4a1bdc304825512c90dd60bc8167059205ca193c457082d09de136804f12f224ec13b42bf8dce1b3c37f86d90a950ae615c83ab0dbd059e0bc84bd006a0afc0b3832b07ea0dac1bd835d06aa130425d8197010a0ba425f84b70546276a0b3c4a7097a05e415f8383137a06a41b58303073a00d40b384bb010a065c1ba8311133215243054167897a0c1c15f817907060dac181839d067e26f401a83270976065c1ba8311016e069c4158167041f083c14f4375806a05e415f84bd02e60c9e1c1836b06060e741a089bd0976065c0d3832706ea05bc0f2437580d20a7c057882a864f0e0c1b58303073a0cfc10742bf897a0c9c15f86b2864f05e425e8035094e0c9c1ba83a1097a05e425389990dce152c00586d50dfe263c02480710776117c1e389df12f10e8625e8179064e129c01a837513321b3a1bac2b905d20eac375854f0dbe002c4c7804908b10c9e25e82bf064e26643834327806a12f40bc82bf064e065c0d8837507422664042816f077d0f661ec896103e50efe30581b106fe0bec0f486c106d2249c1ec844908ce0e6419c812c8743129c0b789990c161a9c360836900ce20fa1bac4bd057e02c42604327868a1b3a15fc3ab09890ae61d586d282f312f401a84a7077e0a4414a82bf07060e7c1ce81a9068205e416382b90d660ba41d6854d0da21c043548197009e04dc4bc818d86ea07ca0bcc4a7006a12f41df82bf07060a54148839d067e0d041cf81a905420e840c68327056e0864042819702f20f0c20d800b0daa102c380441b8dca1b8c30382ed009e0be4499440b8daa182435286f7004a176a1e1c53d0a8e14b4133c13705f2099a10cc33f0a861b1c36686cb0016013c10486c900e209440fd83c30432103c20d43278682109c2dc8705010a1b742a483110c1506361c1829505220e7419f833905420b0c15e86e70e0a1bfc37c832705f208243788251045a07ec11d818d042d0afe20582bf07a10f3e20783ce884f1b441d686ce8817109c4e3844708160adc36f83a90a9a1ba436c87008dbf153c37587030db3002c36ac2ed009e1166038897312f1109e16183d0877f12f436a84a7097a0efc01a86d908b20e844cc86e70d9e182c2a582b30016017c03a842712ad11664e384588db30efc36c8179870605e236ec54b0d4e1b040d6836513a91b6625e89c708161b5e17983e8877f12f41df86d58d621ace1fa84c08d630eb4261446580d202bc008807a87eb0bcc13243d187a2271438243d1875a27221dfc46506060efc05a8944877f11941c18303094e00d425e83d10d9e16e404283bf0c1606bc2a4839d06c20dbc360897f00ce0f5422b83f5125a1ada2a4c2fd06820cfc35386f9026e099e01282668a8b0944378453f8706062e0f1818a88cb129c01a84bd07a212f422cc9990815111e36883a90da5102e4e4870487a3271c1d0c38307420eb437443a1875a116404281970a8a0dbc17b86c303560e84306892307a2118c22083dd0a7d0e8618185490742078c232840b0892111c10d853e8a930d0419f846512c614fa2a2c30305ee0e7c1ce81a906820cfc29f8441088e118c22483d10816119418883ad0c1a1aa437d8025013914fe15582e905ee0eb418482550df511961d686a913961b0a22cc3ad0da10fee23283fa882b0dfc0e1825882f30c440bc43e985fe02cc4c943dd86060cfc1ce83a105320dbc0f2802b13210f06182820d04ba26021dfc38302ea0c4618281e107b9086e182833f00520e7414c8990831b05ec20a407784da09da01ac18d05e6261c253821b062200d40c682f305fe099420c829505420adc1e083e9070a01dc0d481b9073e151422c4077870a0efc03b853f0d761ac422c839d00160cfc2ed80250d6501de03f82fd126e1014203846308be0f44215809b00ee017c2a443e9826e0e1422c83e903520e7c2a2c54f0e121c0c2a0c05f009a0bb424ac35912a90fa61f483be88b31aec4ce869c87d301fc17e83e90a82256c2a7870306b2257a1f4c07f05fa249c033836507a20f542318457077210a41fa807702ca152406583e88783063417983c108310efe35c819f077d106617f89828783063415b8311006a0f0410d43e7809e25521e0c3c107521ae21e0c1bd033e0ea41dfc2fd0a9a1c0402682ed12650d1617f834486eb251c203426792fa07ca10dc18d05e60bfc01a8385094e0c4410d89850db9086e2a2805f00fe0bf415a849507720eec1df83c108c6117c229844907a20f1c20c8459013606a42a282b507ce0bcc17f821b052a0adc1cf86d90dbe0bb402783750322024210dc54505fe0c34127826704c21b5436b800b0412086a1a2c0b5129d0c460c6828185860bcc17f831080ef0bb403b418d806a01fc1c2818d097a27341a2854b00be25dc1e8846307720f1448c82a105521bfc137835d0de20bbc140497780fe0bf4498809b0d8206f435787069233265c03986ff0092) (ReplayFast.packedGroup 6 0x264e0d184bc9323066c4bf472184ae1c82344c685074e1a2246fc359080517a60da85e88aeb1f6446f878284ff081413f45738aea15ca41ac1bd1069263e03f804d11b1261e0d0897e930b00ac1a18300930725cc4dd491785320a5419789168423084421a498184ae1f7a18bc31708a925fe177801d012525f60ef839e8bd306e4387442f8bd209442f8427b83f610bc11d424784f60cfc12f82d505ae091c14c839c8477094411d430d86820c32359c6b3080925de1f683c892cf09a41a84955854e0d6403f8055033e2532231c25308c510be21782a705d609d2352c36f03aa1a9248cc383074b20fc0f2839e861b0dbc0ef83a484f70cfc12f891904f60c3249ec36f0739249e3368135094d24860de81b90e81247e1c1893c922f004c114442f884610ba481c1b9035e1c6a476c349073915d60fd857491bf0fdc3d842b1854e0ac440048db86aa1522099c339026505e60e28178915703740c34835836a06bc3c84439887220d4322423d898a08f2139c921115609cc48f42bf85d60afa469c1df134122f6477860b1219210614a829d06de249241ac1af106920fe1c1834107390f1e0eb8954861f075c1e3429384c20c3c149829704920b7c052483985d6249a41ac1ab036218ea09dc0cd027520be030883e8a930b942a4460b81c6245a105c2e90c1507de0fb820a8a970a8c172854a85830bcc160424384860b8a115c08901490326064882f0456237c068883888770bb421d422380220b1c111482f8192210447680c7120520b60cc808501211b7e22b8939135110ee02a807f0dbd096e0cf805505da2502110c881029621e20c1c25b044106060c182cf03010c4e154843a85870b0c18947bf8fea1fc41d387f28f771efc3dd83a70f791fde3fb833d0fd91b561d5869682f3021c0bc4683803203f2208c411073110e60de81b7036218c21efc2a30da90cd6342868304a61a020b0c43907bd057e0b0828b02bd04ee002831f023a04ec19a80c084fb0aec17a835d04f9035614182890612259c04d40c98192034c06680d71059032641780d5019220d2417c8db105d22ce45988bd0192234a4b8c061089525b606480cd11d11526151854892cb066421e4961928e023246dc0cf11b5257e3c087d7027a1eba4adc061128b0abc4a242cd85d2013410c4097854e2692046c08d059a025a126c2b500e502b6126824b05360b7c05648c3823a230a4aac0890151040e009810290cb25544328149028a22d24aac881119e053c459495185460ba41e982dd128e24fc220808f00ee08e4184494f823e0e6208ac359139e01540cc813d0229251602682e9135a26a249ec33707250fde1fb82410a851196135846490b7013c154807f10b50c9e01380aa842f0c9c1b9821687cf0bb403083e6926701fc0bc4861866e0e3a1fbc06710c109064a483f68143009412080a090cb220c0a1887890c30704495485b80ce25c421543ef84f204561f7815682070cbc134822481fb0cdc08a40f181e2216c07e89090206217a42dc0e301f203dc43040fd81d603b443240f181fa23a442c80f111c103f642d885701fa238a488c0e301f603dc488491781d603bc48b485b81ce039442d492f827a2342491c337021d236602f897102f122de1728278886322dc2188147124523560308072916f236445b88d4924f07ec03b48b7828622da491c151116510c621888ce9233097c17f4431829622d21f7c43107dd20fe026807290570ce41a546e387660f1236fc09b12a209e2120c4c504811b761f983b88db70cfc37146d585ca0c22296c0870a591b3e102827c8d8f0e741cf833903521b1c12046cb80fe1b6a364c07f01351b1e21283db01391ace16e809c8d4b0e1c1d2460b80fe024211dc20904750c2e18b830a8c0f259c18445db870616e61b5839c8a93152413c454b80ee152649f84430611151e129823a840f0cac11482250532081c1d145438382021c215452d839205e211fc1db070e0e7a04fc39f073a06a419c809f047e131621183d6897701444aa4243848608ba03ac06100e91256104823c85830b041864467856e2652232c2f305fd118e116823c889f0bbc027844e886f0ec421b445f86de0e7a178c2f1056e0c3222ec33f08b70e0c1ce423b845a08ea22cc38307b9115e174842688a7254c03b444f83f601dc21983950c091136030860488970bb4213844508930ef43024221841a0882223c20d044508060fa820087bb086c1ee443d85da276a17ec2fd126510ee176896c881f09b449e440385fa257a180c301132108ae065822a813b0bf404e423d85f208f213cc26d04f109d6136827481430bf4050409f85fa027a1ccc2fb0731090617c824084770be411d423f85f208fa200c40f08010fc620783f0879b11241e643af88ba0eba1f1c45307c50fb622b83ec8767118c1d943f988c60fe21f2c46307c9082e201820a8873100c227431788b6112c18b4437889a0c5a168c43d05a1104e21d82d0876710e4168428d886e0a32105c413041500061d980008857019c04dc2fd0135109e157830985ee0c2220dc069014d105e17e892688170b1c23243138606251217fc2ff06250c3e17f830e861b0bfc186427f84de09fa124c30104910c5617f831484970c0412542478602091a126c30104990e9618183a4873b0c0c1ce40ab860a02aa052c3050149))) (q (ReplayFast.packedGroup 6 0xd4218bc2790cfa0c7418b430f80d202bc18744b780a226ea240c1bd078d11b603f820b1066026a1fdc36906fe10541fd839887bf0fcc4964217842e10821e8c22902cd04964808873024a2422039c073006a12021e3c07f055220e217fc2af105d0b964a48542856f1054042819907fe0f341f041d98d6607ca039c07303b20b940b684bd056e268417f83a90dae183a17fc6d70c190ade172816d02d6076403982f305fe2684384854f0d76106415b87030a8216f217fc4bd075206f435c854d097a1b742dd8701033e0bb441a42e583b20a040bb898903b10956226897302cd076626081d900e612f41d6896b0985076625e83d102da05c423684c107560abc35d86c50d520952039c3df00e60764140817683b30f7c25e807303b205ac17f83a908da1b7415a81a9078e1ad438181d503c21b34304808705ca23621e3c4bd078e1aec0ea81e10d5a180417e85b4878f0ad40d4835911be0f1c30781d30da622dc2de43c783aa078430188b70b450bfe25e86b90a9a1b743808051078e1c2417983f50dd212e425b82fe897312f40d485bb033e0bb44e680b30c190f1e15481d503c21b441e3860c896f097c37d86f3096b0cf433c43df80e612f435884c083db07cc4b183de822f0f841e2894707e60fe4203815f030204640f9407382e211b425e816d03b2045c0398397075607b420e84c085cf0ee41dd83bd07e611844a3840902ca274c4a781f280e705b40b8898900e50b96028804d0b6d01ce25b807313ae1b1438386a9055e095646a83bb077a24fc22282e70dea16f422b824f04ae245c375407380e61bf437c86bf0bb60dac030832d04aa0e8c1bd86ed0db60aec12b86f700a207ec2a5407385ca176c19c807285cb1b1438386a9055e23541de844505c90b9e1aa835d05621c0a172c6f50b7a094c22b407389720184039825586aa130412a82e5097509561ae84be80e70dac4e283a300e60b9c12a854485cf1b9c12986e080e70aec15080730dce0b9c372407385760a8403080730de21bbc173c05107be262c46a4073847610840bd83bd088201cc361829185ce0c220ecc1d9131207640b68171096a0a4426046c38092014435e86fe852312f41d582410d8a153c03086bb0522183c0eb86d3128a16f2354c04900a21af438142918d8a12f42de804d076109061a085da83b3076414886a9075a12f20ecc6e303b212f41d684c083b31ae425e83d103be078c0ec86c30c1a1b4441f806706c2255c120892c8e1f0a5420c46e3897a0bcc37183a907ea1ba4387860d08a21ae44ea854d0da20acc1e386dd0e011c3e0ee80b102ed1b8e0d4828102ee07740ef86bb0e12153c30788df0dba1c0a36ac6e301d21b5445846e3915e1b5607d80ef118917be2f786d50cb20eb4409877112aa203c36ec2b713311b5636b83ad10251aae4e881f2832b065445543c7835e021c1e3469b8daa1a6a33cc67905491a9e0da885a85fb0bb402781af032e0bf2351c3ab07521e02350c3a70ec11a7e0d0869d826a07ca33ec04f00ed19e6214817b047509e61768278811f0bb4027808e8c630bec176826d010a059c1bf86e285c70bd4171461785ba1b22224c069015e08aa161c0b50585037606e88c6878f014446c4329804e0f1a114c4490791071e0e3833d06fe0e620b0c2c50451030606081610651054e19b81528c2b076c4b54261809e002c13046138c4607ec31445ff80d202922d9c5b30bd218c40d686128bd306ac0d986148b6706bc2f440f581ea23820bfc7190c2e0704388412382fe048c0ae870e8a7b01ac03481e485231a9c14882810a790a4635385b3097a119405985ff0cf21a74026819f12820a4434f467985de1a8a148c19f009a273414881af0d561abc350460b84da059c1e7828c887f10fc488860b121110fe47488f901d2238a215c2a900fe015446c40c9865603221f0c2ed087d0ec60cf82e912810e7633d867d075a19e2050c2090141066e042819b11550556044815487270ce422d429392561b74417415583ae24d20a9c385034a0e4a0a8c3b107c1053e16e8930829b0f64215414980a209820a3c06d136d05160cb89968253207c3f783ad103904863c28763075a1e0a08fc11f119a230c436411f823e048409488ba823f21ac08f8868828705140a4814f02a2050c44e4145828e051447d814d11e105160a2815311e5051e444888b028e223a0a7c1491132052c453414982aa053c0a4891a827f0d4c09f4291837a0bf2130c291054908f6130829281ab00940dc809d01aa08f2121c38304860e72493c927026e04e435349db817619c24ecc9cf00aa10cc1e7808c93af0cfc2ed49d583a205da0b2c36902c9273602682fc8227069408942d585ea0e0c1c6429380520a4c05982d505b209244b2c29b014922de04289649073013c46c4835809e0bf2367c16f09c110e641a8438852702cc14942b1854622da13ac2a304e90ab615682b0854b0a9441c444f85ea1b3a103c2c5040d0806154844e8007000c10049c9836a06e438a49c7836a06f43d6454980a2152248bc2c506560dec48b8172862f0c5c1ad49c586d626f61bd832d02e526be1c3830c935b07143c3420f87060e7419f830304de0af4107427585ca09d24c2c20d13090afe02f82be9357072c03f842a934b069425e4997833612f213cc04f04f126563dc81c10f25) (q (ReplayFast.packedGroup 6 0x1e4039419b8536066c1d484f30cc506fe28a8179037e0dd40bb41bf8dae0eb418f419b835a06ec3ea417983161fcc39281bf0c9605e40cd858100fe0ad43578793039610fc46c419b8b02192c02f87250fea073c49983d5077a1d74021824c82f31604325807f056a1c943dc817905ba11040cd87f5038e1fc4283829108b21faa0e3c3830c96091c1fa82d70fd61f7c1b78025038b082436382510a0d066e2c0864b02f20f6c23483d3133e07141b183a706fe0e640e387f103360ce43f584bd04be0cdc1a641bf83921b5c3f881bf06371abc0bb41bf8f720dd40df879283931b5c3df418b8636062c0e4831b07820c9c2cc8661104a06f417984190542263c3be432783920c9c18d83c10392129c33185030faa104403986bf0efd140e331807f035e13ce356877e894f0ea40e4c31b0392062e4ce88d303160b5e179870f1231062e0c582d707d107263f9858106361fd41b183c10c9607243dc8411097a1d740d184c1003a141a0e4c64b06fe14b40e483d307b6251c23483990672141c0ca8073066e09ac1a6443f80861d721e0c6d706370c6c1e087bf063714fc18d87bf07830f041d480c310450f0641083738756209218dc31b0a2a0eb4289431b8b021fc43258507133a234c22c89950fd6094c18d4329834201ca193c3a90b350c7e1d48822860302cc19442df906625fa050c25101410a6e03f80850c7d06560428990825304a40ca425987f20962131c383062218a2125c3a90e7906fe0df895b0efa0eb43ae41bf8b320eb42c04149815e2572090c75d021b0eac3bf40c3821a0eac061410d8fe60e9c3fa410580be06e436441018c6a20bc31440f392e6082a061c7f5075a2092056c4b902e501e64a1869e801701e402b40058052001400580ad0186098c0208337003d0366078810d094d030e01c86a8815b00140794043863e0404290400b84c600a400280431246007a002c00b000902a6075869a80eb01d41d683ab0e8501d63a083a90e7d005e09086a30d421d7a005c02904c60cfc05681db08b1001600b80af001602a404480290786098c11e8041034a0e140c781d700e603a41c48005020a06a400480570322092c0b9817700261af40618075075613a2061c5090a0605242894075855e01d41de840903e601cc1d58135099d001602b84d309ee121c23a84bd003a01340b980d91096213442388550186001442840a9834e0cdc088400b815e08f401c800b01b60cb405480c9064e1472064c3ab075a147a054c50109fa0e9c27f400b832200a411e8173078602a400584d30a0213ac27e84f7090e11d42618257074e13d406484fe801702a4005810588f20eac23e400b820a135c28e8509091e13bc1d482ef009a021428d82190192002c281410587561374249850b09e6130c12b83ad0a0a032428f40a98956011625983ab095d005e0148263008a00a41318043020a0d0c0148017053601b40df82df0152079c115c1a5003d005e08283430052098c11e80a5045602ac16c82df05c2069c0f383c1066e005c18085010a3e0eb428e4301860213f4193c3a90a35005e0b6816f002d0c061d383ab071a0d441bc84fe8497134c26b83ab09b90416014826304960c0416f896481ef1a2434340eb875a0ea434c40e581ee0314063810481c70c9c07280eb01c5039607288f481e703cc18cc92300e5041641e80eb1075001618c83730009039619380e511d5038e48780e3122503fe45a88c701c62322079c43f020a03cc07280ff11cd03ce47780f311c1041621f8911020a22f22b9c2b5131d15c62b9857081ef03dc47f80e3120103de07b80eb11f914ae29582bf0bed1afe0d18825101e166c00e84c0811f01fc02f8229011d1ae612b854e8b7f206440188210b462032171c7770ede1e042d18768823b047447f424984de0b8a0dfc2630491041e00e87c681cf21f443f80e7109103be38585bf009e1542074c0e901dd03d602a804d0b3503be0df80ef020e03d2077c85901de217a319c939052116ce0fd82570a95130602682b509810c6e02f82af0a9d0c2e18d830a837f03a4477890d01da219a0c9c1bf033e064c2ee41bf8baa065c3a9417f8b6605fc31981bf039618f2319c9ad0c650e86162836b07411ad60cf805507c21ace49d82a48d631f743fc83ab0ff91726393861b0e1a1ce4389825b0b91185e1e282870c2d0c7e02a804d0b01070603c8142820301442f240c18382040412c4005800a0c7c08e80c08d5b013430446a9821a03c403942e5821e10fc039412987f21012080c2e507fd033e41e80cf122903ee01d811081f304a440a8253104d03a607480f90202039c47340e981d22174071886281d303a407d88568cfb1fa42f7881482ff16cc0bf43fb856a23520e1c1c307f5183e154867c8bd306d42f44279855209e2306c269122d182615a88d8889f0af42274607855e26ea2a7c2e90a9d180e2b3804f0bad027601281b901390d961b280610869180603f809c8bff01cc208c2f302a507360e6836908221b2a2dec6d51195168e155823b02f6168a2ddc0bb10f50c9e487890b01ee23920f1c0af00d2078c19345b7804e17fa2dac1fb04ed168e22082908a9f181c364429184a60a422a6c07f12ea26ea2a2c07f12a21b2a2a1c741035a1f62261c2e90dbd13064c1808c897f0cdc4d344bb9062032c46e44b9865a) (ReplayFast.packedGroup 6 0x1ea2161c061089a05cc22583bb0472258214ec7a305420f9c030844d06aa112c1de824f08120b0c39a8023052e0a744de42c383661a7c16186f48543051c138805b01120a841e1895d022e1d04018803710260b0c383801d026a2132161c337034a0d441bc838e8543051c3d883e7089a0d541dd893f10260a943068806853706ec0d8871a849700a422440bf833e013c0dd8369089a0184173404783760da422683e700c209541dc83bb077a05cc1f98461127e0c740b28163017e011a111c325008d087e3d186b50f3908060cb819f0ea907260e4859e83df0f1c0f782008437159c2c886b50b15080603f82ed01220f241de897a83bb1e0c333825b0f61072633382fd0fb105063098624808f0d4c15482fb05da09b418b835b06fa11541cc83b5066205040238412828f0154301411783ba051a081c7d90b3e201c36c8698814301fc154819f049501964a582a480c7018410040238112075c4db400d83920b0c050821b0706072403782ed05360a8c1718055033e087c1ee82a1022e088c03f820b078a0f244a382dd085a110c03b8309058e07d40fc824f0372027423686010f4e202c0328063004624f42d981ff046e0ebc3ff83b700220894081800d068e1a4c09b88428447015415182ed0445045e12d85e90c3a045c32142a18142086c14d82e3033e087c1c183dd00aa0a8c17688d30446096c10587a70c661e82111c6430cba0a8432b420d841a088a10fc2e3033e015414d82a30142086c176899d0d5e0c9c31c871500fe082c4e483c5128e0b742218601013a0c243d080210f4e095c19f821f0f350c9e050821b05c6096c250431f834a2182171c0a109b50a6e050821b0706072417687810cca01540cf825b00fe1ebc1f083c507920b74216829b0fae255c143830d0e7e027440d825d84ba204214dc0a10f02086c332825b0d5e1eba10dc29b05460e0c188821b00aa072405082ed03c626d407383dd058e0b8c3c787a705421e82171c19f00aa045c3e787c904a616cc2a581ed0f8607e409b810307390b1e38e87330e6e0a86319882c822f04f408b429b84360e0c18880a10f5e07240f189b50e7e039c3eb895f022f02140cf8116851320b41e283f307f20712131c32f12cd086e05087810706072405789b504361d4c3bb82630092102c420845b06720b8a131c2a301420bb44bc894708860a443b7425d854a01dc12e880481ab08b412980d484bb07e4163801104ba111a12fc931036a0f62110c25303d9080e09a870481cf039c3c781b30e39072605082030aca07242bc808504420bcc132824d8b121ad42c7424b896e25cc1f0423f8ca616d432b41c98d5e0722115c61d035a190a114c1b30d550886050838303920dbc18682030b3a15942aa8055033e0dd422e85370b2a01fc10588330139080e1c181c906de0284101839f03520f1c250420387060c440e4c0a102ed05ce176860512a6183a073c1ad03561c52050c0a102e20b241b58303070625ac2dc833f068205bc0b983a50a7a06fc03dc379039209c402c835101ce02bc07d807a837f0dec4df834705a60e320b9c171059205cc0df81c9866e0e2400fc01f01e200d20dfc0e7021f06940874173870616e41b5837b068e0e3c0d280e7803e03a401a40a1931209c402d896b0352028404c80b7078e039c23780550442071a073c19f08dd02864b5827100b6028435781e1016e07240b6822911020e0c2dc834101ce21e40a588b70931039e30885f9026e21fa050c0e70142062c0b982ed04060d542378473037e11c2101c32d070616e41b589c507420a8419f8339070609c402d82ed042608ac02a8203034e0cdc1a8824f0a960c242b88443128e20b2115c5610aba168c2af42138ac615dc2c3858d010a1ad2050c0a1032e067c26840a182e602841aa831307ce021426f40a1809e0aa419683830b720cfc19c827100b60dac17683a10406069c19b8351049e084c11584c30612112c2218061127e0282115c04f0456059c1e883c500c205ec3cf879904761e92115c7c10f9a19e43e34213809e0aa417682130612112c220828900c205ec3a485470e8d084e3ba87670cf21db2101c341067e22941c78203066e23b445080731126228c10981350e5e1cb4129872a81cf09c402d836b047e02dc073822980aa013c29740e786d608fc0738883033e125a073c1a500e608ac07341bf80aa06fa0e7c6410bf61b6432840a181421e2a0e5c13903e5072615182a90a69071e03f83e10c2e10f20e2c15f023206020dfc13d12520fbc1f58287050a0f7a0cdc9db0e9506360cb819f0ea1062e0cb819f0ab105e60c683e0820b017c03f804f05da08a4048409f845a00943638289013d04060c6882c81430bb42b4878903f6183a03cc515037e05e40c580790a66154c03f83a90b360eb42cb824707060bcc1fa8593083216140128295038901e60df8179031601e41d687390cbe01fc0dc86ad0ef501e615a8179037e062c03c819b01421abc0e5841100e61a7c202840905ba0ef408281008143066c123829b038e0e0c17983f505ae24f419c850705de072420283c50d3e01cc48f81910122013413187730eca017c05041cb836606e431a41c985ba05ec082865b0476193a0e3c1ad037218fa0cdc61900fe0bcc20c829512d206a430486ad01dd01e6125819b0752198c20881050372)))) (q (q (ReplayFast.packedGroup 6 0x9c40b7875106fe06340f4874b1262073416e8339080a05c433889cb025a172200ac035000e00041d5806d037a01fc26b8055033e096c0e383e106aa0f144a3816f063e0b7420386c10f3e1b2400e86b5050e103c3cc81f906560e8c00a81cb0ce9011e19583a30532011a036c3ab093d011e008826902c100d60008007001a05bc1a2803508720774252804700da0cac15182c9002209a40b08225053207e41bd8355116e09d43a6814f085101b6151806d0e9a1dac3b880670d7101b603f825b043d011e3c8825b0ea900d60b78035068a077201ac17102de0a8c2528035033e06843a686bb036a019c19b831f0a9e0de41278350806b01fc15182ed006a015412d83e1087a19dc1e483cb128e0d5421683e308860c7c03b83090f461b1411b8239017204e4084403580fe1d3433981b512620f4c16e8947080a024c0e5801900c61aea000c007001a0004023806d131200d40de810306da0eac0c589890ac6071c1aa815880db00340038001008e0aa4240898900da0db40b683ab0c8218ac0e788b706aa0e8a023c0470af602140cb898901fa0722023c9890106011a000c007001a262405b80a3000200d403f81bd016205b41d5827100b6158c02a819f07c22214441894703a20694203892703e502c64c48102806b26240954001801a001c0518481009e003400380a3131202dc138800102da016c1d585fb006a18aa000c00d000e028c4c483ab0c6e000432a40a3931202c429c859f00fe0a8c076856d06da159c0cf80a3020d03b612d85668163058c4d180b106aa0db40b683a301d9058e0278989016e09c40b1816d00b618bc2fe8035833e220c0d28035017221e20b1c9890cce013c31d862f033e0b0c32c406d875601b2095c3ab0a69040e1d5856304b615aa076c0a102061dc2058c0a10d4e1d32040c04f03dd007e0dd81bd0c35001e006801f000d01ee03d8791035a1c5a03dc1b303561c7a00fc08100d20b2418280af02e205bc00f81e7083602ac16c82db05c2051c01a81a102c5007e03480af02e2009c05282d905c201ec0d3801e80f701a4164833700f60e32040c08104960c3c0b88149089200844d8806901620b241828165075600d40d081a9124e07cc202840707ca251c0768055011a007428440ed8eea1c3419e819b0255020604080ed0402058e03482c9060a02bc0b781e7083602ac16c82db05c2048c0a3c33702c60e32091c1a7118e235c45f8123119d03b604080b100d20b2418280af02e205244d884490496059401a81a1028e03b20b2c33702a60c7c169816386ee0de44b3829f048a0d2a0a3c1a904e200d40a3805500b213a426785bb0965051e33987710ef204e411040ed8d321ec43a087830176272c02a88bf080e06944a38707117222b4076808c810302c428e82a3061e080403480af02e2009c05282d900fa0b8404081a701fe00d2040c337071a0d5421e84dc800f1074003400184aa00040cf808082671acc04641038ed60984339408185f60aa413683e700c211341b481b702e60ee41dd83bd086a07d418e83f308c224fc0b2822302c5001e006800702660eac0998081028e060c1aa856300aa09c402d857703620dfc0cb808505da084c21e882d065605b414283c50a7611840818399066e20aa0c1c36d02b30e8c1094147810204cc2bb856b056e158a080c197020104ce040857b0b3e02140cb80fd8546028c07e836d020f0e8c10d40fd810a183410d40a386aa051c4a6408181020eac040808381060804154804f04e2016c07e835504f20c4c219893f010a0e5422187cb01460a4419582c50fa201c400483be81fb0db4154804f05da05b41d180a3010a059c13b80fd128e16cc221876b0d1a0c24166823702060cdc44b80d11119040e0d380350172222a07ec6910db21ff2051c7cb0b661f12041c2a905da0804041808504aa09dc18987a303f60d54306879c8107013c3c882c30f950206027804700da0634040835504f20c4c219807d010a10341f88395022e1d4414d815900e207cc06880a2810301b4138805b01020cdc1b682a9009e0bb41d1816d010603f43188277046608c411a81f9110e09cc01e885281fb1f04130867a810306341b6804f05da069c0398081079210b413c8355074605b4041888b054a1d9c05c868a814705b433d40838f8e1fe436c868e810325e4083808c80db063415482ed00da1d2c3cf878d010a18c413b86b5045a07e43cc87a506560b140c1406d84aa00043e340478fb202140cb825506261ec41aa836d074605b40814007801a0a7400383ab08f1001e006829d075601b40034023909a07c44274007801a0a74003819f034213643a580470d6e05543864007809e008c000800706aa09e421983cf011a006400e86c100c7069407e40078552013c176831f0d82007404683c9077a10b40388077054a00240fc879906560b1411383a280030aa402782fb05da09b41f38061089a0da40db806302e60ee41dd8395051a07d418e81ff07e611844a3816302ca02444e98353000e0c9404180810732000421b833b03ed008e138805b009e1db43cf844d06d206dc05f83b907761cc423089470046075c4e988850732028c099429d88fa0a74036c36d00da074c0b4429d853a06440cf81a10e9a1aec25f83e6853b0a840a3829d0b660b0c3a6879d0c1a0d542a48253000a) (q (ReplayFast.packedGroup 6 0x9e001805b0106011c0c982bd05d202bc2db81e3004601f4024809107920fb41d58017004e1f6c3d983551251020e00180010a29016e00180830d5e016a041c09b072e020a051c089070e076c0c7409b808e026c00180a3014a19a43d9807f12620f4c17a8153128e01cc4c38814814b026c001899d014a01fc05382f502a601cc4c383c505ba24c427340a78006272404d82f502a601cc3d081a1000624c416e84050d3a1cca052c0030941028e4da851e80bb08b402e409b8006000441082e90a0e011c04d87ab0292198403f80c30d4a26bc19f873b01aa206204dc001000620841b9800300021df40cf882105d2141c02389b50cc201fc49883d3128e261c04987010032018a023c0470107000c02dc0c900a5012e04281290d3d011e001847b0006012c02386af00b60dbc02982e907060e7c0d484a1139a136a02dc003032e13c2029c0030a35012e1ba8047800605da006c13d035a065c144800c806f06bc115402380d202bc49240039312000a00dc4c50475000e001803506ba011c22740038002000c00d816f093a144c00d8023021a0eac0cf859b01ea03cc303402385d21abc4b58023035213544e684768037144c1d5851300b6127401b8121033e271c03f850705d21eb428c893107620f4c1ea82dd0096014c4a3899f131a10140b8898701261a5403980190036272c19b81130faa04f4060818102be0e0406f80bd02a1016e1748083006e271c1d5812100b6166a01bc36b13ae20fc01b40838a0e18d43148533055e0bfc1d583bd0cc611144eb82910cb501ee19b810e80db0bbc283406586ba0aec1b585db13660b5202ec2510929016e0cf89cc807f06a44e640378a0e0ba424e84c90a1a01fc06a400d835607cc080840505960962001c41d0006000400683ab006e00d40b784e4806f0eac014815b06ba0bd415d826f072e0c140c6803500d202bc01381e7024602ac05382e1028d009e05780271372113a011c197004500361d5851280071074000800d0a2e0bd41ae8029006a05c4057816f0006009c2db82e1089e0e441c68011021600fa01ac0570d7900a635e82f504de015c1828089070a092c4e0400d860a00044b585db070618540f0800d09c6275c28984ed09aa256c09e847700d205c4057802906f222cc256402985920dac0df4023833e1d3a006c36b060a09bc15d835d0d7a09f41bd8205043a01a402b400383ce01ec46084e9099e02ec259400180460a0401182f3000200d413280030a6e162403f800c802b0bb4032400d806e163a001c02305e6099400080350052020c0368307001a0bb4138804f05520204329826b002a001c0f5864300ba065c13b86b503fa016c10c80031151005601a80010102013c0118411065200540394083806a000400686690102168201bc6b50ac900d636b80228053008c1408029033e000401180a1006e020c01a80a300aa001c17683e1078a0f2416e842d0102026c14383f500ee16240fd858e814700dc01180a100020bb429b864307ea0aa411f4029806e008c050805d000200a202ec0830002128c29b864304aa0172050c26b004e0fa405982d9062a0a5c052405d8c6206c41bf8085032e059c1e283f9030e0ccc189818506a60f24216846105da0aa413b831d05f60d6c18b845506ce0ed41cc813f064201743054083800200343ed85a105fa19a201bc0230502008c208807307ea00dc0cf805500020c0400a807f0102093200ac653002a195a01bc0230502008c00083010c5a00a60408564801f05d4007832f01b5008e01183ab0002146a011c0010046003417688270f0a1f6c151805512f20f244a3842d088601dc18481f9049e00a433480a10b4219f407c85b3041a2022014c00d0002008c3ed8785104e0bb402a8979128e110c1518309000a03e2011c0b10756008c05882a30106000400687850cd201540cf807f0372082c21e894706aa101c18f869f0e11008e000800d014602c41d58001001a008c01481490f6500a6011824b001a00043c280b100aa00a4384831f01f2236a014c00d000202c404181b3026a03e40f64023801a00043c2805504e2168402d80b90f6625740e983c3006e00a40188023017e069407c88a2817f00040068709003a205205cc00d000202c43c2805505862052058c083000200341768781104e01540cf81bb0162199403f80a107c216741e283c905ba10b404e86c910360a1c12e40b180021e040068827010606ec0cf805504e202c40e9814900b6227c0d28203112902c600680010f02209c04180550f5e02fc2ce80b100e60cdc408824b103605d419e82630cf22012058c001010600344138781017e16741b481bb033e04d434f8179080a0b3c2308399067a092c40d40838002003404180a3833e005a041c0a30756028c00082ed0f021cfc02a80830cca01fc05081bd12820f842ce81c70f5e251c1aa8407063e1c140e5816b0d2d028e000800d05da209c3c28743054601540cf80830cd2082c1e48947085a110c03b83090cfa03e40fd89851011020e044830f0002045c0bb406d837606f430e4035836206f4321400780fe0214321400180020d140034015803a04ca003c0350002001c0068015075601b40de807f04e20634041825b07c20f140b782dd07f211840f4878d0d9218041bf828b0042061c1cc8127067204c42e4408380da) (ReplayFast.packedGroup 6 0x1332015c2e5025e018c06c802b00660cdc03980e3066a01142ed805e804b0094480896d1229018e172812f001b0cdc03980f1005e003407288dc80bf12bc1d684b080430084092403b819e03340658844801b003401d88e880bb010c2ad405b8fd21f941d387e680a719ac33783ab0cd9011e26784cb0756131a020c0a901ed00ee063883c806f00ec06d40278bbe179c2f085e504f6178a012c025018a033447b402591ba034c4834021804221c408c886e8043046c08e401f81ae032c483400d8976034406288368013170c2e282510b81000e1de882e8003007c1948069001a008402f801f00020ad4004802700060e0c1b78073073e06a40ef898f0d920b74202869f0e19000e00680030042002400083a9003e01cc00b84c1003a17ba010c069004200941c1830d004d009600083a90049008600480010752014c010870d0c361c6c3a08383062201043894021803e014c0d38073004200340378009006e0e0c0138311016e03743204037803e01cc09a8001075200340048003002e011c3ec804d02020b2c01b405380020ea4006806f0012000c1c280530c36012c3a04053801a01bc001831b003e01cc09a838500020ea4010800d056a002400180170cce0134044805313861ec2029c22911a9012e1888176806f06b4025401f804e007c1b78383000200241d6839f0352135c029800d00020ad4004898f093d007e034801f00a6002400083a9006e016c0d78666803f01a40048053003e016e000800d056a002400183a9002e263c333401f9242007c333405380d20024013837500020ea428e4041835600340308001056a0a4a01bc003001200041d683a9001a01bc3ec806302a6055400c82f50cce023c03c4027801a01bc048400d80d200041d4800d0043067c00484d6801b00840068027004a05ac1b7838312fa01fc00486af12060dbc22e84cb0a1e099c257400d804e00340048037133a010201bc009006e01062728009000213bc1fb84d6806f0024272800900fe24c412f83d3128e01ec0398135130e1cc2006c0010012003401387b112620f4c4a3807f0aea077441182f502a617bc4bf8072804f002424f800d80020ea4034800d0a7e0096004851c801b01a40068021004a26d405781a101c2069c07f4025801a00840048025008e1f643a080010d3e101c4a381950bdd009604480090e8204d40d08305015e092c4d88829119206242de838b138100360348021001a0dd40a480090e821f640238085032e00240008783012e208c15e82f502d603ac2f7813705de0404024840b04fd003601080250012139403980af0012010402980370012063422c833704c6132c0428001001202bc02e82ad001a1d9c3ba876d0ef6082412881fb002a012402d845b067209ec10b823a801b009c0d58009000204f408a800d0a0e200440b804900b6116c19c823b083e1084212899f131a10340c0815f023224da02ec00900060af4011850909ae0124177800c80a70024277404183ce1f64023892f0f0500de0018174804b008400489b50e0e00244da8153034a0bd441187830d0600040cf89d8804300041d68479001300041d480370dba000c01082f308a201e403f800901020bcc13280990ace157412382d70ac2234c2a880250abd00de00083a908220ca402080730dba000c01082f308a201e41768009006e159c12f8941133a04d407740418dba000c01082f308a2041403c40378ace1abc2ab402785da01b2010c0210dae11941fa80b5004e1b740018079001214bc0a08036804f119405a86d7004e091c36e800300f209b41fa80090002188429786230c4e1abc17c82090c3e014c1dc844c804f1b5c31780098dba000c0048075050201e2004c0210502009c17980010dba000c03c89cf08660e541ac8055054e067c04b89d9116e01f400c86d70a62191403882d704d61064004836f051e0174020402780021b740018079033e276418d80010bde00742ff4025813a009401383d68123000c0bb403785da00da041c2ed0c1d01d64aa800080d30eb4000400386e2000a02ec3030485016e1b5884080a70ad41b240478536150a01bc2a904ed00b61b88176804f108c02e402187520002003c04910590006003800300020bcc010845100f1008636e800780a6001c001805b00021f4c01b87ab008e009c39d82e90a0e02140488661015e026c22c877d001a01242058841072616fa003c00300b613c4013800700061332003c003008e001c01b82bd004601241748979128e110c20383c502f6009c02d80e7015e01a4002802d03ce01d434f8073066e098c107839b069a093c184811f05060aac01087fb08c61ffa03ac00302e900b646884f109ce04f426d4007804e00dc02d81e50006039c003845909421334278851109ce136c0168025027a21d2003c05b0006020c001805b0326001c013803701ce005c03a83ab0f6619a420b813d029a0f4c1ea899f131a071204dc0010006030a048c3ab01aa209422c8818806f011c035803701220dbc0f08168806f016c00184f10006016c0238193000e009c01b809108b212842668511004a05ac0ec8137096102460018090804f000c01388d301230eac28f408387561f6a013c0030756147c04880270106016c001891906c2139c001806712620f544c6892d09b5024600180270941020e02d800309e1))) (q (q (ReplayFast.packedGroup 6 0x3c17a84e107ee13ac4ce8153098e01cc00289ab03460e241e989470126006407440099336012410581910021001e0c8835503810006004800b075a0eac0008493092209042418135026e01cc0038337065a12e407d80da8013002c1d683ab0002124c2488009002e25ac0d4800113ae122c0058065091a07b41298024802f06440ce8318801f003c0b7835e801b11d42698487001a15cc27f400d890e134c02b847508561af427d400b8012011400686a90016050c00b801b06be00f4160401b801a006c354400b8016119c02c401b807a0bc200bc95908ce0d7a009c1a908be05fa008c1c10861003e1b7806b02d207540f083030706022c124845d045d002626980010909001e255800108fd001600481a300e5000e0018001000a028c2804005800a005a001c00500020e9c00184ff005213aa001c003000a005c00980070292003a003c00300260044003840a8027000c00280170036000412584f509f6004c269803909f1006e00084f6802f00042754013861e131a003c269040d001600182e9060e00040428005000e13fc1d3850106ea0cdc27089230322134c09e811509f60af416a835500460444024801902ae25dc04a40078006000436784d3027a001c03282b909f601642638055112202ec0b884aa800f000c00086cf060e134c09e8199000a038404282e90a020dfc20a81c307fa0ffc2008337085a0f3400980070d79004e00084d308d60ba417b84fb00b209b41518055056201dc1688891113602541ab823506620c8c185400582fa069c0a28008800700141c18311000618540bb4003802e00fc026800507060c441748307000200ac001806505ea247c0c884ff00421384042801a80070c1c00b802b007e00141c183110002000c03c801d0f0e004c3de401d800202144ad8199012e1e5200bc0050706012c000855b000a0e0c1b583110e8a01943ae8971008211743ad4005860e0004002803f055e010c0268017003a00c441783bb128e007c17a8153097a068c019808c803f0ba4157882f077a111421383bb128e01840268307000201e41f38173006e0d5411c831f1326023200ec005007e010c00b80010052007c27d82e9055e20bc1de8445084e0eec4a383b900c2005c026830705ee000413683e702e60d5418f860d097a068c046801d0fd21ac41b48210803f001400084e0802f0c1c000802b000600c44ad87ba8007000c12783370159000e157800108ae130c22280030f0d0016002808903a60e140c74005807e0c1c000801f002e1eec2618035000a009a01ac30704a600da00fc307007e010c01a802b066e00ec00f402b800212f40d381a30011007e000802b0f72007c261402b809a0004015804d05d2000402385b30f6e02144d484c303320f242168083042a0862023c26d05d20c1c17b80010f6a1ac4042837f1352130c1e283c9076610b4118808280870004269404184a61d6201fc00108e900ee195896680631e5c1d3879480571fa42d987e2804f1fbc1d387ec8043028c275401f9302141a00dc97507f5004e0008359022a0f9c2b7400d8502006c000800d032200941778013003e1b74013802b0b0200843ae803f12d5009e00d801f002606444c480010c9a04142c1401f801a0e0c188841d02ed004e00d800106e2007c36e8012803f00c400dc2f304ca11440068383048e0fa413584190dba0b0414a845b12d220fc19c81a90086069c19b838d06aa009c00f80470082006c02785c70be21764217803a809f237c291827b0a4d011e2ea85cf0b9a174413d85d2803f16a42d7801f0b5609ec0104043801a0bcc228826b05820c6a020c5070806149201dc087013d006e29485dd0be617ac00d896e8073015425a400d93120032017c8330d95005602486bd0085003601c802f00020644179800d0dba1fca006c00104ca1f8422885830fce013c0008015047a02843f6800d0cf1005600a807f0c9900e6179802f08a200e436e807880730bcc228802f0063064401882f304ca114400081910dae00e401d8015026601fc042801d134a18f201dc2710002013c02e4039800215f400f85410ead00c6000857f0dae0414324402f805e17b42ea82f308a214a413285eb05661b5c2d786dd0bea0bac02881fb08a612da017c6d705e6114436e802f075219f42eb852b0b6100be2f085cb0bca169415f8520805701e42fa402589ee000424440218c9600042d6401f8c8e00042d3401380f21792006c7f70e510026172803b05ca1aa40048031008d0026012800d06820b941a3801f00560094006833f06820b941a483470d52017c01780130072010401080e100a60024000805a80bf0d1c06d405b8e461c843934053922621dc48e813b12090116022848e80570084254402585ca0cdc039802500561aa2022c00109f9009600682e5068e009406d82e500770cdc03986a9007203fa012c2e5001a0d1c012833700e60d24071802100a60d0c0228334806f016c33e83a90756204200fc03b120200ec00f88368067000400e805a801b00343548033065a00dc1a740338d5200cc01882e5008f0cdc020c0ff00e500ce010812f00c500ae01880fe801b00ac00680d905ca0cdc03980470bb6014c0108033069e0104071404780be12aa020c041008a0cac342868104ae19fa006c2e50056003401080470bb6018e26584c7075a) (ReplayFast.packedGroup 3 0x194004802f0a010046001849b00ce1af4440887b10f213ec0a5815d054610ea006c001090e002c001849b001e138400284ff09a60c1c02b8015016e0034440815d10f5003e000800509fe134c005830702de11d4157848700ae005400182e9093602dc43281910a990016000800b000a0e9c2808383001e126c00886af11a6004c0064011800a00b2007c001001e002a002c00100160014007c003090d001600084d300160c1c24d83a70a02121c03f8005004a003c275802b03320cdc04b82d509f5003e03f86af133a0c7c27084c700e626ac0d182de800b000424d848700fe002c17483a70a020dc4269830706be)) (q (ReplayFast.packedGroup 1 0x13ec02c82a300aa0044009850112d606a423680070875004e24380550006126c2a284f68013003400084870016000c24d800f09c2001427f84d306ba) (ReplayFast.packedGroup 0 0x2003c270800509fe134c00584870006126c033800d0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15130 : (runProg 6 (evenMask 217) (s15130,get4 s15130 0) p15130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h72 h78 h81 h88 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u8 := (R u72 Z353 72)
  have u17 := (R u81 Z830 81)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s15130 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z5802,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,Z1754,Z3596,(R Z5209 u90 90)⟩,⟨⟨(R u45 Z625 45),(R (R Z7177 u16 16) u89 89),(R u45 Z625 45),(R u45 Z625 45)⟩,Z2204,(R u81 (R Z4130 u78 78) 81),(R (R Z5374 u96 96) u102 102)⟩,⟨⟨Z1111,(R (R Z7503 u83 83) u88 88),Z1111,Z1111⟩,(R u109 (R u107 Z2419 107) 109),(R (R u81 Z4586 81) u96 96),Z5496⟩,⟨Z1487,(R u45 Z3125 45),(R Z5015 u96 96),(R Z5644 u90 90)⟩⟩,⟨⟨⟨Z300,Z5854,Z300,Z300⟩,Z1884,Z3683,(R Z5236 u90 90)⟩,⟨⟨Z750,Z7258,Z750,Z750⟩,Z2242,(R u81 Z4242 81),Z5420⟩,⟨⟨Z1158,Z7838,Z1158,Z1158⟩,(R u49 Z2587 49),(R (R Z4911 u78 78) u96 96),(R Z5542 u96 96)⟩,⟨Z1533,(R Z3261 u128 128),Z5055,(R Z5684 u102 102)⟩⟩,⟨⟨⟨(R (R u72 Z402 72) u88 88),(R Z6824 u88 88),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,Z2021,Z3758,Z5263⟩,⟨⟨(R Z959 u17 17),(R (R Z7312 u16 16) u83 83),(R Z959 u17 17),(R Z959 u17 17)⟩,(R u107 Z2274 107),(R u81 Z4350 81),Z5449⟩,⟨(R Z1279 u17 17),(R u120 Z2822 120),Z4954,Z5580⟩,⟨Z1584,Z3437,(R Z5106 u78 78),Z5720⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z6962 u85 85),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u72 Z2084 72),Z3880,Z5300⟩,⟨⟨Z1095,(R (R (R Z7411 u82 82) u85 85) u88 88),Z1095,Z1095⟩,(R u109 Z2327 109),(R (R u81 Z4474 81) u96 96),(R Z5473 u102 102)⟩,⟨(R Z1382 u28 28),Z2999,(R Z4984 u90 90),(R (R Z5614 u90 90) u96 96)⟩,⟨Z1617,Z3524,(R (R (R Z5149 u78 78) u96 96) u102 102),(R Z5758 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z141,Z5815,Z141,Z141⟩,(R u43 Z1789 43),Z3616,Z5216⟩,⟨⟨(R u109 Z660 109),(R (R Z7191 u82 82) u89 89),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u43 Z2223 43),(R (R u81 (R Z4158 u78 78) 81) u102 102),(R Z5381 u96 96)⟩,⟨⟨Z1121,(R (R Z7569 u85 85) u88 88),Z1121,Z1121⟩,(R Z2457 u16 16),(R (R u81 Z4630 81) u102 102),Z5507⟩,⟨Z1496,(R u126 Z3202 126),Z5026,Z5654⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R Z6246 u16 16) u88 88),(R u72 Z335 72),(R u72 Z335 72)⟩,Z1888,Z3707,(R Z5241 u90 90)⟩,⟨⟨Z774,Z7266,Z774,Z774⟩,(R u43 Z2246 43),(R u81 Z4258 81),Z5428⟩,⟨Z1167,(R Z2650 u56 56),(R Z4918 u78 78),(R Z5548 u96 96)⟩,⟨Z1572,(R u64 Z3271 64),(R (R Z5065 u78 78) u102 102),Z5692⟩⟩,⟨⟨⟨Z459,(R Z6901 u16 16),Z459,Z459⟩,Z2044,Z3763,(R (R Z5269 u96 96) u102 102)⟩,⟨⟨Z993,(R (R Z7334 u16 16) u88 88),Z993,Z993⟩,(R u107 Z2278 107),(R u81 Z4398 81),(R Z5456 u102 102)⟩,⟨Z1315,(R u120 Z2869 120),Z4960,(R Z5591 u90 90)⟩,⟨Z1588,Z3454,(R Z5110 u78 78),(R Z5729 u102 102)⟩⟩,⟨⟨⟨(R u107 Z545 107),(R (R Z7054 u16 16) u83 83),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u120 (R u72 Z2094 72) 120),Z3886,Z5311⟩,⟨⟨Z1099,(R (R Z7425 u82 82) u88 88),Z1099,Z1099⟩,(R u45 Z2333 45),(R u81 Z4510 81),Z5478⟩,⟨(R (R Z1412 u83 83) u89 89),(R u43 Z3018 43),Z4991,(R Z5622 u90 90)⟩,⟨(R Z1621 u96 96),Z3553,(R Z5159 u78 78),(R (R Z5767 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z185 72),(R Z5829 u102 102),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1838,Z3633,(R Z5222 u90 90)⟩,⟨⟨(R Z694 u16 16),(R (R Z7204 u83 83) u89 89),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u107 Z2227 107),(R u81 (R Z4178 u78 78) 81),(R Z5396 u102 102)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u88 88),(R Z7601 u85 85),(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,(R Z2484 u128 128),(R u81 Z4662 81),(R Z5522 u96 96)⟩,⟨Z1519,(R (R u126 Z3207 126) u128 128),(R Z5035 u102 102),Z5662⟩⟩,⟨⟨⟨(R u72 Z381 72),(R Z6784 u82 82),(R u72 Z381 72),(R u72 Z381 72)⟩,Z1944,Z3713,Z5247⟩,⟨⟨Z810,(R (R (R Z7295 u16 16) u82 82) u88 88),Z810,Z810⟩,(R u43 Z2250 43),(R u81 Z4302 81),(R Z5434 u90 90)⟩,⟨(R (R Z1198 u85 85) u88 88),(R u49 Z2693 49),Z4926,(R Z5561 u102 102)⟩,⟨Z1576,Z3325,(R Z5072 u78 78),Z5701⟩⟩,⟨⟨⟨Z475,Z6912,Z475,Z475⟩,Z2050,Z3810,Z5280⟩,⟨⟨Z1001,(R (R Z7345 u16 16) u89 89),Z1001,Z1001⟩,(R u45 Z2312 45),(R (R u81 Z4426 81) u90 90),Z5461⟩,⟨Z1325,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z4966 u90 90),(R Z5603 u90 90)⟩,⟨Z1609,Z3460,(R (R Z5120 u78 78) u90 90),Z5737⟩⟩,⟨⟨⟨(R (R Z586 u16 16) u28 28),(R Z7098 u85 85),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z2155,(R u81 Z4074 81),(R Z5347 u90 90)⟩,⟨⟨Z1103,(R (R Z7435 u82 82) u89 89),Z1103,Z1103⟩,(R u109 Z2356 109),(R u81 Z4542 81),(R Z5483 u102 102)⟩,⟨(R u92 Z1459 92),Z3052,Z5003,(R (R Z5631 u90 90) u102 102)⟩,⟨(R u64 Z1634 64),Z3570,(R Z5172 u78 78),(R Z5774 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z247,Z5840,Z247,Z247⟩,Z1859,Z3656,Z5229⟩,⟨⟨Z724,(R Z7239 u89 89),Z724,Z724⟩,(R u107 Z2238 107),(R u81 Z4210 81),Z5411⟩,⟨⟨Z1149,(R Z7664 u88 88),Z1149,Z1149⟩,(R u49 Z2524 49),Z4691,(R Z5532 u96 96)⟩,⟨Z1525,Z3237,Z5044,Z5675⟩⟩,⟨⟨⟨(R u72 Z390 72),(R Z6801 u83 83),(R u72 Z390 72),(R u72 Z390 72)⟩,Z1956,Z3733,Z5255⟩,⟨⟨Z894,(R (R (R Z7307 u16 16) u83 83) u85 85),Z894,Z894⟩,(R u107 Z2270 107),(R u81 Z4322 81),(R Z5440 u90 90)⟩,⟨Z1212,Z2787,Z4936,Z5572⟩,⟨Z1580,Z3432,(R Z5097 u78 78),(R Z5711 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z510 u66 66) u73 73) u78 78) u90 90),(R (R Z6934 u82 82) u88 88),(R (R (R (R Z510 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z510 u66 66) u73 73) u78 78) u90 90)⟩,(R (R Z2075 u8 8) u56 56),Z3863,(R Z5291 u102 102)⟩,⟨⟨(R u92 Z1035 92),(R Z7368 u16 16),(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u109 Z2317 109),(R Z4451 u90 90),(R Z5467 u96 96)⟩,⟨(R Z1333 u28 28),Z2962,(R Z4980 u90 90),(R (R (R Z5609 u90 90) u96 96) u102 102)⟩,⟨Z1613,Z3465,(R Z5142 u78 78),Z5746⟩⟩,⟨⟨⟨(R u92 Z603 92),(R (R Z7173 u16 16) u82 82),(R u92 Z603 92),(R u92 Z603 92)⟩,Z2178,(R u81 Z4102 81),(R Z5363 u96 96)⟩,⟨⟨Z1107,(R Z7457 u82 82),Z1107,Z1107⟩,(R u45 (R u43 Z2393 43) 45),(R (R u81 Z4562 81) u96 96),Z5489⟩,⟨(R (R u92 Z1464 92) u96 96),(R u92 Z3093 92),Z5009,(R Z5637 u90 90)⟩,⟨Z1731,Z3589,(R Z5195 u90 90),(R Z5791 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z5804,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1778 u97 97) u102 102) u114 114),Z3613,Z5211⟩,⟨⟨(R u45 Z627 45),(R Z7179 u16 16),(R u45 Z627 45),(R u45 Z627 45)⟩,(R u43 Z2212 43),(R u81 (R Z4134 u78 78) 81),(R Z5375 u96 96)⟩,⟨⟨Z1112,(R (R Z7507 u83 83) u88 88),Z1112,Z1112⟩,(R u109 (R u107 Z2420 107) 109),(R u81 Z4602 81),Z5498⟩,⟨Z1488,(R u126 (R u109 Z3134 109) 126),(R Z5018 u96 96),(R Z5646 u90 90)⟩⟩,⟨⟨⟨Z314,Z5856,Z314,Z314⟩,Z1885,Z3684,(R Z5238 u90 90)⟩,⟨⟨Z755,Z7259,Z755,Z755⟩,(R u43 Z2243 43),Z4243,(R Z5423 u102 102)⟩,⟨Z1159,(R u49 Z2588 49),(R Z4912 u78 78),(R (R Z5543 u96 96) u102 102)⟩,⟨Z1536,(R Z3262 u128 128),(R Z5058 u78 78),(R Z5686 u102 102)⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u88 88),(R Z6825 u88 88),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,Z2038,Z3759,Z5265⟩,⟨⟨Z989,(R (R Z7317 u16 16) u83 83),Z989,Z989⟩,(R u107 Z2275 107),(R u81 Z4358 81),Z5451⟩,⟨Z1312,(R u120 Z2823 120),Z4955,Z5585⟩,⟨Z1585,Z3439,(R (R Z5107 u78 78) u102 102),Z5722⟩⟩,⟨⟨⟨(R u43 Z525 43),(R Z6967 u85 85),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u120 (R u72 Z2085 72) 120),Z3881,Z5302⟩,⟨⟨Z1096,(R (R Z7414 u82 82) u85 85),Z1096,Z1096⟩,(R u109 Z2328 109),(R u81 Z4490 81),Z5474⟩,⟨(R Z1383 u28 28),(R u43 Z3005 43),(R Z4986 u90 90),(R (R Z5616 u90 90) u96 96)⟩,⟨Z1618,Z3531,(R (R Z5150 u78 78) u96 96),(R Z5760 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5820 u102 102),Z161,Z161⟩,Z1807,Z3618,Z5217⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z7193 u82 82),(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,(R u43 Z2224 43),(R u81 (R Z4162 u78 78) 81),Z5385⟩,⟨⟨Z1141,(R (R Z7572 u85 85) u88 88),Z1141,Z1141⟩,Z2479,(R (R u81 Z4646 81) u102 102),(R Z5515 u90 90)⟩,⟨(R Z1516 u85 85),(R u126 Z3204 126),Z5028,(R Z5655 u102 102)⟩⟩,⟨⟨⟨(R u72 Z336 72),(R Z6258 u16 16),(R u72 Z336 72),(R u72 Z336 72)⟩,Z1889,Z3708,(R Z5242 u90 90)⟩,⟨⟨Z775,Z7279,Z775,Z775⟩,(R u43 Z2247 43),(R (R u81 Z4274 81) u96 96),Z5430⟩,⟨Z1173,(R u120 Z2671 120),(R Z4920 u78 78),(R Z5551 u102 102)⟩,⟨Z1573,(R u64 Z3274 64),(R Z5066 u78 78),Z5695⟩⟩,⟨⟨⟨Z465,(R Z6903 u83 83),Z465,Z465⟩,Z2046,Z3765,(R Z5271 u96 96)⟩,⟨⟨Z995,(R (R Z7339 u16 16) u88 88),Z995,Z995⟩,(R u45 Z2300 45),(R u81 Z4402 81),Z5457⟩,⟨Z1316,(R (R u120 (R Z2888 u88 88) 120) u128 128),Z4961,(R Z5593 u90 90)⟩,⟨Z1589,Z3455,(R (R (R Z5117 u78 78) u90 90) u96 96),(R Z5731 u102 102)⟩⟩,⟨⟨⟨(R u107 Z548 107),(R (R Z7056 u16 16) u88 88),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u120 (R u72 Z2095 72) 120),(R (R u81 Z3935 81) u96 96),(R Z5330 u96 96)⟩,⟨⟨Z1100,(R (R Z7428 u82 82) u88 88),Z1100,Z1100⟩,(R u45 Z2334 45),(R (R u81 Z4514 81) u96 96),Z5480⟩,⟨(R u92 Z1447 92),(R u107 Z3031 107),Z4997,(R Z5624 u90 90)⟩,⟨(R Z1622 u96 96),Z3563,(R Z5162 u78 78),(R Z5768 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z186 72),(R Z5831 u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,Z1849,Z3651,Z5223⟩,⟨⟨(R Z695 u16 16),(R Z7229 u88 88),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u107 Z2228 107),(R u81 (R Z4186 u78 78) 81),Z5400⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R Z7654 u88 88),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R Z2485 u128 128),(R u81 Z4674 81),Z5527⟩,⟨Z1520,(R (R u126 Z3208 126) u128 128),Z5036,(R Z5666 u96 96)⟩⟩,⟨⟨⟨(R u72 Z383 72),(R Z6788 u82 82),(R u72 Z383 72),(R u72 Z383 72)⟩,Z1949,Z3715,(R Z5248 u96 96)⟩,⟨⟨(R u72 Z812 72),(R (R (R Z7296 u16 16) u82 82) u89 89),(R u72 Z812 72),(R u72 Z812 72)⟩,(R u43 Z2251 43),(R u81 Z4310 81),(R Z5436 u90 90)⟩,⟨(R (R Z1199 u83 83) u88 88),(R u49 Z2700 49),Z4931,(R Z5563 u102 102)⟩,⟨Z1577,Z3327,(R Z5088 u78 78),Z5706⟩⟩,⟨⟨⟨Z476,Z6913,Z476,Z476⟩,Z2051,Z3830,Z5282⟩,⟨⟨Z1002,(R (R Z7348 u16 16) u89 89),Z1002,Z1002⟩,(R u109 Z2314 109),(R (R (R u81 Z4430 81) u90 90) u96 96),Z5463⟩,⟨Z1326,(R u49 Z2902 49),Z4973,(R Z5605 u90 90)⟩,⟨Z1610,Z3462,(R (R Z5121 u78 78) u90 90),Z5740⟩⟩,⟨⟨⟨(R (R Z588 u16 16) u28 28),(R Z7109 u88 88),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z2175,(R u81 Z4078 81),(R Z5351 u90 90)⟩,⟨⟨Z1104,(R (R Z7442 u82 82) u89 89),Z1104,Z1104⟩,(R u126 (R u109 Z2358 109) 126),(R u81 Z4550 81),(R Z5485 u102 102)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R u64 Z3063 64),(R Z5004 u102 102),(R Z5632 u90 90)⟩,⟨(R (R Z1646 u16 16) u28 28),Z3572,(R Z5175 u78 78),(R Z5776 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z256,Z5844,Z256,Z256⟩,Z1862,Z3660,Z5230⟩,⟨⟨(R Z747 u16 16),(R Z7244 u89 89),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2239 107),(R (R u81 Z4214 81) u96 96),Z5416⟩,⟨⟨Z1151,(R Z7703 u89 89),Z1151,Z1151⟩,(R u49 Z2527 49),(R u81 Z4698 81),Z5537⟩,⟨Z1527,Z3255,Z5046,Z5677⟩⟩,⟨⟨⟨(R u72 Z392 72),(R (R Z6806 u85 85) u88 88),(R u72 Z392 72),(R u72 Z392 72)⟩,Z2017,Z3737,Z5257⟩,⟨⟨Z941,(R (R (R Z7308 u16 16) u83 83) u88 88),Z941,Z941⟩,(R u107 Z2271 107),(R u81 Z4326 81),(R Z5442 u90 90)⟩,⟨(R (R Z1224 u8 8) u56 56),Z2801,Z4947,Z5574⟩,⟨Z1581,Z3433,(R Z5099 u78 78),(R Z5712 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z511 u66 66) u78 78) u90 90),(R Z6937 u82 82),(R (R (R Z511 u66 66) u78 78) u90 90),(R (R (R Z511 u66 66) u78 78) u90 90)⟩,(R u120 Z2081 120),Z3866,Z5292⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u88 88),(R (R (R Z7399 u82 82) u83 83) u88 88),(R (R (R Z1038 u82 82) u83 83) u88 88),(R (R (R Z1038 u82 82) u83 83) u88 88)⟩,(R u109 Z2324 109),(R (R u81 Z4458 81) u90 90),(R Z5468 u96 96)⟩,⟨Z1360,(R Z2968 u62 62),(R (R Z4981 u90 90) u96 96),(R (R Z5610 u90 90) u96 96)⟩,⟨Z1614,Z3467,(R Z5143 u78 78),Z5751⟩⟩,⟨⟨⟨Z613,(R (R Z7174 u16 16) u83 83),Z613,Z613⟩,Z2201,(R u81 Z4110 81),Z5368⟩,⟨⟨Z1108,(R Z7459 u82 82),Z1108,Z1108⟩,(R u45 (R u43 Z2394 43) 45),(R (R u81 Z4566 81) u96 96),Z5491⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R Z3099 u128 128),Z5011,(R Z5638 u90 90)⟩,⟨Z1742,Z3591,Z5203,(R Z5793 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z5808,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R (R Z1780 u66 66) u97 97) u102 102) u114 114),Z3614,(R Z5212 u96 96)⟩,⟨⟨(R u45 Z628 45),(R Z7180 u16 16),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 Z2213 43),(R (R u81 (R Z4138 u78 78) 81) u90 90),(R Z5377 u96 96)⟩,⟨⟨Z1113,(R Z7533 u83 83),Z1113,Z1113⟩,(R u109 (R u107 Z2421 107) 109),(R u81 Z4618 81),Z5500⟩,⟨Z1489,(R u126 (R u109 Z3141 109) 126),Z5023,(R Z5651 u90 90)⟩⟩,⟨⟨⟨Z320,Z5861,Z320,Z320⟩,Z1886,Z3688,(R (R Z5239 u90 90) u102 102)⟩,⟨⟨Z772,Z7260,Z772,Z772⟩,(R u43 Z2244 43),(R u81 Z4250 81),Z5425⟩,⟨Z1160,(R u49 Z2591 49),(R (R Z4913 u78 78) u102 102),(R Z5545 u96 96)⟩,⟨(R u126 Z1554 126),Z3263,(R (R Z5063 u78 78) u96 96),Z5688⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u88 88),Z6851,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,Z2041,Z3760,Z5267⟩,⟨⟨Z990,(R (R (R Z7320 u16 16) u85 85) u88 88),Z990,Z990⟩,(R u107 Z2276 107),(R u81 Z4366 81),Z5453⟩,⟨Z1313,(R (R Z2839 u115 115) u117 117),(R Z4956 u96 96),(R (R Z5588 u90 90) u96 96)⟩,⟨Z1586,Z3451,(R Z5108 u78 78),Z5724⟩⟩,⟨⟨⟨(R u43 Z530 43),(R Z6973 u88 88),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u120 Z2092 120),Z3882,Z5304⟩,⟨⟨Z1097,(R (R Z7417 u82 82) u85 85),Z1097,Z1097⟩,(R u45 Z2330 45),(R u81 Z4494 81),Z5475⟩,⟨(R Z1385 u28 28),(R u43 Z3009 43),(R Z4988 u90 90),(R Z5619 u90 90)⟩,⟨(R Z1619 u96 96),Z3536,(R (R Z5151 u78 78) u96 96),(R (R Z5763 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u8 8),(R Z5825 u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u107 Z1815 107),Z3619,Z5219⟩,⟨⟨(R Z692 u16 16),(R Z7198 u82 82),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u43 Z2225 43),(R u81 (R Z4166 u78 78) 81),Z5389⟩,⟨⟨(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R Z7574 u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,(R Z2482 u128 128),(R u81 Z4650 81),(R Z5516 u90 90)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R u126 Z3205 126) u128 128),(R Z5031 u102 102),Z5658⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6779 u82 82) u83 83),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u45 Z1892 45),Z3710,(R Z5244 u90 90)⟩,⟨⟨Z776,(R (R (R Z7293 u16 16) u82 82) u83 83),Z776,Z776⟩,(R u43 Z2248 43),(R u81 Z4290 81),(R Z5432 u90 90)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u88 88),(R u120 Z2672 120),Z4922,Z5552⟩,⟨Z1574,(R u64 Z3283 64),(R Z5067 u78 78),Z5697⟩⟩,⟨⟨⟨Z471,(R Z6905 u88 88),Z471,Z471⟩,Z2047,Z3773,(R Z5274 u96 96)⟩,⟨⟨Z996,(R (R Z7340 u16 16) u88 88),Z996,Z996⟩,(R u45 Z2301 45),(R u81 Z4410 81),Z5458⟩,⟨Z1317,(R (R u120 (R Z2890 u88 88) 120) u128 128),Z4963,(R Z5597 u90 90)⟩,⟨Z1591,Z3456,(R (R Z5118 u78 78) u90 90),Z5733⟩⟩,⟨⟨⟨(R u107 Z557 107),(R Z7065 u16 16),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u45 (R u43 Z2103 43) 45),(R u81 Z4062 81),Z5335⟩,⟨⟨Z1101,(R (R Z7429 u82 82) u88 88),Z1101,Z1101⟩,(R u45 Z2336 45),(R u81 Z4530 81),(R Z5481 u102 102)⟩,⟨(R u92 Z1448 92),(R u107 Z3035 107),Z5001,(R (R Z5627 u90 90) u102 102)⟩,⟨(R Z1623 u96 96),Z3566,(R (R Z5169 u78 78) u102 102),(R Z5771 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z5836 u102 102),Z187,Z187⟩,Z1850,Z3652,Z5224⟩,⟨⟨Z696,(R Z7230 u88 88),Z696,Z696⟩,(R u107 Z2229 107),(R u81 Z4194 81),Z5407⟩,⟨⟨(R (R Z1147 u82 82) u88 88),(R Z7655 u88 88),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,(R Z2486 u128 128),(R u81 Z4682 81),Z5529⟩,⟨Z1521,(R (R u126 Z3210 126) u128 128),Z5039,(R Z5669 u96 96)⟩⟩,⟨⟨⟨(R u72 Z384 72),(R (R Z6794 u83 83) u88 88),(R u72 Z384 72),(R u72 Z384 72)⟩,Z1950,Z3716,Z5252⟩,⟨⟨(R u72 Z821 72),(R (R Z7298 u16 16) u82 82),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u43 Z2252 43),(R u81 Z4314 81),(R Z5437 u90 90)⟩,⟨Z1203,(R Z2759 u62 62),Z4932,(R Z5565 u102 102)⟩,⟨Z1578,Z3339,(R (R Z5089 u78 78) u90 90),(R Z5708 u96 96)⟩⟩,⟨⟨⟨Z478,Z6915,Z478,Z478⟩,Z2054,Z3842,(R Z5287 u102 102)⟩,⟨⟨Z1005,(R (R Z7351 u16 16) u89 89),Z1005,Z1005⟩,(R u109 Z2315 109),(R (R u81 Z4446 81) u90 90),(R Z5464 u96 96)⟩,⟨Z1327,Z2946,Z4976,(R Z5607 u90 90)⟩,⟨Z1611,Z3463,(R (R Z5124 u78 78) u90 90),Z5742⟩⟩,⟨⟨⟨(R (R Z590 u16 16) u28 28),(R Z7120 u89 89),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z2176,(R (R u81 Z4082 81) u96 96),Z5358⟩,⟨⟨Z1105,(R Z7455 u82 82),Z1105,Z1105⟩,(R u126 (R u109 Z2361 109) 126),(R (R u81 Z4554 81) u96 96),(R Z5487 u102 102)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R Z3076 u28 28),Z5006,(R Z5633 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3575,(R Z5180 u78 78),(R Z5778 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z267,Z5846,Z267,Z267⟩,Z1866,Z3680,Z5232⟩,⟨⟨(R Z748 u16 16),(R Z7246 u89 89),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2240 107),(R u81 Z4230 81),(R Z5418 u90 90)⟩,⟨⟨Z1154,Z7782,Z1154,Z1154⟩,(R u49 Z2530 49),(R u81 Z4706 81),Z5539⟩,⟨Z1530,(R Z3258 u128 128),Z5048,Z5679⟩⟩,⟨⟨⟨(R u72 Z394 72),(R Z6820 u88 88),(R u72 Z394 72),(R u72 Z394 72)⟩,Z2018,Z3741,(R Z5258 u96 96)⟩,⟨⟨Z944,(R (R (R Z7309 u16 16) u83 83) u89 89),Z944,Z944⟩,(R u107 Z2272 107),(R (R u81 Z4330 81) u96 96),Z5445⟩,⟨Z1255,Z2807,Z4952,Z5576⟩,⟨Z1582,Z3434,(R Z5101 u78 78),(R Z5714 u96 96)⟩⟩,⟨⟨⟨(R u43 Z516 43),(R Z6942 u82 82),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u72 Z2082 72),Z3868,Z5295⟩,⟨⟨Z1044,(R (R Z7402 u82 82) u83 83),Z1044,Z1044⟩,(R u109 Z2325 109),(R (R u81 Z4466 81) u90 90),(R Z5470 u96 96)⟩,⟨Z1371,(R u126 Z2984 126),(R Z4982 u90 90),(R (R Z5611 u90 90) u96 96)⟩,⟨Z1615,Z3498,(R Z5145 u78 78),(R (R Z5753 u96 96) u102 102)⟩⟩,⟨⟨⟨Z618,(R (R Z7175 u16 16) u85 85),Z618,Z618⟩,Z2202,(R u81 Z4118 81),Z5370⟩,⟨⟨Z1109,(R (R (R Z7489 u83 83) u85 85) u88 88),Z1109,Z1109⟩,(R u45 (R u43 Z2395 43) 45),(R (R u81 Z4570 81) u96 96),Z5493⟩,⟨Z1466,(R u45 Z3119 45),(R Z5012 u96 96),(R Z5640 u90 90)⟩,⟨Z1745,Z3593,Z5207,(R Z5795 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z104 1),Z5810,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R (R Z1782 u66 66) u97 97) u102 102) u114 114),Z3615,Z5213⟩,⟨⟨(R u45 Z634 45),(R Z7184 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z2214 43),(R (R u81 (R Z4150 u78 78) 81) u96 96),(R Z5379 u96 96)⟩,⟨⟨Z1114,(R Z7534 u83 83),Z1114,Z1114⟩,Z2435,(R (R u81 Z4626 81) u102 102),Z5502⟩,⟨Z1490,(R u109 Z3147 109),Z5024,(R Z5653 u96 96)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5867,(R u72 Z334 72),(R u72 Z334 72)⟩,Z1887,Z3690,(R Z5240 u90 90)⟩,⟨⟨Z773,Z7263,Z773,Z773⟩,(R u43 Z2245 43),(R u81 Z4254 81),Z5426⟩,⟨Z1164,Z2648,(R Z4914 u78 78),(R Z5546 u96 96)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R u64 Z3270 64),(R Z5064 u78 78),Z5690⟩⟩,⟨⟨⟨(R u1 Z423 1),Z6884,(R u1 Z423 1),(R u1 Z423 1)⟩,Z2043,Z3762,(R Z5268 u96 96)⟩,⟨⟨Z992,(R (R Z7323 u16 16) u85 85),Z992,Z992⟩,(R u107 Z2277 107),(R (R u81 Z4382 81) u96 96),Z5455⟩,⟨Z1314,(R u120 Z2867 120),Z4959,(R (R Z5590 u90 90) u102 102)⟩,⟨Z1587,Z3452,(R Z5109 u78 78),(R Z5727 u102 102)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R Z6978 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u72 Z2093 72),Z3885,Z5306⟩,⟨⟨Z1098,(R (R Z7419 u82 82) u85 85),Z1098,Z1098⟩,(R u45 Z2331 45),(R u81 Z4502 81),Z5476⟩,⟨(R u92 Z1392 92),(R u43 Z3016 43),(R Z4990 u90 90),(R Z5620 u90 90)⟩,⟨(R Z1620 u96 96),Z3545,(R (R Z5154 u78 78) u96 96),(R (R Z5765 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z184 72),(R Z5827 u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,(R (R (R Z1833 u67 67) u97 97) u115 115),Z3620,Z5221⟩,⟨⟨(R Z693 u16 16),(R Z7200 u82 82),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u107 Z2226 107),(R u81 (R Z4170 u78 78) 81),(R Z5392 u102 102)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R Z7599 u85 85),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,Z2483,(R u81 Z4654 81),Z5521⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R u126 Z3206 126) u128 128),(R Z5033 u102 102),Z5660⟩⟩,⟨⟨⟨(R u72 Z380 72),(R (R Z6781 u82 82) u88 88),(R u72 Z380 72),(R u72 Z380 72)⟩,(R (R (R (R Z1939 u69 69) u97 97) u102 102) u117 117),Z3712,(R Z5246 u90 90)⟩,⟨⟨(R u72 Z808 72),(R (R (R Z7294 u16 16) u82 82) u85 85),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u43 Z2249 43),(R u81 Z4294 81),(R (R Z5433 u90 90) u96 96)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u88 88),(R u120 Z2673 120),(R Z4924 u90 90),Z5554⟩,⟨Z1575,Z3319,(R Z5070 u78 78),Z5699⟩⟩,⟨⟨⟨Z472,Z6909,Z472,Z472⟩,Z2049,Z3800,Z5279⟩,⟨⟨Z999,(R (R Z7344 u16 16) u89 89),Z999,Z999⟩,(R u45 Z2311 45),(R u81 Z4418 81),Z5459⟩,⟨Z1324,(R (R u120 (R Z2891 u88 88) 120) u128 128),Z4965,(R Z5602 u90 90)⟩,⟨Z1592,Z3458,(R (R (R Z5119 u78 78) u90 90) u102 102),Z5735⟩⟩,⟨⟨⟨Z565,(R Z7086 u83 83),Z565,Z565⟩,(R u109 (R u107 Z2129 107) 109),(R (R u81 Z4070 81) u90 90),Z5339⟩,⟨⟨Z1102,(R (R Z7430 u82 82) u88 88),Z1102,Z1102⟩,(R u45 Z2338 45),(R u81 Z4534 81),(R Z5482 u102 102)⟩,⟨(R u92 Z1449 92),(R u107 Z3044 107),(R Z5002 u96 96),(R (R Z5629 u90 90) u102 102)⟩,⟨(R u64 Z1629 64),Z3569,(R (R Z5171 u78 78) u102 102),(R Z5773 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5838,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1858,Z3654,(R Z5225 u96 96)⟩,⟨⟨(R Z697 u16 16),(R Z7234 u88 88),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u107 Z2230 107),(R (R u81 Z4202 81) u90 90),Z5409⟩,⟨⟨Z1148,(R Z7656 u88 88),Z1148,Z1148⟩,(R u49 (R Z2505 u17 17) 49),(R u81 Z4690 81),Z5531⟩,⟨Z1522,Z3211,Z5042,(R Z5671 u96 96)⟩⟩,⟨⟨⟨(R u72 Z388 72),(R Z6797 u83 83),(R u72 Z388 72),(R u72 Z388 72)⟩,Z1955,Z3724,Z5253⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z7305 u16 16) u82 82),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u107 Z2269 107),(R (R u81 Z4318 81) u90 90),(R Z5438 u90 90)⟩,⟨Z1206,(R u126 (R u120 Z2775 120) 126),Z4934,Z5569⟩,⟨Z1579,Z3352,(R Z5096 u78 78),(R (R Z5709 u96 96) u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z506 u66 66) u73 73) u78 78) u90 90),(R (R Z6933 u82 82) u85 85),(R (R (R (R Z506 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z506 u66 66) u73 73) u78 78) u90 90)⟩,Z2060,Z3861,(R Z5289 u102 102)⟩,⟨⟨Z1008,(R Z7362 u16 16),Z1008,Z1008⟩,(R u109 Z2316 109),(R (R u81 Z4450 81) u90 90),(R Z5466 u96 96)⟩,⟨(R Z1330 u28 28),Z2956,(R Z4979 u90 90),(R (R Z5608 u90 90) u96 96)⟩,⟨Z1612,Z3464,(R (R Z5126 u78 78) u90 90),Z5744⟩⟩,⟨⟨⟨(R (R Z591 u16 16) u28 28),Z7139,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2177,(R u81 Z4098 81),Z5362⟩,⟨⟨Z1106,(R Z7456 u82 82),Z1106,Z1106⟩,(R u45 (R u43 Z2383 43) 45),(R (R (R u81 Z4558 81) u96 96) u102 102),Z5488⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R u92 Z3082 92),Z5007,(R Z5635 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z3578,(R Z5182 u78 78),(R Z5787 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u102 102),Z5851,(R (R (R (R Z298 u66 66) u69 69) u78 78) u102 102),(R (R (R (R Z298 u66 66) u69 69) u78 78) u102 102)⟩,Z1877,Z3682,(R Z5235 u90 90)⟩,⟨⟨(R Z749 u16 16),Z7257,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2241 107),(R u81 Z4234 81),Z5419⟩,⟨⟨Z1155,Z7819,Z1155,Z1155⟩,(R u49 Z2579 49),(R u81 Z4726 81),Z5541⟩,⟨Z1531,(R Z3260 u128 128),Z5050,(R Z5682 u102 102)⟩⟩,⟨⟨⟨(R (R u72 Z400 72) u88 88),(R Z6823 u88 88),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,Z2020,Z3756,Z5262⟩,⟨⟨Z954,(R (R Z7311 u16 16) u83 83),Z954,Z954⟩,(R u107 Z2273 107),(R u81 Z4346 81),Z5447⟩,⟨(R Z1278 u17 17),(R u120 Z2821 120),(R Z4953 u90 90),Z5578⟩,⟨Z1583,Z3436,(R (R Z5102 u78 78) u90 90),(R Z5716 u96 96)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R (R Z6959 u85 85) u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u120 Z2083 120),Z3875,Z5298⟩,⟨⟨(R Z1065 u17 17),(R (R Z7406 u82 82) u83 83),(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R u109 Z2326 109),(R u81 Z4470 81),(R Z5472 u96 96)⟩,⟨(R Z1381 u28 28),(R (R (R Z2996 u90 90) u114 114) u121 121),(R (R Z4983 u90 90) u102 102),(R (R Z5612 u90 90) u96 96)⟩,⟨Z1616,Z3506,(R (R Z5148 u78 78) u96 96),(R Z5755 u96 96)⟩⟩,⟨⟨⟨(R u45 Z622 45),(R (R Z7176 u16 16) u88 88),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2203,(R u81 (R Z4126 u78 78) 81),(R Z5373 u96 96)⟩,⟨⟨Z1110,(R (R Z7492 u83 83) u85 85),Z1110,Z1110⟩,(R u109 (R u107 Z2409 107) 109),(R (R u81 Z4578 81) u96 96),Z5494⟩,⟨Z1477,(R u45 Z3121 45),(R (R Z5013 u96 96) u102 102),(R Z5642 u90 90)⟩,⟨Z1749,Z3595,Z5208,Z5799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15130 ok15130)
