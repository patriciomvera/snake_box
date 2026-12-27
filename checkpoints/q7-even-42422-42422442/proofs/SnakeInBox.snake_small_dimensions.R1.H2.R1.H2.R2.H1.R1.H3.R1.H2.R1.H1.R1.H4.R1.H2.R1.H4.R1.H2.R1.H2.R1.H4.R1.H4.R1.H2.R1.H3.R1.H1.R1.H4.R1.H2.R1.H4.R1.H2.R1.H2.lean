import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s35357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 1153051256911921172) (lf 57349)) (node (lf 1319053) (lf 8264825971336519286800) (lf 9003074065242245660740) (lf 1319053)) (node (lf 5302181895) (lf 1080973869248479296) (lf 5302181895) (lf 5302181895)) (node (lf 15638241445) (lf 855771899257929736) (lf 15638241445) (lf 15638241445))) (node (node (lf 40134926082057) (lf 3195235) (lf 1062977066146562152) (lf 40134926082057)) (node (lf 57727649128485) (lf 9150593946049359642640) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871693) (lf 1004396184787566604) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 7674485122781442850828) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 1116971880478695440) (lf 8781713118765142343716) (lf 87420906365067)) (node (lf 16040583311) (lf 819741997224263710) (lf 16040583311) (lf 16040583311)) (node (lf 132505178579089) (lf 1004399484933111844) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852679219) (lf 1153014972490792972) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704458261) (lf 136350381572140) (lf 1071957878195994672) (lf 5704458261)) (node (lf 136901614297257) (lf 7600977385056530694184) (lf 136901614297257) (lf 136901614297257)) (node (lf 1558296054108602394) (lf 127557510299752) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 2007277) (lf 828759097989267470) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3506497) (lf 765703206855852070) (lf 1597587)) (node (lf 15100813471) (lf 7600815242275805528080) (lf 15100813471) (lf 15100813471)) (node (lf 12101424440460528091144) (lf 1117024657037197376) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 6494001586253917896712) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261111941) (lf 3457393) (lf 828755800930730020) (lf 110512261111941)) (node (lf 101716168319113) (lf 8264898033328603856920) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300559) (lf 140752454778892) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152652) (lf 738678309214519308) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9346855575561) (lf 1080947480969109528) (lf 1062950678270148646) (lf 9346855575561)) (node (lf 62125695639569) (lf 954849988058808350) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728659) (lf 140752454975524) (lf 1728659) (lf 1728659)) (node (lf 16712114389) (lf 1153019370537369612) (lf 16712114389) (lf 16712114389))) (node (node (lf 3691175943) (lf 109962102112320) (lf 1153049059767681072) (lf 3691175943)) (node (lf 4362592287) (lf 109955995140140) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 1062965524495695952) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 101165808386068) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 101166882226224) (lf 13221568645)) (node (lf 1466531) (lf 7527091316375616405520) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 8265096220299510841420) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 7674647250169005228040) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403029131) (lf 3408255) (lf 9002803831672416895012) (lf 10403029131)) (node (lf 10994736873683535806474) (lf 918817891968090136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434569) (lf 1062965520469164052) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 6493992581253686394892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316511015049) (lf 954849988058570782) (lf 9002803834970951778346) (lf 97316511015049)) (node (lf 133052920774802) (lf 8265096195010743402526) (lf 133052920774802) (lf 133052920774802)) (node (lf 974871) (lf 1098994318964588586) (lf 974871) (lf 974871)) (node (lf 1693419988264583272) (lf 9002893890470824935436) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 153933305774088) (lf 954873085252239432) (lf 1153051258925187122) (lf 153933305774088)) (node (lf 21475369008) (lf 1117004865827602476) (lf 21475369008) (lf 21475369008)) (node (lf 876647) (lf 720652915320127496) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 1153011674492731412) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 107764488863812) (lf 9597689991)) (node (lf 12282306727) (lf 8265042144118633463824) (lf 12282306727) (lf 12282306727)) (node (lf 8634004080183119200394) (lf 792708306778325000) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 8781587002582412951560) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797121270329483268) (lf 819734301515366416) (lf 8560145024297365651492) (lf 9887797121270329483268)) (node (lf 11879669903) (lf 8855364980474223640600) (lf 11879669903) (lf 11879669903)) (node (lf 101553901350691461298487312) (lf 122608298491966) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303419347177) (lf 7674593209172499939340) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7674638247921714299016) (lf 1116999921246863400) (lf 8781713122063677227050) (lf 7674638247921714299016)) (node (lf 101717107957911) (lf 7379517376979811090472) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002143725928598) (lf 1099000916437008432) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445854497302812360920) (lf 720657313769357326) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7969822190145161560200) (lf 1117009266760155220) (lf 1099008063799459948) (lf 7969822190145161560200)) (node (lf 117111747322053) (lf 8855337975369133785142) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 6493893499862860808200) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 855785094202769428) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 765702107344224292) (lf 1138821)) (node (lf 1288046537603203086) (lf 711647908914774032) (lf 8781695128555888640080) (lf 1288046537603203086)) (node (lf 13490512007) (lf 1008918473160097856) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 140748226887688) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209030) (lf 3309929) (lf 140753864228980) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 711652308303462424) (lf 97318121824421) (lf 97318121824421)) (node (lf 936861435992506508) (lf 1004400582834143244) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941613) (lf 1152999579327774732) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 107212584615960) (lf 1153055656032239652) (lf 9731956871)) (node (lf 1071961176731369614) (lf 927828389891768350) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353681) (lf 122607895871524) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224480056519836713138) (lf 7231916387398939181068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 107214598045750) (lf 8707718983484380266544) (lf 14295408787)) (node (lf 136351858475176) (lf 8855364989270316662824) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826971) (lf 134154580066420) (lf 1826971) (lf 1826971)) (node (lf 25636487230) (lf 1153018271159943182) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1062940782262845478) (lf 1409359877)) (node (lf 10805780625) (lf 9150341744470226436112) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147973) (lf 8855355999663247949896) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 828755799051681800) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 3375481) (lf 8707628904894762926116) (lf 110512261243017)) (node (lf 128105521225897) (lf 900803493190008856) (lf 128105521225897) (lf 128105521225897)) (node (lf 131405532717199) (lf 87970863013908) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 801728703997820940) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361898505) (lf 1116982327987077144) (lf 8707800042780114944038) (lf 44531361898505)) (node (lf 11879653521) (lf 7600959365160463040542) (lf 11879653521) (lf 11879653521)) (node (lf 12544200348022960848916) (lf 1062972118746890278) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 991351) (lf 1044936278015803404) (lf 991351) (lf 991351))) (node (node (lf 12282175639) (lf 113260637044800) (lf 1153052358302613552) (lf 12282175639)) (node (lf 4362592287) (lf 123151745286188) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802128) (lf 1062977070374420584) (lf 193520556802128) (lf 193520556802128)) (node (lf 3514795) (lf 1062937482922655764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 1044931881311469616) (lf 11074183301)) (node (lf 92370051022980) (lf 8855256889685120040976) (lf 92370051022980) (lf 92370051022980)) (node (lf 8560262138234951729288) (lf 9150666036628746534988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 855785093397463048) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3539327) (lf 7231925407792333471780) (lf 11476787339)) (node (lf 26941055131661) (lf 1080947480969347096) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 122606553661476) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 7231862344203410636812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559503) (lf 1008893184392585246) (lf 1153019372550635562) (lf 114910844559503)) (node (lf 7852040213) (lf 9150593953745941037086) (lf 7852040213) (lf 7852040213)) (node (lf 1777863) (lf 116010826203184) (lf 1777863) (lf 1777863)) (node (lf 206716307144808) (lf 8781587004781436207116) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 88520954912905) (lf 927853686511222860) (lf 1062953978012991550) (lf 88520954912905)) (node (lf 614467) (lf 1008922871206674476) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 6493884492663606050824) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1153014973027663892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 134152767930484) (lf 10134610055)) (node (lf 12282290311) (lf 7822338300747308433424) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 950373879711924232) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 1153049057083326472) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13758505101) (lf 107212047908880) (lf 1153025969217847332) (lf 13758505101)) (node (lf 16040468647) (lf 8855446045267516456984) (lf 16040468647) (lf 16040468647)) (node (lf 114912858316945) (lf 129756533358700) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 9002758782482003574796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 10939269164) (lf 1153055656434892842) (lf 1204243)) (node (lf 135802505339063) (lf 8855256902879259574312) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 122607895986226) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302006923448) (lf 101165808336910) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1302683) (lf 1117015865977405536) (lf 8560172060188781084734) (lf 1302683)) (node (lf 117111478853765) (lf 9150503894947532996662) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 720657313366704136) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 140749837598740) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 855774099891798052) (lf 1138823)) (node (lf 10551816850382935736334) (lf 7600770206279531741200) (lf 9003074071839315427408) (lf 10551816850382935736334)) (node (lf 8486430125394151096454) (lf 1008919572671742016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 6567779555349635563528) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 3195245) (lf 828753601907441700) (lf 110510650499207)) (node (lf 101716705222823) (lf 8264852997332330070040) (lf 101716705222823) (lf 101716705222823)) (node (lf 61028331806735) (lf 1004407179904008204) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144652) (lf 6272559594774731063308) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 900809545872900120) (lf 1153014974235623462) (lf 13892722831)) (node (lf 35737416605737) (lf 1116979577059901470) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966672) (lf 1044951123033391140) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7852679253) (lf 8781442889593360089100) (lf 7852679253) (lf 7852679253))) (node (node (lf 14295408773) (lf 954863187500105782) (lf 8781532981377116962864) (lf 14295408773)) (node (lf 136351858360472) (lf 9150666016837537234984) (lf 136351858360472) (lf 136351858360472)) (node (lf 2056395) (lf 1062972120357503038) (lf 2056395) (lf 2056395)) (node (lf 17249018081) (lf 8707800029585975410702) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 801734202898137130) (lf 2483134469)) (node (lf 1008894837821472912) (lf 918813493921415184) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128106595147913) (lf 9150512912042392404040) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454227529) (lf 6567833598545164107784) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379454317793297612932) (lf 3473785) (lf 6567833613938326896676) (lf 7379454317793297612932)) (node (lf 8560118009301034123428) (lf 1008889885857513496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125265038) (lf 1004392886789505044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 936836692819181580) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44533509398537) (lf 107212987269150) (lf 6567833617236861780010) (lf 44533509398537)) (node (lf 131953274978448) (lf 7600977379558972555294) (lf 131953274978448) (lf 131953274978448)) (node (lf 972894631594852500) (lf 950357389318963242) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974903) (lf 140749837533196) (lf 974903) (lf 974903))) (node (node (lf 12282224791) (lf 123156241842240) (lf 1062950679075455026) (lf 12282224791)) (node (lf 4228309023) (lf 927851479636181036) (lf 4228309023) (lf 4228309023)) (node (lf 123709622460577) (lf 1099008066416705644) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227913) (lf 6125057704176870785044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3244369) (lf 140749300826160) (lf 1105927)) (node (lf 125355399856260) (lf 927820693310537744) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302231115) (lf 9150666041026793046100) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 7674701293364533772296) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 684626312694005776) (lf 855785095276511268) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7822320290746845429784) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 122606956314666) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 8781388846397831544844) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 97317584773261) (lf 1116982328389730334) (lf 140749837778986) (lf 97317584773261)) (node (lf 1499191) (lf 900812289283031080) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 1004410480854859824) (lf 2023635) (lf 2023635)) (node (lf 141303956283625) (lf 9003056020057410568204) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349897) (lf 954876383787122766) (lf 1044949475108126800) (lf 101715631349897)) (node (lf 1613893) (lf 1117015860944044076) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 8560081965106489327636) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 1071961175657136190) (lf 7305658333200028598407)) (node (lf 1384489) (lf 7822347307946563190800) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 140752454746120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1153052355618258952) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204107) (lf 927820693310562320) (lf 8707800041680603316260) (lf 17043571204107)) (node (lf 12819194023) (lf 756691603112132638) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353743) (lf 17181179987) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 828755799320117260) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 112155286667299) (lf 8560090987698906873904) (lf 12013723795)) (node (lf 135802505322675) (lf 954855485616947240) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885001) (lf 1062972119552196658) (lf 16711885001) (lf 16711885001)) (node (lf 17249034485) (lf 828752500919402510) (lf 17249034485) (lf 17249034485))) (node (node (lf 10671579275) (lf 6198790635077291409424) (lf 9002947961154144174142) (lf 10671579275)) (node (lf 8412670172896167502018) (lf 8265096208204882935862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 8707529810309797806088) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 1153025968144105492) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1062939682751217700) (lf 1204363)) (node (lf 8191210140627843072142) (lf 9150296708473952649232) (lf 1153051262549065832) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 1080980466318344256) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 3244399) (lf 9002758795676143108132) (lf 84122371432581)) (node (lf 128104447402121) (lf 6715371531134182948888) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920481182758518798) (lf 1062972117002059788) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177957) (lf 7231790286609372577804) (lf 16175177957) (lf 16175177957))) (node (node (lf 113810124955783) (lf 954852741401444376) (lf 8560081975002093977638) (lf 113810124955783)) (node (lf 62126769446957) (lf 9150404802561591132190) (lf 62126769446957) (lf 62126769446957)) (node (lf 680003) (lf 1071972720797663268) (lf 680003) (lf 680003)) (node (lf 7852564565) (lf 7010564465713276665868) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080579607) (lf 1080963977066709046) (lf 9002947953457562779696) (lf 2080579607)) (node (lf 172627486720026) (lf 927841584031383596) (lf 172627486720026) (lf 172627486720026)) (node (lf 6510321749) (lf 1044951125180874820) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 747685509006147604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 1062942981286101034) (lf 4630814725)) (node (lf 417827) (lf 1080943082922672144) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 7822347340931912024140) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 8560081958509419560968) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3219847) (lf 7674638258362913259556) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 8264961083723387158552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53331750412365) (lf 116010825973780) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 1098966279404814348) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389090457605734408) (lf 107212987432990) (lf 7674638261661448142890) (lf 10035389090457605734408)) (node (lf 133602945163411) (lf 9150503881753393463326) (lf 133602945163411) (lf 133602945163411)) (node (lf 974931) (lf 1004417077522071594) (lf 974931) (lf 974931)) (node (lf 16577880247) (lf 1153025967607234572) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261021641035644936) (lf 136350381572160) (lf 1153025970157371442) (lf 1261021641035644936)) (node (lf 175926223028272) (lf 1117002666804314156) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976446263456) (lf 140753864646772) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 7010501419716539875348) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1062947379332612146) (lf 1543626759)) (node (lf 10847144912192706764834) (lf 1116971880478670864) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13758980235) (lf 950349690455752712) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 8707745983091911983112) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887652990688889487364) (lf 756683906732064784) (lf 1071957877390688292) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 7822338305145354944536) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 122607493185586) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 6494001588452941152268) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114910844559497) (lf 92369916002344) (lf 1153029268155433002) (lf 114910844559497)) (node (lf 11437512784544503578646) (lf 1008898681950535720) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826967) (lf 1044957720908464176) (lf 1826967) (lf 1826967)) (node (lf 141303956185305) (lf 1153051256375050252) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7969714099905612644488) (lf 1008922875703066708) (lf 1062977067757174888) (lf 7969714099905612644488)) (node (lf 46734143692805) (lf 927841584031465526) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925315) (lf 8781280757807751200776) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 828760197903564820) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 140750643003460) (lf 13745036271621)) (node (lf 26940786663433) (lf 8265096187314162008080) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 122606285062156) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 6051171644292049518604) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789811215) (lf 1008913528579162128) (lf 8707908128071660404772) (lf 43432789811215)) (node (lf 16040583339) (lf 7822176178857304195102) (lf 16040583339) (lf 16040583339)) (node (lf 132505178579145) (lf 950352990869733412) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107209818288) (lf 8560054939110678544396) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1677893651) (lf 123156241842220) (lf 855785096081817648) (lf 1677893651)) (node (lf 9076626847213796245654) (lf 7600959370658021179432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 116011631575108) (lf 761883) (lf 761883)) (node (lf 2056429) (lf 6494019603950962294798) (lf 2056429) (lf 2056429))) (node (node (lf 1269909) (lf 7379382255796850196496) (lf 8707800059272789360708) (lf 1269909)) (node (lf 8412670172895966150788) (lf 918844280247222336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 747685508200841224) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 9002947938064399990804) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 1153052356423565332) (lf 90119)) (node (lf 1220749) (lf 8855121781696298680336) (lf 1153051260133146692) (lf 1220749)) (node (lf 98531217785703672605851654) (lf 1117002666804314176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 936836692550746120) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 140753058922600) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 9150666003643397701648) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 792710505801580556) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 8707502790911056789516) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9003074047650059616292) (lf 9731956875)) (node (lf 855780697633505422) (lf 86865713922078) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132506252353737) (lf 950357388916310052) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 6567833600744187363340) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425477) (lf 136352529055788) (lf 1098979475960266800) (lf 5704425477)) (node (lf 136901614297241) (lf 7822338313941447966760) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827027) (lf 129756533555308) (lf 1827027) (lf 1827027)) (node (lf 140754267570412) (lf 7231916388498450808846) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 792724804620124198) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 7822176171160722800656) (lf 88521357598865) (lf 88521357598865)) (node (lf 12101532526851584983048) (lf 7600977402648716738632) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911015) (lf 7674593206973476683784) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 3482023) (lf 7010528450110397169700) (lf 92919001391241)) (node (lf 128105521160357) (lf 8855193843688383250456) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967751) (lf 122606285078542) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 747685508469276684) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 1080953530968047640) (lf 140749837746214) (lf 26939175854093)) (node (lf 62126769446929) (lf 1008893184392560670) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 950352991003951142) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 855785093665898508) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 109964249595968) (lf 8781713125362212110384) (lf 10268893331)) (node (lf 532543) (lf 112155286831148) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 1062972121565462608) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 855771900063236116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 855780696961564720) (lf 10000375941)) (node (lf 1351717) (lf 7600878292670588829712) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 8855392030659290234956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 8707664918298619166728) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3441023) (lf 1153018272636338212) (lf 11476770955)) (node (lf 15771984011) (lf 927825091357048856) (lf 15771984011) (lf 15771984011)) (node (lf 44535523123217) (lf 140751649538068) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946257) (lf 6567779557548658819084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 954852741804097566) (lf 1153018273038991402) (lf 114908697059465)) (node (lf 3422855189) (lf 8855392005370522796062) (lf 3422855189) (lf 3422855189)) (node (lf 1540295949250248726) (lf 140751649718314) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 206716307161204) (lf 1153029266142167052) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 1153055656971763762) (lf 84122774184073)) (node (lf 1597507) (lf 954876376337989676) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 6051162634893771505672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 1153012774004375572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 114361558630480) (lf 10134560903)) (node (lf 15503532199) (lf 8855337954478412857360) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 950356287525617672) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 9002947931467330224136) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731940491) (lf 878301992559493136) (lf 8707718976887310499876) (lf 9731940491)) (node (lf 16040468651) (lf 9150512885654113337368) (lf 16040468651) (lf 16040468651)) (node (lf 114912858317001) (lf 116011631378500) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 8560036924712169029644) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7674638256168252850316) (lf 100066497314860) (lf 9003074050948594499626) (lf 7674638256168252850316)) (node (lf 135802102669491) (lf 7527091329569755938856) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272277) (lf 140751649767472) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812360888) (lf 1153002877996924942) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 1117009268907638868) (lf 140753327554668) (lf 1269787)) (node (lf 125907840344261) (lf 9150485880549023481910) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 7674485120582419595272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 936849887495585812) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 792723705108496420) (lf 1204357)) (node (lf 1288063580369010710) (lf 6715326490739862650896) (lf 9003056057440805912656) (lf 1288063580369010710)) (node (lf 15503843527) (lf 1080976068271767616) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209028) (lf 3342697) (lf 6272640672762163413028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 7379409281792660979736) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062963875027697804) (lf 116010825908236) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129722712141) (lf 720657313635139596) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 113809185431687) (lf 878301993096364056) (lf 6494019617145101828134) (lf 113809185431687)) (node (lf 1071961176731336846) (lf 954849988058644510) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8855446076609906966728) (lf 950363985986175012) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 900827140072210486) (lf 1153025970023153712) (lf 10268876933)) (node (lf 136351858475160) (lf 8265096200508301541416) (lf 136351858475160) (lf 136351858475160)) (node (lf 1728715) (lf 134155385372788) (lf 1728715) (lf 1728715)) (node (lf 210014640652350) (lf 855785093800116238) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1098969579281874982) (lf 2483101701)) (node (lf 15100813465) (lf 819734300642869264) (lf 15100813465) (lf 15100813465)) (node (lf 110514274869385) (lf 7822347338732888768584) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841))) (node (node (lf 6198790635083801870468) (lf 3408249) (lf 8781415881189735350308) (lf 6198790635083801870468)) (node (lf 128104984289417) (lf 918817891967926296) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125297862) (lf 116009215361044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 101165808320524) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398543) (lf 1116999920173121560) (lf 1153035864956862502) (lf 44533509398543)) (node (lf 16174686377) (lf 8265042151815214858270) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262509879316) (lf 140751649685542) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 1062950676525318156) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 113262784528448) (lf 1153055656837546032) (lf 10671546515)) (node (lf 4228309023) (lf 131948912050220) (lf 4228309023) (lf 4228309023)) (node (lf 23623114844) (lf 140753059438696) (lf 23623114844) (lf 23623114844)) (node (lf 3547567) (lf 1071944682177413140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 1062946279820984368) (lf 13221666949)) (node (lf 125355601207458) (lf 9150404794865009737744) (lf 125355601207458) (lf 125355601207458)) (node (lf 8560262142083443769480) (lf 8855392031758801862734) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 936849886690279432) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624270987) (lf 89619861889040) (lf 8560090981101837107236) (lf 13624270987)) (node (lf 59926672416811) (lf 1116976278525181976) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 116009618112550) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 7674584201973245181964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 1008913529518686238) (lf 882806693443436586) (lf 88520417976457)) (node (lf 169328146415636) (lf 9150666011339979096094) (lf 169328146415636) (lf 169328146415636)) (node (lf 2023641) (lf 122607895969840) (lf 2023641) (lf 2023641)) (node (lf 141303956300009) (lf 9002947933666353479692) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 101715631349909) (lf 1008918479804039244) (lf 140750240546878) (lf 101715631349909)) (node (lf 1614019) (lf 1080980466318344236) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 6567671468958578475016) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 6567833605142233874452) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 17181376672) (lf 13355835527)) (node (lf 15503646887) (lf 8265060158517142978576) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 1004417075240370184) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 8781713103371979554824) (lf 1925227) (lf 1925227))) (node (node (lf 13758472325) (lf 900827137522073616) (lf 7674728330355460833316) (lf 13758472325)) (node (lf 12819243151) (lf 9150593950447406153752) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573321) (lf 129757338665068) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314385) (lf 1153012773467504652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 4496818220) (lf 828760199782613040) (lf 1543675923)) (node (lf 101717107859607) (lf 900812289283194920) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 950363986925699122) (lf 15101272265) (lf 15101272265)) (node (lf 9445854496202495295672) (lf 1062937482520002574) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269907) (lf 1117024659922944112) (lf 1153029269497610302) (lf 1269907)) (node (lf 125908377247941) (lf 7822347328837284118582) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 6051198663690790535176) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 7231979442191768993812) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 882795697656070180) (lf 1204359)) (node (lf 8191075032088930599054) (lf 7822131135164449013776) (lf 1153051260938453072) (lf 8191075032088930599054)) (node (lf 1646665) (lf 1080977167783411776) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 828752500516749320) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325703) (lf 3244397) (lf 7674593222366639472676) (lf 92919001325703)) (node (lf 97318121824393) (lf 8855148807692109463576) (lf 97318121824393) (lf 97318121824393)) (node (lf 12322920481182758551622) (lf 950367282910494732) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13429734148749317144620) (lf 6493920523659648335884) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671480971) (lf 900827138058944536) (lf 6567833615037838524454) (lf 10671480971)) (node (lf 26941055115281) (lf 819741997895434270) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906933904) (lf 1044957720103157796) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 66528306045013) (lf 9002803818478277361676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954846693886673028) (lf 954870335600754742) (lf 1153029268558086192) (lf 954846693886673028)) (node (lf 4228276267) (lf 100059853537324) (lf 4228276267) (lf 4228276267)) (node (lf 1663131) (lf 140751649882174) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 8781587005880947834894) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3375433) (lf 101166479573034) (lf 4630618117)) (node (lf 303139) (lf 927820693310373904) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 9150539933640156676168) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 828759097586614280) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793767399558) (lf 3506553) (lf 828759099465662500) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 1080947480969183256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092016033906830) (lf 950352989795991572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 1044923083876270092) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389073414974177288) (lf 819744752982736926) (lf 828759099868315690) (lf 10035389073414974177288)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 116010826154026) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130803) (lf 7231979437793722482700) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 123158389325888) (lf 1098979476094484530) (lf 12282159239)) (node (lf 12819292319) (lf 954873077803057196) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441441) (lf 140753327775852) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 101167016443954) (lf 1006706695)) (node (lf 1368103) (lf 954842291477413904) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 9150666047623862812768) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899561) (lf 8707718961494147710984) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 878285499884830736) (lf 936849888569327652) (lf 1155085)) (node (lf 26941055082509) (lf 8265042148516679974936) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395921) (lf 116010289201200) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 9002749775282748817420) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114910844559501) (lf 1116999920575774750) (lf 8707718980185845383210) (lf 114910844559501)) (node (lf 34638307680295) (lf 918826688060948520) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728663) (lf 950373882396278832) (lf 1728663) (lf 1728663)) (node (lf 141303956283577) (lf 1153049057351761932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 119309428072601) (lf 1008919579315667022) (lf 1062963873617641552) (lf 119309428072601)) (node (lf 46734412161093) (lf 1117024657037197356) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547)) (node (lf 3473689) (lf 8707655917696434176020) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3408225) (lf 140750240350270) (lf 1122313)) (node (lf 26940786663461) (lf 8265069165716397735952) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 950340894631034892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164705535279146) (lf 1153055654153191432) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 43431850270731) (lf 954852740864573456) (lf 8781587017975575740452) (lf 43431850270731)) (node (lf 11476983951) (lf 7379454321087469649950) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573265) (lf 17181597856) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107210014928) (lf 7010528436916257636364) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013756563) (lf 112161125400620) (lf 8707664940288851722288) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1008898681950699560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564270233) (lf 140751649783858) (lf 14564270233) (lf 14564270233)) (node (lf 17249034477) (lf 7010501416418004992014) (lf 17249034477) (lf 17249034477))) (node (node (lf 10805797005) (lf 684626311150501904) (lf 1153051259730493502) (lf 10805797005)) (node (lf 7822338331541218279556) (lf 8855392018564662329398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 9002677715489687502856) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 8707745989688981749780) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1071946882005975076) (lf 1335435)) (node (lf 8191210140077751713934) (lf 756683905188560912) (lf 1153052362060709992) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1117009263874179136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 3342703) (lf 1153012775078117412) (lf 92918464454789)) (node (lf 101716705222821) (lf 756688304577249304) (lf 101716705222821) (lf 101716705222821)) (node (lf 12322920480632667160590) (lf 1098994316951322636) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057823949) (lf 8559955859918876213260) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892837519) (lf 954870333587488792) (lf 8707655927592038826022) (lf 13892837519)) (node (lf 62125695672337) (lf 900806791725056030) (lf 62125695672337) (lf 62125695672337)) (node (lf 1745107) (lf 1098994318561935396) (lf 1745107) (lf 1745107)) (node (lf 16712114419) (lf 7231925394598193938444) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 1080971125167358006) (lf 1153035865627951152) (lf 1677910023)) (node (lf 172627486654490) (lf 1008906378532012076) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510321741) (lf 1062965523690389572) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 765699907515662356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3539273) (lf 1098971778305130538) (lf 9463472261)) (node (lf 1351843) (lf 1116971880478507024) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 8265069198701746569292) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 8707655911099364409352) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885787659) (lf 3416479) (lf 8560081973902582349860) (lf 2885787659)) (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 122607895740436) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 140748226920460) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 8560081977201117233194) (lf 79724190736521)) (node (lf 100067571941522) (lf 8265069173412979130398) (lf 100067571941522) (lf 100067571941522)) (node (lf 679959) (lf 1044951123436044330) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 7674728317161321299980) (lf 16577781943) (lf 16577781943))) (node (node (lf 153933305790484) (lf 136352529055808) (lf 8707746006181656166450) (lf 153933305790484)) (node (lf 21475369022) (lf 927853678659469356) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564909216) (lf 140753864745076) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 1098976176351641650) (lf 2617368583)) (node (lf 10847144904496058220550) (lf 7527172381168909221904) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 1004392885984198664) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 1153029265873731592) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797105876965343236) (lf 878294295977984016) (lf 1098979475154960420) (lf 9887797105876965343236)) (node (lf 11068532859376786243596) (lf 8855355973274968883224) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62127843385361) (lf 14161477792) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 6567788564747913576460) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114910844690577) (lf 107213658521640) (lf 8707800044979138199594) (lf 114910844690577)) (node (lf 11437512784544503480342) (lf 1080956277062205480) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 1062965522348212272) (lf 2023623) (lf 2023623)) (node (lf 141303956185273) (lf 9003083041655174840332) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7969822190145161576596) (lf 1008922877850550356) (lf 1099005864776204392) (lf 7969822190145161576596)) (node (lf 97926681079912863791333380) (lf 954863182198341686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 9002641686692668473352) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 7010564470111323176980) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 1044949473497514064) (lf 22541666230281)) (node (lf 57727649128487) (lf 8855391997673941401616) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 950349690724188172) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 6124958620587021942796) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 1080943082922860560) (lf 8781695104366632828964) (lf 43432789794827)) (node (lf 16040419471) (lf 8264898036627138740254) (lf 16040419471) (lf 16040419471)) (node (lf 114912724066449) (lf 1004396186398179364) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445818464106941382832) (lf 8707628891700623392780) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46730922074131) (lf 123158389325868) (lf 936849889374634032) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 7822320299542938452008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 114361557999696) (lf 680011) (lf 680011)) (node (lf 17248985325) (lf 828755799454334990) (lf 17248985325) (lf 17248985325))) (node (node (lf 1269901) (lf 7526956208386795044880) (lf 1153035866970128452) (lf 1269901)) (node (lf 1630279) (lf 927851479636181056) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 765699906710355976) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 1153035863748902932) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 1153055654958497812) (lf 77978150488493595035746308)) (node (lf 87971266199692) (lf 9150269686876188377104) (lf 1153052359644790852) (lf 87971266199692)) (node (lf 13893181639) (lf 927853678659469376) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 1044923083607834632) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 1099008062188847212) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 6198817661073102192664) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 950356287794053132) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 8781289767206029213708) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 878288798956634136) (lf 1153051257985663012) (lf 113809185431691)) (node (lf 1071961176731369638) (lf 900806791724892190) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085524113) (lf 1004400584444756004) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 828759097855049740) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 100059853537315) (lf 140749837828144) (lf 10268876947)) (node (lf 136901614182553) (lf 8265060171711282511912) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827019) (lf 129757338861676) (lf 1827019) (lf 1827019)) (node (lf 25636552814) (lf 7674638246268285353998) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1089541) (lf 3547567) (lf 801732003874881574) (lf 1089541)) (node (lf 123705863954585) (lf 8264898028930557345808) (lf 123705863954585) (lf 123705863954585)) (node (lf 12101532530700077023240) (lf 7822338331533634011208) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187435657) (lf 3506545) (lf 7674611236765148987428) (lf 110511187435657)) (node (lf 128104447385737) (lf 819738698689380376) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967695) (lf 950349690858405902) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211051) (lf 765699906978791436) (lf 7584211051) (lf 7584211051))) (node (node (lf 44531361898509) (lf 1080947480969371672) (lf 7674728331454972461094) (lf 44531361898509)) (node (lf 11216124835161333661736) (lf 1080950779504230430) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327135043605) (lf 1004399485067329574) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 882806691430170636) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671562903) (lf 112161125400640) (lf 9003074054247129382960) (lf 10671562903)) (node (lf 35738356211743) (lf 113254932676652) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 140752455336016) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 936836693356052500) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 882802294725836848) (lf 11074117765)) (node (lf 3020234789) (lf 7822239221555506102288) (lf 3020234789) (lf 3020234789)) (node (lf 7969930299079227113608) (lf 9150539935839179931724) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 9002812823478508863496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3473791) (lf 828760198977306660) (lf 13624254603)) (node (lf 128654337392778) (lf 954846689523925016) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192783) (lf 140752454844436) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 828752500785184780) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773263) (lf 954870333990141982) (lf 828760199379959850) (lf 97317584773263)) (node (lf 7852154917) (lf 9150539910550412492830) (lf 7852154917) (lf 7852154917)) (node (lf 1777875) (lf 140752455024682) (lf 1777875) (lf 1777875)) (node (lf 1693419988264583272) (lf 8560226075896518934540) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349911) (lf 1080973874818842696) (lf 936853188446388286) (lf 101715631349911)) (node (lf 565315) (lf 1008919572671741996) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 6124949611188743929864) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 6494019607249497178132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 127555698163816) (lf 11208302727)) (node (lf 100616656707719) (lf 9150485859658302554128) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388921925) (lf 1004399483054063624) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150634525732254580904) (lf 1153035862943596552) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13758472331) (lf 89619861864464) (lf 8781505953182282924068) (lf 13758472331)) (node (lf 12819243175) (lf 8855392002071987912728) (lf 12819243175) (lf 12819243175)) (node (lf 123709085573325) (lf 116012436684880) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347153) (lf 8707610877302113878028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7674638256168252850312) (lf 107214597963820) (lf 1153051258388316202) (lf 7674638256168252850312)) (node (lf 105015777091751) (lf 7822239234749645635624) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 140752455073840) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 738678309348737038) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 253979) (lf 1080987068958376032) (lf 140753461772398) (lf 253979)) (node (lf 112713432342661) (lf 7822338321638029361206) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 8707502788712033533960) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1062950677062189076) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 801730904363253796) (lf 1335429)) (node (lf 1288063580369010702) (lf 711647910256951312) (lf 1153049061915164752) (lf 1288063580369010702)) (node (lf 13893165191) (lf 1117004865827602496) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 6272631650169745866760) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 3457387) (lf 6494001601647080685604) (lf 84122371432583)) (node (lf 92919941079177) (lf 7526983234382605828120) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062962225558880396) (lf 122607895674892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722662989) (lf 6051198665889813790732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671497359) (lf 89620398735384) (lf 828755801064947750) (lf 10671497359)) (node (lf 1071961176328683662) (lf 1008893184392396830) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8265082710607389065360) (lf 1004407181514620964) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 66528306159701) (lf 8560081960708442816524) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295441557) (lf 918841538581725238) (lf 7674728336952530599984) (lf 14295441557)) (node (lf 1116994424628641944) (lf 8855446054063609479208) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2056403) (lf 17181597880) (lf 2056403) (lf 2056403)) (node (lf 210014640652350) (lf 140749837549582) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 140748629737510) (lf 4630585349)) (node (lf 15100813457) (lf 79169132527632) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035271) (lf 8265069196502723313736) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642343) (lf 8707628889501600137224) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 9002776810074652622884) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 927825091356885016) (lf 128105521160329) (lf 128105521160329)) (node (lf 8191291231262545068174) (lf 122606285127700) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 855771899526365196) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175837705) (lf 878294296917508126) (lf 1153051258119880742) (lf 26939175837705)) (node (lf 16174686353) (lf 8855337962174994251806) (lf 16174686353) (lf 16174686353)) (node (lf 134704470204565) (lf 140752454991910) (lf 134704470204565) (lf 134704470204565)) (node (lf 974963) (lf 1071957875780075532) (lf 974963) (lf 974963))) (node (node (lf 12282159251) (lf 116559171977280) (lf 855785096216035378) (lf 12282159251)) (node (lf 516151) (lf 136347495432236) (lf 516151) (lf 516151)) (node (lf 23623114832) (lf 1071986467847127148) (lf 23623114832) (lf 23623114832)) (node (lf 3178761) (lf 1098966279941685268) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 1071953479075741744) (lf 13221798021)) (node (lf 1026913085091496068) (lf 900799095143661584) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443753096) (lf 9150539936938691559502) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 1062950676256882696) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 107212584542232) (lf 8707664933691781955620) (lf 11476885643)) (node (lf 24741897609229) (lf 7527172385566955733016) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 122606687879206) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 8560027917512914272268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316510998665) (lf 1080953531370700830) (lf 1044936280029069354) (lf 97316510998665)) (node (lf 169332575715364) (lf 819747494782402600) (lf 169332575715364) (lf 169332575715364)) (node (lf 1777815) (lf 950363986791481392) (lf 1777815) (lf 1777815)) (node (lf 141303956299961) (lf 1153035863212032012) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101715094446217) (lf 1080976073842098252) (lf 1062957276547874884) (lf 101715094446217)) (node (lf 1630403) (lf 1117009263874179116) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 828739306377019400) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 828759098391920660) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 1044939577892864062) (lf 11208417415)) (node (lf 127005875298439) (lf 8855355968876922372112) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551661581) (lf 1044957718224109576) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 9003074032256896827400) (lf 7449976939) (lf 7449976939))) (node (node (lf 918813498284261508) (lf 918841536031588368) (lf 1153029267752779812) (lf 918813498284261508)) (node (lf 16040583345) (lf 9150666008041444212760) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595529) (lf 130856044986478) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 6494019602851450667020) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422724115) (lf 13086752812) (lf 7231925414389403238448) (lf 3422724115)) (node (lf 135802102669479) (lf 918826688061112360) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 950367285460631602) (lf 16711950553) (lf 16711950553)) (node (lf 2056435) (lf 140748226936846) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 1117024662070427760) (lf 8707800055974254477374) (lf 1269899)) (node (lf 117111747289221) (lf 8855364996966898057270) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 6567707497755597504520) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 7674701299961603538964) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 936838893184614436) (lf 1335431)) (node (lf 8191210140627843104918) (lf 8264852992934283558928) (lf 1153052360450097232) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1117005965339246656) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 7010501413119470108680) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370119) (lf 3162479) (lf 8560036937906308562980) (lf 110511187370119)) (node (lf 128104984289447) (lf 9150296712871999160344) (lf 128104984289447) (lf 128104984289447)) (node (lf 12322785372643846045710) (lf 950373879980359692) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16175177963) (lf 828743704692031500) (lf 16175177963) (lf 16175177963))) (node (node (lf 113810124955787) (lf 918823944382414872) (lf 828759099599880230) (lf 113810124955787)) (node (lf 62125695672361) (lf 8264961087021922041886) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 1062965521542905892) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121131109) (lf 1153018271025725452) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 8560226095687728234544) (lf 1237015)) (node (lf 3422904347) (lf 900819985864507436) (lf 3422904347) (lf 3422904347)) (node (lf 2056347) (lf 140752455188542) (lf 2056347) (lf 2056347)) (node (lf 141303956250849) (lf 1153051256509267982) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483200005) (lf 3408201) (lf 882798996190953514) (lf 2483200005)) (node (lf 319523) (lf 954842291477250064) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 8855446071655795523656) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 7010555456314998652936) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7379454317793767399556) (lf 3539321) (lf 7010555471708161441828) (lf 7379454317793767399556)) (node (lf 8560118005452542083208) (lf 1116976278525018136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 950356288330924052) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1062937482385784844) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389090457605750796) (lf 878301993499017246) (lf 7010555475006696325162) (lf 10035389090457605750796)) (node (lf 450611) (lf 8265060166213724373022) (lf 450611) (lf 450611)) (node (lf 1098995421161226388) (lf 950367284923760682) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 8707718963693170966540) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 131952334995520) (lf 140749837844530) (lf 1253401)) (node (lf 12819284126) (lf 1008916274136809516) (lf 12819284126) (lf 12819284126)) (node (lf 141302345375905) (lf 140753327874156) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 855781796473192498) (lf 2617319431)) (node (lf 30239321546759) (lf 1008885487811166224) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893214411) (lf 116009215262728) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 1153025967338799112) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42332338626571) (lf 711647910458277904) (lf 1044936279626416164) (lf 42332338626571)) (node (lf 59926672416805) (lf 8855337958876459368472) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418129) (lf 122607358967856) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 1153011673955860492) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 97317584773257) (lf 92369915838504) (lf 1153025969620500522) (lf 97317584773257)) (node (lf 11437260579116744491030) (lf 927833887449907240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827015) (lf 1004417077924724784) (lf 1827015) (lf 1827015)) (node (lf 136905641238713) (lf 8781713105571002810380) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119309428007049) (lf 1117005968225271886) (lf 1098992670636671056) (lf 119309428007049)) (node (lf 55530505183301) (lf 900819985864589366) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 9002803822876323872788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 936856485370658884) (lf 13745036271623)) (node (lf 22542605918217) (lf 8855364976076177129488) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 1004384090159480844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 5460875833932270125068) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 954870333050617872) (lf 9002947946860493013028) (lf 17043571204103)) (node (lf 16040419495) (lf 7527028273677414498334) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595473) (lf 17181696160) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014896) (lf 7231889365801174908940) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7748434236364146507923) (lf 113260637044780) (lf 9002812845468741419056) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1080956277062369320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711884953) (lf 140752455090226) (lf 16711884953) (lf 16711884953)) (node (lf 2105595) (lf 8707601871202370748430) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 6715299469142098378768) (lf 1153052359242137662) (lf 1319067)) (node (lf 8412634141899923931268) (lf 8855446061760190873654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1153002877594271752) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 8707800032884510294036) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1098968479770247204) (lf 1597579)) (node (lf 10805829785) (lf 756683906530738192) (lf 1153055660595642472) (lf 10805829785)) (node (lf 57729796874249) (lf 1080987063388209216) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 9002749773083725561864) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325701) (lf 3375473) (lf 6494019616045590200356) (lf 92919001325701)) (node (lf 97318121808009) (lf 7600815246673852039192) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300615) (lf 1099000914021089292) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177933) (lf 8707529812508821061644) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600770206283894702214) (lf 1008895936929988632) (lf 1153018272770555942) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 918821190502973470) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 1099000915631702052) (lf 1728707) (lf 1728707)) (node (lf 16443662549) (lf 8560090967907697573900) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691192343) (lf 1116992774085738550) (lf 8707908134668730171440) (lf 3691192343)) (node (lf 1564735) (lf 1080963973643681836) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1098994320709419076) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 792721505279934484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 140748898172970) (lf 10000343173)) (node (lf 1368227) (lf 819734301314039824) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 8855365009061525962828) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 8781442887394336833544) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885804043) (lf 3359103) (lf 8707655926492527198244) (lf 2885804043)) (node (lf 3020251147) (lf 9150404799263056248856) (lf 3020251147) (lf 3020251147)) (node (lf 44535523155985) (lf 950363984912433172) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080995317913796814) (lf 6125057699778824273932) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015053) (lf 918841536971112478) (lf 8707655929791062081578) (lf 97316511015053)) (node (lf 133053122240674) (lf 8855364983772758523934) (lf 133053122240674) (lf 133053122240674)) (node (lf 974919) (lf 1062965521945559082) (lf 974919) (lf 974919)) (node (lf 1117028513516142774) (lf 8707745985290935238668) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1261021641035644936) (lf 918844288233209928) (lf 8707800049377184710706) (lf 1261021641035644936)) (node (lf 175926223028272) (lf 1008918473160097836) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 5239505895649074839560) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211535) (lf 8560027921910960783380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 140749435043890) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 7600959357463881646096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 1004393985495842824) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 8560226073697495678984) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81000834017446539126980612) (lf 79167790276624) (lf 140749837729828) (lf 81000834017446539126980612)) (node (lf 11879669927) (lf 9150503878454858579992) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192721) (lf 14966784160) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363505) (lf 828753600296828940) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6493974569610265067656) (lf 1008898686447255592) (lf 8707908131370195288106) (lf 6493974569610265067656)) (node (lf 105015777091763) (lf 1116985074618040360) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 1071972721602969648) (lf 1630359) (lf 1630359)) (node (lf 141303956054201) (lf 1153052355886694412) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7969822186296669536392) (lf 1080980469741125716) (lf 140753059119208) (lf 7969822186296669536392)) (node (lf 97926681115941660810297348) (lf 1008906378532094006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1152998479547695112) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 8707664924895688933396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 1062963872007028816) (lf 40133852274697)) (node (lf 57727112241161) (lf 9150539902853831098384) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871749) (lf 1004392886252634124) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 6493893502061884063756) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961376916589078724614) (lf 1080971122617221136) (lf 9003056033251550101540) (lf 9961376916589078724614)) (node (lf 12819161231) (lf 8855193846986918133790) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353741) (lf 792723699941113892) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818463007429755056) (lf 8781415867995595816972) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5704425491) (lf 131952334995500) (lf 1044936280431722544) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 8265042157312772997160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 122609506648144) (lf 679963) (lf 679963)) (node (lf 2105589) (lf 7674611224670521081870) (lf 2105589) (lf 2105589))) (node (node (lf 10805747853) (lf 7600743184681767469072) (lf 1153049061109858372) (lf 10805747853)) (node (lf 5302198343) (lf 954873077803057216) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 792721504474628104) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 1153049057888632852) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 1106053) (lf 3359031) (lf 747687708834709540) (lf 1106053)) (node (lf 1302559) (lf 6198817656675055681552) (lf 8707908152260916215888) (lf 1302559)) (node (lf 15503794375) (lf 954875276826345536) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1062937482117349384) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 140753327358060) (lf 79791760605869319544422404)) (node (lf 10920940892388331913224) (lf 711652306961285144) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062963875027697860) (lf 950357387305697292) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224444023324234301610) (lf 9002650696090946486284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 89620398571544) (lf 1153052357497307172) (lf 87420906365063)) (node (lf 1071953479747289230) (lf 918821190502809630) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178546321) (lf 116010826104868) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846315699) (lf 7010555458514021908492) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 100066497396790) (lf 8560145030894435418160) (lf 117108257235091)) (node (lf 101717040758936) (lf 7822347321140702724136) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056415) (lf 130856850489454) (lf 2056415) (lf 2056415)) (node (lf 25636552766) (lf 8707655914397899292686) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 872488965) (lf 3178821) (lf 101166211137574) (lf 872488965)) (node (lf 123705863954577) (lf 8855193839290336739344) (lf 123705863954577) (lf 123705863954577)) (node (lf 12101532530700077006856) (lf 8265060189303468556360) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 6494019600652427411464) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 3252619) (lf 8560054952304818077732) (lf 110512261177481)) (node (lf 101716705222793) (lf 83567179038744) (lf 101716705222793) (lf 101716705222793)) (node (lf 131405532717255) (lf 950356287928270862) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856929871) (lf 792721504743063564) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 26939175854089) (lf 1080971123154092056) (lf 8707745999584586399782) (lf 26939175854089)) (node (lf 91882494649641645356941328) (lf 1116979577060065310) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 12544308438262509879364) (lf 1044957720237375526) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 936849886958714892) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 112163272884288) (lf 1153051258790969392) (lf 10268893319)) (node (lf 4362592311) (lf 116553870213164) (lf 4362592311) (lf 4362592311)) (node (lf 193520556802128) (lf 1062977069569114216) (lf 193520556802128) (lf 193520556802128)) (node (lf 3482023) (lf 1044923084413141012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 936845490254381104) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 8264961079325340647440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560226109437932765320) (lf 8855446073854818779212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 1153019370268934152) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3506559) (lf 7010564478907416199204) (lf 10403045515)) (node (lf 26941055131685) (lf 1008889885857677336) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412305) (lf 116009483894820) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 7010501415318493364236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817679) (lf 1008893184392323102) (lf 8707664936990316838954) (lf 114909770817679)) (node (lf 7852154901) (lf 8855446048566051340318) (lf 7852154901) (lf 7852154901)) (node (lf 1827033) (lf 950357389721616432) (lf 1827033) (lf 1827033)) (node (lf 206716307161192) (lf 8707800028486463782924) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715094462601) (lf 1117002671837872200) (lf 1044939579503476798) (lf 101715094462601)) (node (lf 581699) (lf 1117005965339246636) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 6272523563778688778248) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 8707628896098669903892) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 129754721419372) (lf 13355786375)) (node (lf 127005875314855) (lf 7600977371862391160848) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 116010825875464) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 8781695088973470040072) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731940485) (lf 79169334018064) (lf 9002866882067200196644) (lf 9731940485)) (node (lf 11879637135) (lf 9150539907251877609496) (lf 11879637135) (lf 11879637135)) (node (lf 132505178595533) (lf 127557510103144) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 8781397853597086302220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7674638256168252833928) (lf 4295327779) (lf 1153052357899960362) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 8264961092519480180776) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 116010826219570) (lf 16711885013) (lf 16711885013)) (node (lf 9187586568371679461560) (lf 792721504877281294) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221195) (lf 1117015863829921888) (lf 140753864425588) (lf 221195)) (node (lf 125908377215173) (lf 8855355989767643299894) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 1152999579059339272) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1098979474081218580) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 101166076919844) (lf 1597573)) (node (lf 1288063580368977934) (lf 7379409277394614468624) (lf 8781713142954398154832) (lf 1288063580368977934)) (node (lf 15503777927) (lf 954876376337989696) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 3178861) (lf 6567788577942053109796) (lf 92918464454791)) (node (lf 128104447402149) (lf 7600770210677578252312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062963875027648652) (lf 950363984375562252) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129722466349) (lf 6124985642184786214924) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 107212584779800) (lf 8707628905994274553894) (lf 113810124972175)) (node (lf 1450033) (lf 1080950779504066590) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 950367284521107492) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131123) (lf 8707655913298387664908) (lf 8121131123) (lf 8121131123))) (node (node (lf 117108257235077) (lf 927848737836482614) (lf 8707746005082144538672) (lf 117108257235077)) (node (lf 1116994424628641944) (lf 9150593959243499175976) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1728667) (lf 17181696184) (lf 1728667) (lf 1728667)) (node (lf 17249018097) (lf 8707745986390446866446) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 792727003643379754) (lf 1409392645)) (node (lf 123705863905425) (lf 900799095143497744) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 1153014972222357512) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454313395251101828) (lf 3449251) (lf 1153014974101405732) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 954846689523761176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125297806) (lf 950349691261059092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 882793497290637324) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361882121) (lf 89620801224734) (lf 1153055656166457382) (lf 44531361882121)) (node (lf 132503030800529) (lf 9150485867354883948574) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098997070630109380) (lf 950356289807319082) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974951) (lf 1098979473544347660) (lf 974951) (lf 974951))) (node (node (lf 10671546503) (lf 116561319460928) (lf 936849889508851762) (lf 10671546503)) (node (lf 516127) (lf 918844280247222316) (lf 516127) (lf 516127)) (node (lf 141302345441489) (lf 1099008065611399276) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211529) (lf 140748226986004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 1098975076840013872) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 918813493921579024) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663051) (lf 8855446074954330406990) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 140749837500424) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 13086752803) (lf 1153019372147982372) (lf 13624500363)) (node (lf 59926403964965) (lf 7600959361861928157208) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 116009886548010) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992464) (lf 8707601870102859120652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697043081) (lf 1080971123556745246) (lf 1062950678538584106) (lf 114908697043081)) (node (lf 169332575715348) (lf 92363272060968) (lf 169332575715348) (lf 169332575715348)) (node (lf 1728711) (lf 950367285326413872) (lf 1728711) (lf 1728711)) (node (lf 136905775456441) (lf 8707908114877520871436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119309428007061) (lf 1117004870861127756) (lf 140750643200068) (lf 119309428007061)) (node (lf 1663171) (lf 1080987063388209196) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7010393326728413020168) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 7674638249566820237332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 1062953976402378814) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 9150503874056812068880) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 140751649439752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1153051256106614792) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 927831143100301328) (lf 8560226089090658467876) (lf 1171471)) (node (lf 16040468623) (lf 756691601769955358) (lf 16040468623) (lf 16040468623)) (node (lf 114912858284177) (lf 134155385176180) (lf 114912858284177) (lf 114912858284177)) (node (lf 132506789224625) (lf 6567806579146423091212) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 109964249595948) (lf 7674647272159237783600) (lf 12013707411)) (node (lf 105015642841239) (lf 927833887450071080) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 1062965522482430002) (lf 15101272217) (lf 15101272217)) (node (lf 2056427) (lf 6493992582353198022670) (lf 2056427) (lf 2056427))) (node (node (lf 10671579283) (lf 5829855753602429288464) (lf 8781587032269226901566) (lf 10671579283)) (node (lf 125908377182341) (lf 9150512902146787754038) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852630117) (lf 7674512142180183867400) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 9002866873271107174420) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1044925284241702948) (lf 1597575)) (node (lf 8191210140627843104910) (lf 8855148803294062952464) (lf 1153055658985029712) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 1008922871206674496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 7674584199774221926408) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111943) (lf 3211631) (lf 8707610890496253411364) (lf 110512261111943)) (node (lf 128105521160359) (lf 756688303235072024) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758551566) (lf 1062965519932293132) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906726093) (lf 7010429357724455305228) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480967) (lf 918841536568459288) (lf 7674638259462424887334) (lf 10671480967)) (node (lf 35737416605713) (lf 8855256897381701435422) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 1062972118612672548) (lf 696403) (lf 696403)) (node (lf 8121131093) (lf 828760197366693900) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910035) (lf 1008913531129298998) (lf 8707800048277673082928) (lf 1677910035)) (node (lf 172627486720042) (lf 918834384642424876) (lf 172627486720042) (lf 172627486720042)) (node (lf 1126021966727823514) (lf 950373883738456132) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 141303889133792) (lf 738678309751390228) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 1044928582776586282) (lf 4630683653)) (node (lf 352291) (lf 1008885487811002384) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 9150666034429723279432) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 7674638242969750470664) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3187075) (lf 7231916400593078714404) (lf 1138699)) (node (lf 8560118009301034123400) (lf 819738699360550936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535523156041) (lf 1004399483859370004) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 1071944681640542220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605750792) (lf 89620801388574) (lf 7231916403891613597738) (lf 10035389090457605750792)) (node (lf 942131) (lf 8855355976573503766558) (lf 942131) (lf 942131)) (node (lf 680007) (lf 950373881993625642) (lf 680007) (lf 680007)) (node (lf 16712130743) (lf 9002866868873060663308) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 131954482479168) (lf 9002866889763781591090) (lf 13745439023113)) (node (lf 175926223028272) (lf 1080973869248479276) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564909264) (lf 140753462091886) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 1044932980823097394) (lf 4764803079)) (node (lf 10846928731713944436742) (lf 1080943082922835984) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15772262603) (lf 122606285029384) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 7674728314962298044424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42334217707533) (lf 878288798419763216) (lf 1062950678135930916) (lf 42334217707533)) (node (lf 59926672416781) (lf 9150485864056349065240) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 116010423418930) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 6272640659568023879692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114909770817673) (lf 878301994170105896) (lf 8707746001783609655338) (lf 114909770817673)) (node (lf 11437512784544503578662) (lf 954855485616783400) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023647) (lf 1044951123838697520) (lf 2023647) (lf 2023647)) (node (lf 136905641107641) (lf 9003074034455920082956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6789122479188201341064) (lf 1117005970372755534) (lf 140751448506448) (lf 6789122479188201341064)) (node (lf 55531042054213) (lf 918834384642506806) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 1153018271562596372) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209159) (lf 3473761) (lf 1062957274937262148) (lf 40133852209159)) (node (lf 57727112241189) (lf 9150512881256066826256) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 116009215295500) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 720654015100207116) (lf 16846266603) (lf 16846266603))) (node (node (lf 43431850270727) (lf 1008885487811190800) (lf 1153035864822644772) (lf 43431850270727)) (node (lf 12819193999) (lf 7600815249972386922526) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556937) (lf 1004393987374891044) (lf 123709085556937) (lf 123709085556937)) (node (lf 8892402629997261095088) (lf 7674611223571009454092) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 116559171977260) (lf 1153019372953288752) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1116985074618204200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 116011228921918) (lf 761931) (lf 761931)) (node (lf 2056437) (lf 1153011674090078222) (lf 2056437) (lf 2056437))) (node (node (lf 10403094669) (lf 684626312492679184) (lf 1153055657777070142) (lf 10403094669)) (node (lf 8412670170696942895236) (lf 9150666024534118629430) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 738678308946083848) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 8781587009179482718228) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 140748495519780) (lf 1335443)) (node (lf 10805829777) (lf 7527028265980833103888) (lf 1153055660864077932) (lf 10805829777)) (node (lf 12101532530700077023300) (lf 1117015860944044096) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3441009) (lf 6567806592340562624548) (lf 110511187370117)) (node (lf 128104984289445) (lf 7822176175558769311768) (lf 128104984289445) (lf 128104984289445)) (node (lf 131405666967755) (lf 140751649472524) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906676941) (lf 1153002877862707212) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 1008913529116033048) (lf 1044936279760633894) (lf 1187857)) (node (lf 62126769446953) (lf 927828389891932190) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990867) (lf 140751649669156) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 8707664920497642422284) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691241495) (lf 1116999922186387510) (lf 9003056039848619868208) (lf 3691241495)) (node (lf 4362592311) (lf 1116992771199516716) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 140751649931332) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 801728704534691860) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 801737501433020464) (lf 11074084997)) (node (lf 1400995) (lf 7379517363785671557136) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 9150512914241415659596) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820872) (lf 1153018270757289992) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3383707) (lf 8781442902787499622436) (lf 9597722763)) (node (lf 7181017131) (lf 900803493190172696) (lf 7181017131) (lf 7181017131)) (node (lf 53331750412361) (lf 950367283447365652) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 6272631652368769122316) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 927848736225869854) (lf 8781442906086034505770) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 9150512888952648220702) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 1062972119015325738) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 8781532961585907662860) (lf 2039929) (lf 2039929))) (node (node (lf 153933305790472) (lf 927851487487967304) (lf 9003074055346641010738) (lf 153933305790472)) (node (lf 175926223028272) (lf 1080976068271767596) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 5460866824533992112136) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 8707601874500905631764) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 104465953980478) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 7822320286348798918672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772246155) (lf 950352988990685192) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063176) (lf 8707800026287440527368) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887797121270128132100) (lf 79169333854224) (lf 7674701308757696561188) (lf 9887797121270128132100)) (node (lf 12819243179) (lf 8265069170114444247064) (lf 12819243179) (lf 12819243179)) (node (lf 101553901283135817486237712) (lf 116011228725310) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 7231871351402665394188) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674566190327676371080) (lf 1008913530189774888) (lf 1153049059365027882) (lf 7674566190327676371080)) (node (lf 101717107957927) (lf 819747495453573160) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023575) (lf 1098994319367241776) (lf 2023575) (lf 2023575)) (node (lf 136904835801273) (lf 1153055654421626892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7969822190145161576584) (lf 1080980471888609364) (lf 1071986466035187820) (lf 7969822190145161576584)) (node (lf 97926681115943859833552900) (lf 1080963973643763766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 720654014831771656) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 1153019371074240532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40134926016521) (lf 3162467) (lf 140751448309840) (lf 40134926016521)) (node (lf 26940786647049) (lf 8855446040869469945872) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 950352989259120652) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 7231763265011608305676) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593089371192508422) (lf 1116982327450206224) (lf 1153049058962374692) (lf 9961593089371192508422)) (node (lf 16040386703) (lf 9150341752166807830558) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556881) (lf 950356289404665892) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 9002776796880513089548) (lf 1990771) (lf 1990771))) (node (node (lf 46730922074117) (lf 131954482479148) (lf 1062950678941237296) (lf 46730922074117)) (node (lf 101717107875993) (lf 8855337967672552390696) (lf 101717107875993) (lf 101717107875993)) (node (lf 614427) (lf 127555697705043) (lf 614427) (lf 614427)) (node (lf 2105581) (lf 1153014972625010702) (lf 2105581) (lf 2105581))) (node (node (lf 1319061) (lf 7822104113566684741648) (lf 8781713136357328388164) (lf 1319061)) (node (lf 6912811079) (lf 1008916274136809536) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 101165808287752) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 9003074038853966594068) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p35357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe342b986648007000c1af92da800738dc06f8e170466000c45b87e51cc21fdc12c82468fef037c70b85f70fee398a730c24101be385c16982c705aa374c7158e5f1bc7030c95d47f781be385c2f992c684b300d401892b11bdd000e7118e3700064b6a12bc66d0d25000e3fb87eb01be385c119835104b2095c2e086170006016c7308de325be0b0496e52df81be385c16392dd85f638aa96dc2410676037c70b816f1bde090419e87030692398a12cc0df1c2e08cc1a8835f1c4609cc12c52d98852158430e8664a5af15942b052d58bfa198a969c06f04dd14b6025852c8ec71d8c2a5876a8f7322e43dc52cf8c024b0a966c8bf11511e663cc80048f3b1e7400246838d06165a964c8a711254a8e3bc80c0a52f080470143f9879612141fc5295878a17d429283dea44b08ec912529188fa165a921c1bf0f571eac3eb4e578b22122a127c23b0c02093a4b8c6070ffb08ec127406b80d615823f7c3cb07f11e6e0378560849308ec02282488df722e43fe43378476092a06fc0df254638dc11d824b0492181c0228e5f25221bea06fc0df1c95094611d929681bf09c496692a31c6e08ec14582a31c46397430980df0c1609440058025008a01346e98e57066e38ac1649294866f08ec305825100164a6c72080491bde01146e9804d00124a8c71b82c50cf6397c16b87ee81bf398c19b80df1c810cde1518e5d0bd20a2c711861304e24b3411d8337066a0d1c6f7804904a2181c3068e5f1cae0f143cd8e2b0cde09642e187ed117222023cdd227009208ec16280c3259e25c206fd29325964b341a882a31cba398c2f4828b1c46184c13892a31c6e08ec71582590fd61e6c3db888f01be09443038e5f05961b3492140dfa54638dc0128045009a374c72b82c901764b2406f529384764a4a968c8b70fd54b3611c8e41046e4b32948c2d71ba51bee72f92a31c6e08ec126824b0492395c30080451cba374c24786cd08da2efc94886fb05fe1bda94cc23b0c16092a94ad29508da4b1a3f7ce571ba6397c247846d25311e863d087ee92e308ec128860d1cae181c72f92a31c6e374c247846d12e24a42967d2a31c6e08ec00480c304a2374c30382d71cbd19de33b86790b2d09b62f1802304da178c011873b03660dea966ce2b259708ec96585c70b920d0400c82c4a59708ec128800900160d042eb82c4a59311b472f877f1cc94a8e9518e4aa58f1e0472f52c58c164b0611d92c0a58708ec12852c1808a094295fc3cb009a18341fa52bd8796013430683f6a57719ec16252b9846a096295bc79b0fd6096295ac23b0c02092a959c8b70fed4ac66e981fd1c054abe1e583f900464ab622c848aa557004c20481930ae6112a954c5650a654a9e3dd92a5914e20aa951c29b0476093472b92a3049601246f780451ba6009400583c5047617242f286010c0e182c72e8e5f1cc611b429283df104e20ac3cd87a10fd621fc3dd92a51c5602ec16880dea54b0b8c17082dd1cc2378c711866d0c22016c11a85c304be1c041a8833f1c814a8e14d92a184760922126c23b009a183412647e9914e1fa294cc9730686392c70b929904a2092c71b82a305161bec72e529f8d0a033c162529d82de4a6e3818340a533392c14d824b0492171c00482c4a52f182c3818341001609424b8c30f0c5625cc12886071cbe0bec36686f7177d1bee711862b061e09ec309897112e6002c01280451ba64a4494a8e2b05f639843648bbf0dee1dfc37d529581764a543cd87eb04b20d4419a833b1c814a563db80dea5270cec19e800b0b920942948cdd3061e378c0b0812314614a3e2b185b8a51b08dc02d825aa50f1f14942c8bf0fb1297652e9287250a133425b8a7494bb4a349428a6309762972946d28d185212f4617528d89aa1324611528b84824a260f58340a50f136c26784c318794a165338a6d0982296a941c0550c26096a940cb5d0c762ee293fc5470a8a031c06585969c3b1ca43a383bf115a22bc40e47a99c3a2bcc597863916591e9e45888b30f4e1ea441c87d5084a06f629f81bca4fb1d24213927b916249e64518838a4ef167c2b585050b7149d608392709c3b387457f863715f9387631d863d169519a637586678cd217143334e1984f609cc70c4df38b3e15b43ca85ba9bd737ac6f983431c3937ae1a383451bd549ce2cf84e508aa12b2938c1e9042532462d09256885310dc2148560991f323c6488560a4df19f435e523fa47e086c226c1f10045111e2268549088d14b61e5852d0c120fe2936c23b0c1a094233ec67f0cfa165a935c57303b949a60f581ed0045499e2b981dea4cb21cc931c8bb10ad49862288470a4bf404c14d9044a4bb3a8414d8ea6856b08ec11e82b4909b15fc2a0853f0f0e1aac46384930f52213292dc5410f0d49662d0840508aa138c2565257880a12c292ac4050b3e13ac25652538b3e13dc2db525188aa121a927c707068149360df924b8fb222fc3e65249870615d40ef524783ca0834922c78703c31f8443d88c683af07842a681d6819b033416252438cde1a4a920c6110ce21ac291fc1ab03de086a91ec39f24770cd41ac52398152112291bc21d246148d61d2922ea46716642d5523183d20852917c19f041548b626e85aca457166c914c4d30b4d030606080c50b2d489e2ed85c7244b0124128522382de0cfa910c233048d) (ReplayFast.packedGroup 6 0x13645aac07d1bdd2d4e214821f143625545a681b103d2168c5a78323245a137443c887b114a1b4c3558b5507664dca4aad327169d10a65a7938715de255454b81990852159c5ab923310e222fc3ec930288534e1c5779339169e0ea43c78b5b0852154c3f0d2fb03ca4cac99788bf0b32166c4388b5716a616b429784d707c22d42214cb4f270e2bbc1d48429246a3372214d3390f1e2d6c3f08b4d0e6e48d497d876703ca4cac99788bf0b3221c45ab85ad0a3614bc26b842916a14e2e290851b032525564aa93878b464e1c9c4c1b1076648c29c3cb4f264e2d329c2c11300454ce691a92fb169e4ce45ac859f0ada1d942dd873704422d341d28aeea6734ce45a7538389ea12c299cd23525f60e8c99c8aef0fc207945a6932b0e6e22fc3b288710ace48cc5ab533987464e0c97d92350ec618ac10f821d14362a5c9938b4d0e6e1d942b8933916a221c443a807d09b222fc45788bd106e1e1c29e8424a70748d4835538189fa16da9bfc64f26f2178a9bec3fb08494dee1e99074a6f31a543b78782a6ef07bc0115375822249629b9c11b04354dc6410887b10f216aa3f1c8250fc54dbe27f85b8901722bc405536d83764dae43a9369915e1f429acc7350e66178a3f0d31b117a231c45f887b10e21f842d58579245d48d65a7923515de4b661d483bb03ca4cb440c5235a46a2d3c10f821d14364b6454b530d90f221ec41083c0a5b34bec1d183bb1032207441088bf115e21ec45e87d110f2496c0dd933926b148de96c820aa46b2d3c91b8aef261a0ea491a8a9703320eec9b3c819104222fc43d87d910f2082c9b1c5790b554d8645f880706b148de5a792370b4615342b3856d24622d5c5ac839d25c94d7e97185aaa64f0e9c9b052c7a58e22f291bc5a3169e48dc54b9327246206c41c35327a5f60e741dd8819103a22fc45788bd0fa2496c9ac81baa46f2d3c9af85a3034a0e0c91b8b4d073a4d8c50d932710324d9645f88bd26394d8e2d181a5021a49c29afcb4f26be0e749b083b316994d86988931ca6bf168c918907303620e9c5a6535982ee06049ac5331a6621f629aec1e526874d0c105535b8fc24bce97983bca6b32d5c9abc51b0a654d561f0852ea6a703a4274845509114d46227848ca69f14cc0bb81baa69b146c297534b90f621e29a4c18d0a654d1e11685baa68b05bc19d5343a49606ea9a0caef267f0664981533d843e48c299dca1b0a9a15d42b88a9716a201f409b80ef03d2086a05ac1af08121582059c0b3000e02d299cc5670ada15c45ab8b5916a2166499bc4d90b4d4cd60c0852aa66715d40ed5331917e21c2997c5ab10e24cb645f932b8fb222f497a5329813249a2977c57525dd49d60d7927483e307c40808212a64f0efc3c7832316b54be628b92f8901f2094407532590f24bce43d882090af167c11592f28f9f145c0cc818103761f343e788bf11761f6442b820b0af214aa991c5710cae1da2990c871263f22fc45e531d8e620e9c3c3531b8e620ec43c3531984d60df297dd2fb0e422d5a98bc787262322f445f930f90320eea97dd2fb26224c3a98ac18b030a008a988c59926194c3e97d85170e164c3c45d88570a56060454b85750efa4c445ac93138b3e16ea988c517261e22ec42b870b169e4bec2958181152e48cc43c887b104225542d181a5246e0e741dd4955969e2554577530fa5f621cc919930d96b24c2e2cf92f2a5f7145c385930b15de08741108a9725f62d62985cb4f26162a5c1158b5925c348cc43c887b07424b82985cb4f2613066498187d9117e1f34983c18103754c1628b92fb8b324bea981c3a103ca082a97dc18125f54c0621392ff90ae20d645d883490b322bc42c52fd8a2e4bee295926524654be629581bb25ef215c45d87cea5eb496c10552f38ada4b7a978c1a503b54bbe0d481daa5db03e409b523587062d341d2c3a50776206445f87d903ca48d2975c71b0e3e178a4aac1e5074225541c183bb169a208491a92e790f61f824aac57512aa4b9c0ed81a903462d3419d92e9866a414a973c3a1031a2d5c972d23325c721e443d92e190420eea96fc7910b754b763a192db90f221ec45952d987764b4e3ec92c7917e206295dc45f0b2d4a3e2cf928ea56f159429852b187c214c23f5c0850c4f1fac45b87ac8c4b189c3128560a53b08f431392d2a513175c2ed9288a52f22cc730c87b0fa903f605e80fc8fcf08fc3f34e4b8eb60e226f7c0031c82037c70b83431bdd1f9e06182c48df71bec3f340038006392a72fc24102de38ac1a087050efe1d9214ac6e30bf6187c14a86609c57090494e4e238ce231ae05e82c098d31cdc416c5710cba1d9a341c86f1059120696887e484b312042cb4247852209ba119c1cb0721000e34180df1c2e08cc96d835106be388c12c80031cba17b43098277048e4adc3f24003a5b60d8c1b08003048231a463582a91c56398c381929b0eaa17f40b78725072215a496c85309c57037c70b83491bdf37bc0ff8e0284b3037c12c8e169ba711fc2cb468381be385c12086831c560b3494b8dd28d07037c70b8c6918d64a7c3418dd305b2397c33d8779019a165a341c0c303f61a0c1624e378c36178a3fbc409004501be1e2852507b9000e71b80df1c2e000c1398e2304e20d7c12082811cba187c137806d00de004c6348c6b067e172438285610ebe)) (q (ReplayFast.packedGroup 6 0x1c2c3908ba70a2e166499a40b58ae22a9c214896912da0e1c39b88bd174e146c39093c726aa05dc0c881891746166c2d58875115e1f440dd81c1032a066403d8b03145a168c10f80b5269f07c401148bda46606044388875117e22bc45e87d1037607042a0819900f62c0c516821f2829041e1c88106a69309ac3144879807602aa083cba9020e151c2a68879154e10a45d08bad0c7a1ca43a39449115222b40cc88bf115e2c0c45e88750b5a13643c38a2d073a4cf243cc56528ce2e9a125c63928c5041e5538ba9020e4d242148bad12d2519c5d383e7049651a45d586390a3651ac43c887510f622bc45987d1269d51ae2d5922d0b5a166c51684b517460f849aa80e90ef71dec24754698e5214cc0bb94690b5616b42cd84b517461a741f08487091e11540748ba5098e28b2a34c87910ea21ec45788b30fa21d1c0dd81c1033201ec1418b03145a087c8075467975a1ca496e8ba8a8cb0fec9e25349a6922eb2a0ad4230f0e2e4c0d8941487cf146c39183e6a69314bc5d3906b256307fc299c7290a364ac4299870b17464d243a154638e2e1d22a08c181282114be39492dc820f10a45538bad17522e8431e852f020e2e9aa30c20302cd517e0738191040914be5d08bad154e10a42979232a8bb038c011545b8e161d9aa2cc4c71749515e1fe84510d561094a0c849283e3168c0f8545588621582a29c5251abd51462cf84f70b71513e2cf86ab174a13ac2dc544b833a2e4a964c3210da520ae964882aa80f1b4ca038836908721ec421540d8e161d8a9c0c59f270120d61fe9261084220d441f4839a5fe107a3e9c5ab0a5f21e443a887b115e22cc3e8940c88474e7c3a441078a360204a2585410a7a06fc3e987d5114621ec41c88b308461d241e8870b0a5d0406080810700455036040863d2819513628380a503b21574225544b8a3618f4a2487470a7e22c445988a310f620e43ea842303820f440bb8530a893020431e81bf288f4a5c3a35445844a076aa21c4e5090d510635d84aaa69f1d1c3a485410e164d3aa1fc199041550f69b481bea87705dc9ab52df8b3e4b7aa1cc823077150de9d48786a86b1dbc3b685e2a86722bc41b5431a6d60702a17d3d7037d50ae34c942aa85b1a8c182540da81a06faa15c6950bc550a60d28223014a076292bc6bb24ad2ef625b8bbca84f167c3c985baa84b1d1c45493b7917e4eda88bcd53222e4a742b053bf8e6e15d48238cd3277e4922a11c3ad0e621e1aa10c73707061da2a0fd3c7174d4d462cf8227152d1b3e36784930d124d42a0ec3af265d506e3958746a8334f9c41953c38b461e1c3c2839d0d564f0c10c52578b46046c92b45298a2e14a2a0bc5a30ade08942dd54158b460e740868218a8274f641e054118e2e4be2a07c07f027150362a08746a81718e431e8bb6a8130ff42125407915e227aa02c3fd1749500e07c8ba4a80305dc9ffc567278d4ff603980a5145a0c8409b53fb8d562e929fcc4d109ae13145d18ba127ef49645d247a3800a21bc3d153f5833206ea9c4c51b27114fce03d81bea7e31c9c395856103522e4a9f7c1d727db07640d48388a7d715740ec53d18e8e1aac9e888b090bb21ec42e47cb904a1f2a9f4c42901664f8471f47c7a6d21f1a9f3c8bf10894f9618f831d14714f8e21480b31c664f8603d807f15514f7e3b287630aa21cd439985fb0b2e19e42f147d78fae125c412884ea7bb1e4c9b953db89f2123a9ecc1bb27af4da440e53c78a364f1a9aac51b26a94f5628d92b0a7a718f403f83fd098610929e8c6d31143228c45053cf8a9a157c3b253cd8d3a1e0a9bcc5970f064de434e8460a7971cd43228760a79315843b0865708210f9e1f3852ea78f1c8429953c580e6112a9e1c11b174947b636086c723d94b4e1d0819907764b4c98153c1875e49125aed39f0e852d3e22a859688532d3c21493ad16b94efe2178560a77b113c2cb53bb81d24ee622a869d09154b76919871725b94ede45e878686eb06ec94b874286e70dcc2af8374a76b066497c5245a48a082a9d9c18d276306a42b481daa75f18dc36953ad8e520e8c98b53aba6b6082a9d4d2c707794e9e1ce93a58e521e1a9d1c0a524cd4e869348204a73f498c455539d81d2059a9cdc099011a008a9ccc7170e854e5e2d181e9042649d40808143262a0762404c1e510114aa628d92a890130d641cc8809102722ec40953958a2e0f4c2935393807603b2403c8bf100d4b369668806a7234c7c454538f917e21842a1538d8a3606349c4c5690a654e1e3858742a69322b42cd88af26914dce2cf85030ad616da9a4c8750b55208e4128822a6832314425c8a310954cee1ce8786a67320641dc532187fa11443a388a925f722fc42292358d56124a5adc0e916b31a74280848a96af01f40df4b5380fa393a5a8c72b24752d3639583ad0f0e2bbe99085aa952f14242de4a1b8c6e1d1a4aac59f04424e22214c42916b21e4499c47e1830206e23ecc4d70b4d10a621493390fc2159c5ab923310fa20943e58871117e1f642b88b510aea2a5c4aa8b4d169e1e3c5ad84d726822d6c2a38b4f043e286c19183b326751f865a7923525f625545a687370ece2d4c57783a926721e3c5ad81e50fc24cbc28d859916ad4cae28d9348a5e74bcc43c4b538c5610a499c821f043a286c54b8b5316b61bac32b8b510166) (ReplayFast.packedGroup 6 0x4f9c94283fd25f94dfe1e99347830214a297ed47701de0ca40b052af83022a9a955c405088511f65d083d10082181421083f507f60ff423e9283895a2e92923c03d008214c291fc1b300cf019c2b048ad92d225b43c48785073a1cc445681b11725445e0d680229c33159c3a88439269920f6237849327ce20f26aac04b255d31ae6aa9116917f06a49df48bb8c8a4dfa45cc223272d22de10f947a915f001c95548ad8b4648fa453c5732899228e0f2941c9137166497e4895808a49b2448c3af248d223618893e4911716849c148838b3e4d1a440c23518d5091e11e824690f709e470c482584fa4a0a12dc23504b5097e11a825e858308dc16043db878a0f6a1eec3c507b90f7e1e283de8a57145c29545278a2e149a402c8251009160643d85808f4b21ec3d2479f914e1e7a3d8c8a70f61219e45c88668f3b22e43ce4829917220a243fc8b9112119ce45186729083228c42047c991461f22418c8af10611fd645787f490df22bc45648639176218a41fc8bb107d200e45d88028ff722ec3fd4865917e2192408c8bf1021205e40b889a90db205c4454853902e214a417c817105d100e43784028f8321bc3e047b390de1eca2e1c8b70b851e6645b879890d722dc44a4673911a19ca2e1c87f0b8521a644185c290cf22042e1458190da1602432c8690b01218e43585808a87219c2a1483190c6150a3d2c8650a85100e4188402800b1e94002479f8f3e0012a44c729290f07949e054718c26097611a825ca8d700641a054518e0605c41b0833ea6ab15949aa544983d20874a20c1a5042950a63958742a6df167c9b754218aea50829a8c79326a14d162b99428a4af13b492b52ef87064bba95bc24126894a6e28d92b6a52b00dc94a4e23846e388a634c38118d149d62d19274a4e3168c938524f84824a6a720c241249d0fc61e583f087ef0f2c1fb47098a3e1c22066c23f019905d6290817484df08f413745bd8b3e16f22dcc59f0b7116de2cf85b68a6b146c29a45318a3614c2230c3cf08c10fce1e583f287eb0f2c1fa44ad8b4212b2208c3cd08210b1611f82c4895f168425744ab8b4212aa258c5a1096112ce2d084b29c2f037c70b4003800639021a0c24106810cfe120833e8677090419d433d84820cf2911c241244549260d492488433168c10c52318b4648c2109c5a3042508562d18214842f168c10b53e98ad651426f1c23f1bc54a7e11f929ea4a715ac9294e6980464c5454bc1a303b1227e2ba862b04fa0a0c1428447089609342ae8409080e434c85c90932492091a2ddd471175502462dd8090908b167c22a94408ed7167c1168a968b772a9c21485bb175a1dac3ea8a2d00f64f7405987931c124f745d082211606066439494488fab167c11685090f2616f23b5c5bb175a167c5538429175618e43b587d5145a0cc403d832127d238fc8d0856b087e16da3eacbad08522eac31c859f12da08b49a392770b7a158c5d0866709fe2e9c0408e6917460f4c42291fc8ed716ec5d68429175618e4553876b145a0cc403d83210faa02cc3338e388fab167c2b593e3115a22cc457887b113e1f54a2b85b9096a513c3695457844251ac0df53e38e521d1a9edc11124e5211602083f28ed72a9c214822d24ee2e8404085bb0cce2eb45d586391c0a1dac2a485af20f613342608ba3174a49cc9a9810b008202c23b5c42917561dac55345bb8b3e2a9c214856d0b761e549c08df3268e4dcc2db8ba3044228b45d084b509e22c0c03d8ba503320ff422880f9092a211445f92df8f9a06fa3b5c59f0b7212d49b7927709e62e8c5d08ba5010218eca2b45bb975615b42cf8aa70852041c516833100f60c843c885bb27d216dc71f822109d62c0c5d280f91f12018405580090239041e2b6822d25bd02d63b2876327961ccc9bf4091816a041c55380910ed54ee60f49243836220de1d9821b8b46086a3e8c68907a2034c23693db17451dae5538429145a01ec5d487d1106e393c05985710cae1da43b58737172606749218721174d20de5d4878f0fa32a9c2148a2d00f62eac198922d0642137443a8d4b27c645ec7198d49115e15c421787d1037e06540ce85610e6e2e4a048cba9085202445d08081106e2eac3c7906b1c9e052c0ab91d7099612fc5d193b9174951ae0cc8b02a67b168c0d883b326794f1e2d1933c906f020426b863b0b5a21d445788370fa2109445ec53f037d024621489690ae222f432b85070f1e1da42ad87370e6a112c2218091049a09bc86e91dd04ee448a45ec571175251ac45e8ba720d607fc9e3544ba89606eaa42c21f160651fe0cc9306a8d72eac5d4947f174e15c4a3593c710fa1eac9a754838d561e22a40d41f037551fe45e8ba8a8fb101c2b0547b8b4649d4071813b004606ac93840b5975202d4083547981d208129a7c96912da05dc0c88189037606540cc8b030b46087c93a934ea8ef0824a3ac57f092951ce20284ef089551c626293f902222e92430c871117e218428b87310a8551be0098192a8cf2e4c0ce85a7837e4dac2d35243a48648ca9e6d435279a0fd205ad467154e10a405a8ba10102507ca36c1c10fa222bc43a85ab0b5a166c25a84d709b212fc5d18bab145a4eec5d2546988aa122aa33c567174e2a9c45ec8bd0851490e921887ca6bb06649ae541f82ee0604a0f54638ae21e3c32b8760a66b))) (q (q (ReplayFast.packedGroup 6 0x6ec0cc8b030a8214ec0ca845107fe4d3c9188ba7073a16749e1884d0b02231a3f4c3fd08a24bec3e643ff80ee2a9c02b80e107fe4ddc2828ba1175a13cc5d283fd195206643f48b03027e07a41024ca9995206ec3e68729271d4dde0bb8181174e158c9ab86fb8efa4c4a1ffc07700ae4c2a03bc057154e2ea42d68871263e4ddc5538ba90b5a21d49b481bb01c2015c0488aa712d225b403b8073011e026c0a186fb07fd01de5538ba90b5a21c498f805700ee4dde2a08199282a2c0a03bc17701c2015c4b4896d255e2e9c03b8b0324ea07a4a2f8205027e038c93884158356008a03bd2af1752024402b80e1154e10542d68871250a4f9ca5a8ba30b362e9c03b85a68df706540cc8b0303e24ddc109441597522eb49df8aa701c216b443a936900ae105403981430fd206e220ac6fb154e513420a8ba6a96b13ec27480e917422e941fe947701de5276194815ca89b02442cc83d50b5221cc931852b0a521c2c1e8949d17420f4ca268ba2a9671534938544d81d2015c0488329289a05740868b028df7038402b809112d225b437d808f01364dee0a793a08df74dec37d8057012216642d4887324c614ac294870b07a252745d083d3174651e40f4944d160552762b8865d20c7527422446fb954e02441ea838128962e9c5c987cd033a4a1437d9062a77f2eb40bb92af26f74ffc5d3506380ae51e49df47e9832a06649388b028df7078c0f48b030756082a319d2690a624d5ca3c83278c120fd2070c0570122038431983270df51e7e9cf85268df72eb48318e03055a029c83d8ba10c6e2eac3c985bc8c9311542554327864e015c7d2906300e60244070928f174e18cc5d692770b7a2e843c98bab0c6e41ec1548167008603a45d183f326f518ce2b685b8864f015c070928f294506de1d5924481c3015c5d4879f01c206dc5818bad12d225b48318fa5294e19245d340e181c21e7c5d680570122047c13890631c060ab415082a7014e41ec80a9047174218cc01a863724421bec19347bb88a21252070c05717521e7c07081b7160652cc5d3896912da418c7d28649a4ea06440c48023071606c40f841b7954e066432481ba81c352cc5d3879f00ae25a44b6817720c6038458181e924ea517c10280e30716008c0d8817506ba0852070c057154e418c01481b700e62ea402b811f012209c4a5a859b174603a4758816701c20a6c15487bb202a1fa483d54c18bda4882a5ac5a910e24a1402b809103ca0824077832902c952ce5d4879f29632eb4a57d2af294f1664a50c5a910e6498ca5254858b524994295479f8f3e2ea29c1c1ab02e91ffe97f84208fd317b43f492208f3f2a9c02b906307aa2e9c9ff84158c924d3a1eacaa70b3206042d4936b2895095e3d1886881f717fc1fa40d984c20dea02bcaa7043e08b45818ba9033216b443a9369037e2a9c9c18bad045a2ea402b85ad082a2e9c10f8b0300ef066408f896b12ce21c44398875250a4f9c41f9369269e06ec01481790ffe2eac28384f50a022e845d28ba300ee0ff4228859b28ee124c07d879f11261eec06c926108e60f5412b47ff8ffe52ac5d052fd8e1650a23ffc86f296652ec1e887b18e1614d23a2c261056d1056553822d175216642d4887526d2521202bc057154e087c5818199045a0ffe5d48649037d015e1ff94a7045a2ea497e85ad0e1635ec553821f160606641169383175a047c048827110e221d44379369037600a4a5086bf065e45ec19387ff0f621ca43a2938f00ae105404254a18f2e475a97ecaa7043e2c0c0cc822d175219248ea934f037614d41a490d3224b013493643ff954e087c5818199045a2ea432481bf07fe06ea324d36929790ffe03994a7045a2ea49c18bad012225a44b68177295e2e841c594b10e160ffc2cd8ba30e461c740748649175652ec96d85ac8c930cbc34e848b091e115c1f685e32586099c32482b287ff52c43858351154e01cca578ba100ee087c5818199045a2ea49c18bad023e024413885a910e221d4437943329762eac19794b525fa52848c69125064e1ffc3d0947104ba0ffc20f52fd97420f4497e862b297f1d1429e841ea97718dc3a454b180e652bc5d08aa7043e2c0c0cc822d17524e0c5d680910a6a0f44a5885790b362e8c07494bb175652cca5ec8750b5952ee197816101de0824a5cd285296f21c42d654b187a22e840398aa7043e2c0c0cc822d17524e0c5d680910b5221c443a886f286652cc5d594b525fa18aca5852fd865e2e8497e92bf056552d61308090a5fb0cbc074869d25fa058424586f709522e92a59d43310de18dca58c41f0a7a1d1aa57c22d17524e0ca56cbad2957159429954a988a2124aa53c22d17524e0c5d68ba70b3216a443992632946529638b852aa9474abc5d354a188361d22a4fc62b0e9152762ad8766a897024455383812895526e20d91f8a933012c1fa549788aa12b2a4ac3e12915524e0dc9491a5ee14a2a47c26106e5523623c8596a91719742235383843e08b45818ba92706522a9dfcba30b3616a443a9369277d522ea268ba6a9030f449a3547b8bfe0fc2a26caa70b3216a443a936903324abc0dd541f8912062422c8022a83b507c0dc447d87a22e8423e842109160ff49f2c45517494efe2b39481154d4e5e39b8766a70708b45d485ad0ace2a9c10f8b03033221d49b49480a5fb) (ReplayFast.packedGroup 6 0x18409980ad01a60104247527f8d3a015c51684d9154e01f40f48599266e21c443a887d263e50cc9b487cb1af62eb4a658b93274e03bc9d081330c56034c93f84269af702443c786590a4511f65d48057145a02845d084d9154e01f45d5847d1746166c99b887310ea498c437943326d24dfc5d38837175a1ec631b87b0906f159c9ff872102ee4d340dc83d10a7e108233cc03b01da0044056447d97562ea402b8a2d01422e8426c8aa700fa19e45d3847d175a18dc2d6887510de50cc9b487b1884e10941e8853f0a7a06e43a081770f6111f633c8ba700ae2a9c51680a1174201f45d484d91bde08c40f485a312d225b42d6856727fe1c8443a887d02ee07f49a6943326d21f2ca25883708f919e65d58ba900ae28b40508ba109b22a9c03e823103d2168c048896912da166499b887510de50cc9b493fb175a35ec2a286790c56192c3298425286a0ff49f285968cf32a9c5d480a11742015c516807d09b22eac2cc933710ea21bca19936927f62eb46bd854d28ce21f43e58def0cf203bc0308133015a034c020848f0f021dfc3b153fb8c6e109c212853f0a7a06e429287409af725b44b48057145a08c42d181e901422a9c5d0807d175213646f78599266e21f43e59467106e21d49b494b50cf120de0778061026602b40698041091e12242c887810efe4f7a33ccba90b32015c51680a117424cdc438931f046207a4a6740a180ae08c40f48aa7175228b404880a1175a19e432d93fb1746134c2cd85a910e221d49f39369283e2e9c2b28d7b106e112c03981c102ee14ca6bdcaa7175a2e4c1c5819d0e56532c6bd9465271d507e5d493fb1746166c5538057145a134c2d4887324c602845d6818129494e9e0d893a7043520de0d8883729894fee048867901422eb402b8231175225a44b6941f174e4feca1dc5990d3a2a9c02b8a2d098e2e9422a84870b5621cc9319480a7f71664048865b03d22a9c2d4887310ea498c9b4945b00e6532c5c981b1274220de0778836a74316642d4887d0f96015c5168137061e4e8293fc3d1091d19e60508bad00ae08c40f48ba9145a2eac26e85ad10e221d49f3931f10de4da4a688ba30cf22e9c93f862b27c549fe55385650a36168c93f94db0ac2112c39380730e8607049e2c70b287549fe2ae93c5296919e65d48057145a2eac26e85ad10e6498c438931f27ce07a42d1809112d225b4a6c94df0caa1934a1a94c90cf211142a2854d0b2e51cc10d927f09521e5c90a811b27f512a633e84a908c119e64b4896d286a18ac5d48057145a2eac26e8aa7175a16b443a936910de21c498f81e90b46024403982ad0532532c5c981b128e60dec2a887270e72165c3a087970bc619e43858782a9bf2ea402b8a2d1756137455385ad10ea4da4223807329bb06040e054dba98a03bca6754d99746166ca408aa6a9af101425654d19752015c5168bab09ba02845d685ad10ea21bca688ba726aa535638594d38e521d0aa68c0a12961533ea39821aa993168c1fd854f080a165c5d2844f246952c65d48057145a2eac26e94b0a92b2eb4a45c181294d516ea4084468143015c5d48a2d01221974050878f115a2e9c29184d3098e2e8c5d2869d08aa4d1e100848a915b07fc9ff4523954e16641ea85a90ec621cc9319334814315c4048865d154e2ea402b8231145a2eac26e88ad1746166c2d4887110e621d49f3883f26d2522ca3380a1174e1c8463494cb172502860488ba310e24f9c2b8865d10e620fca458def014207a429194cf2992086c07794c529a122b65d48057145a13742b880910cba08c44b4896d292a2e9c2cc83d50b5221c443993e724c6516c0508097115a03bc9a3811b07a22e9422186ab07f61262456c871263e49645d286ab1159534622183d1268d522e02b8a2d012201cca45844b07a20fec2028ba508a249840908494a98b0fec20294c4a99f15c42ae855f08861d9c30487ee8b771c2c2dd541f8cb60f842b2941f088d533622c8488a99706740df400380062a9aa33c091154e0e04a3354c990e24c7ca3940038006385c1a181c0a92b159c1f09495283f4f54050809703fa507aa63c3fd09294d1e4399263268e2a9aa2dc5712916112c1e8855b28b6149aa62c7bb1749530e02083f2a96b06540df547387664f6ea118b928b770f44293405780ae12d42dd93db174651cc93b85bd17421e4c2668baaa22f06cc88b53db8b76015c25a94730b7a1e4c9b7854927d22e845d584c127b62e92a39c22d0b7551362b687950b6d50562b687910b6d4eee08884ae995304440b245bb80ae2ea46548ba309962e8425a8091014e16ec32d84b9174a2a9c22383d128e615945d38ba30b3616ac4399263268d32a602b8ba919522e8425f8ba50b7612d49dd53bf8d7612ba654c0910b760cbc6548bad1752015c25a80a70cb6111c1f08ba727431a7437b86a3246621c4394931f0f0949969328526a6ef1de42cb52fb81d24d4c10283e524d116ee5d485bb00ad32a65d48057096a024497d8bab0cb20cbc3c786fd0d3a2e8c26584b9174232a45d2524ba49608229a7c0e927414bee26b84c517422e9405385710cba51ca654c0a70ae251ca41cc3d30a5211bc3f4c84110b50ffe9a0878881c314a493188730b5101de2ce83d3107214a202bc057154e038403b850517424ddc27f8ba30a122eac2798ba50fd2)) (q (ReplayFast.packedGroup 6 0x1e9c9f1447da6d211f2a4ac11924e1515e05f80ec8fff13f42788ba3174a0f4c1fe87ff0a4d507628193a78ad616e297fc1e9256306c46bdc3b304291e8e0d892708b7750cc21241bd884e109429281bc8a47012c10240f7a8e60852050c5710aba157c22485bb0ecd000e55387a31742015c516807d0a46000c25a80a1175213c41108ba516060ff407c8199287a11f2050c003096a16b40508bad00ae1ca407b8ba7154e1e8c5d08a2d00fa000c25a887510de50cc9b481c102ee20ee254874281ef2a9c3d18ba100ae28b403e8523000612d407b8ba909fa13c41108ba3174a2c0c1e983fd01f20664210943308f903de05080f717590286a708523000612d46bd8ba909fa02842ce8ba28b6305dc0e044a98e1614d41e888bc81ef2a9ca7180028143148c04886590a2e2a9c3d18ba101ee000c25a8057145a16c4278822101422e94581872707fa03e40cc84a89003164424647a38a46000c25a8057154e140c27684f9175208c45d28ba303d211442cd85a910e221d49f3931f26d220045d687a3174e52ac0bb81bb0a7e067424a8b9301de4e9a3d1c8010f462eb2400c5230006140ca6647a38a46000c2818ba929c62a9a07bc523000612d402b8a2d154e16d45d482310b5a168c0f4887110ea4c7c9b480f7174e1e3c5d687a3174201f4a658b93274e20040bb946c9003146c3ba877d0b2e14d425084770a191e8e291878f175a000c2da80f7174e2ea42b292b0864b010405640f7800616d45d484b5154e148c3c7949481e704cc09c80f701e60c943d188008a47148c11092ff174e2a9c41d8bad283a2e8c00185230b6212d402b8a2d160606640f294af174a13ac5d0807d28ae1f3494283af041552be0cc845101f208243ee87df10de4da442581bb092a05dc29e938726ad4bfe2918221283a2e8c2ce8aa710762eb40018523175612d402b8a2d16060664a578ba509d62e8403e83d30c6e1c5c97f54af9746167428b845101f20794104940d90c61f6a41dc523044220ea97cc65d0ca60fd242cd36910b2512ca06852a8143024455392f90ed20674050483ba9c22a9c5818199283a2e8c291859d295e2e841e9883b0e4e1cdc5c981b783ca06da41dcaa700ae28b403e8b030332000c2d885b5096a4be4315842710761eaca2b54afa83a2e8c2ce8aa70332000c29185b10b6a2eac25a8057145a0244275865d174a4be422880f90e6e2e4c1d886ab295d50760018523175612d402b8a2d154e13dc2728ba1174a01f41fe941d175a18dca64541d8a460884001852309ee2e842728ba507fa2a9c02b8a2d00fa16c425a8b03033203e423e9369283953262128833250a4f9ca648221160553260cc80f928ed52be10784972947212c3ef52f9954e1d84385818125f14df6a1a85968a47015c00185230a262a9c5168ba100fa528c5d6851508aa08c40f48ba9096a16b4438887310ea4c7c931943326d24cd441b811b174e0f549be85490a9a12cc10d86a3073a1e229bec5a3295e508c5c9873703621d9c2b0862b26f952be2a994ce8a472a9c5d48003096a537ca6d8ba9000612d42918bad0e5216b443a886f295e53245d354a39752000c25a8aa70b5a21d49b48871263e015c11881e90236528aa72d3d526aa05dc3859492a9c712d4a454523800612d4048865d0a461d8c1ea94e1915a2e9a291c003096a1c842918ba6a9bf15c42b28bad29162e9aa6dd4cd0f2d536693194d18e2e149aa66c003175212d455385ad10e6498c438931f294b024499a8c6927b5528ea6593a71725524e0dd88458a821d0a2bec3d10c561122001c0030afa1e4c9c78ba7108a2e8c2ce93dd17420f4c02b8aa7145a01f41108b030332528ca494845800608844225465808200ec2474845800615f43c9938f174e145c2db8549154e015c51693dd174201f4a0a8bad16060664394884528ad511e98f8832a5ef4bdc0e04e6588ae178a3bdc3b301b115f65d5877b00ae28b40018aa7282a2eb4394857d174201f431b944728ad15f60019415175a015c5168ba309aa399439485b3154e088458181990afa51945d394a500e6515c73088b329931d0c38594b583fe4d5aa52c199089618ac3a388b31cc206ec0bb94818efa4d5aa33c0c101d94a5e98f931a9ccb015c5168aa70b6e15ac5d0807d1cc91dee0018bab154e50545d68057145a1dec5d0807d0c6e4f8c94b94568ef7000c1108b030ad6494ca328ba727aa4d541f081fd0ef55196a0a945b975a507e3948aa7033250129fbc0ef01f24fdaa02c71703020dd29c7c5630b6d39965d18ba10b6e39942b18ba707a6530c8fd48458f9a4e3c4229404a7cb1ca43c2457d87f610145d284bd08a203e424a8849109e20c43f1857d04114e86a65929728354dfe01e80aca5ff109c93fd2ff0a4d1be607294cc895320c423ec7dd109251da050c3811725000e02b8a2d154e2ea411885a303d202845d0807d09b211f493f8ba30b364cdc438887510fa4c7ca1993690f964dfc5d380030a3620dc5d694cb17264e9c0778061026e02b41878009007a010429a87770efa1e042cb84a90df14dfe02b8a2d0b364cdc43a936928661364553807d07a622f645e8420a4ff11f45d48057145a02845d084d904621a7493f8ba7115a2eb42d68057145a2e8426c8aa700fa07a4438887510fa4c7c9b487cb0006532c5c993a701de) (q (ReplayFast.packedGroup 6 0x15cc0ec855d0896195c9f740a189a616642d4887127ce4a140508c6b89da2e9422880f926c21252050c4d30b3216a443893e7049621cc0018573088a02841e894d9175922fe07c9282913f2e9c001821d10c34cd458140a1800615cc2cc86570142112c2d4840528b1092e2029403298903de1e88448814321cc93180030ae6195c050844b07060fec5c9819f10c1015e5d580030ae62ea45d3859900ae28b426e933b01ee2eb42d487a710e221d4942886f113e0764054824b0851227e00181a9034a2e4c58181198756079491740f797522eac02b8a2d09ba000c4b4896d01ee046404f80a9012a49a421483310642227c58181a5042622fc2888115262a03b410248bf800631ac0e6917a913f2eac02b8a2d09ba000c7e78cd5117e2e4a08ccba901ee2eac02b8a2d09ba000c2b9896912da49245c98fcf160607a40d2821324ce07641c2818b2542227c288811502324c527e7cbab09ba16642d4857da52e21c207bcbab00ae28b426e80030ae625a44b680f71606168c0f481a5042615f4030809f015210a419883211f9e10d4217916f039a4c540728459091a1dfc3c0877927bd45be977820501ca008c29081750ac21ccc19e4fcf800625a44b68d5318d64c54072845926ee122a635c00325de3f3c5c992a1066a42e48b78349067a1c6c8cc457d8006015c07b8b03034a07a410980ef175628b426e857324ce07641c28177031610a49508321113e138c5d286ab0b3216a4438887310ee4f9c93188a1093214a436983fb0af9227e5d58a2d0006499c1c2842906420cc4924857312d237bc85c889f04ea46543a78c6a81ef2eac51684dd0b3216a4438887d250a4f9c3e580f69cd3069c734533b80060874581933b174d4d8629f81e504114cee5d493358b32228a97dc3d129a122e6223844b07ca0fec2a7840924d24ef424a483b8efa1d9a07bcbab145a137400193f710764abc5d284e301ee22e2957c6ab0932125c29f8aa78afe082245cca2d1756000c2b988b90896197421483310642466a45cca2d1756000c2b9883b089619743ad842906620c848bd483b87f610145d286ab09311ffe202851081ef02a49fe84288143028493540579756000c2b985990452029402b80f7175a16a443888070f4e07649a2819503522c0c5c987d787562d423d3c177294d14ce0d288b881ef2eac02b85990b5221c498f80030452029492493da812319d43504057800608a44b4896d098a4fe42688ba51746042c082931525f5000e0018057145a2a9c07b809126164f743c98bad17424c4c2de807d0ac612d427e8ba71746167438b87fe81232ea402b8a2d0f4e02442b28ba109b22a9c03e85ad10ea4da42d88057145a2a9c5d487a7012215945d084d90fae2eb403e85ad10ea4da4a19886f0e5220ea048c7d7175a1e9c5538ba901ee024429981e303d22c0c0cc87292781024602b8a2d012212d426c84d3098e2e845d18ba50cb60f849554533954e1f5c5d687a700ae28b45d48533174201f439485ad28da21d40bb886f28664da441d48598a36165c2988205008e11fca334533954e1f5c5d687a71752000c39485330b5a05dc4388875263e4da40dd819503322c0c99d82148faf1e9c55380f701221e3c32c93ff0e42159c3b1876102ee0e04a25872717261f340ce83ad066a4d823d3cba9174e015c51680f70f4e12d4269943b17451e9e95785990b5221cc43a92630a561e9c3d8c71717591e9e07b80910f1e196442c40f7975603dc3d8800326162eb43948aa70f4e078c0f48b0303324f023d3c003251e158c553930b175a4cd45d1872926264e9c02b8a2d290205dc3eb8ba100fa1e9a3ebc00300ae28b455384eb289e2e9422887d716064f8c0dd87cd27ce4c7c24b94cd0f154f8e0ca853f042a124c1ce93c3909623143c547d7833203e43eb81baa66b000c9858bad274e015c5168aa727d213945d08ba51af701f431b83fd27c649ec21247b1974e03dc3d881e91606000c985945a8f632eac07b93a70f622e845538057145a01f4001930b175a18dc957930117464cd42a693a11726507c6bd8b02a6030f4c2ce93010a514cd6553800326162eb43d88ba10c6e015c516807d27422e4c39485b9274e507c2728b03174a06c41fe8425288e4f0a3d8c00326162eb49f487291746167495783d58e2e06f65ae852a81ef2eac9d38057145a2a9c5d480f7037a2eb42d6887510de50cc9b483d5174201f43d843d597522a9c07b8bab037a2eb49d385ad10ea21bc9b4856507aa2e8c2cd8871263e000c394853302ee06ec451819527862c0a1eac56529c906f602b8a2d154e4e9c9ff872102ee06f45d0807d297a50cc9b48836837b2a9c048935518d22e8c5c9859b033a4db42d440f7974e52c45d48aa717564e9c2cc85a910e24a1407b81e303d2536c58140f7954e015c51681bd0ae22e8403e854d17522eac9d385990b5221d49b48871263e000c95781b9033203dc58141bd9752015c5168aa717564e9c2cc85a910ea4da4a19886f10e6498ca528ba100fa4fec5d6933507aa4abc0de54db875e50fa0dec52b037206f40ce862b272e2e4aa52cbab17524e9c2cc85a910e24c7c43992632962529455354cf808e0fd2a66c0ef073a085aa64cba5080a1154a57c6bb09554e9e25a800300ae28b426e84db17524e9c5d054ab89264d043c247a78c6e) (ReplayFast.packedGroup 6 0x3e4106413387fa52a2079c5750cb20e143b440578266015c5d08ba9174e166400180f302ee25ac5d68e6317463e2c295926310e616a425a84d9097e28b44b38ba49f171c5c5d34e638b32132c1e980e09c8f042c011496b82ee2e845d3859912d61c2c38f852b24c621cc2d484bf09962e945d1869d1cbe355602583f692d7000c2ba878f12d225b40c2818b016a0e140e6838308524a845c9833b066a391c867807f04fe28b4196917692cf11540c580e926a6122c34d83f6917f03a49a984550f630fdc302848a816b1e3c05a442784360f660898117004503ce02b8ba117522e9c2cc80f31746132c1e985a910e6498c29387b1174e015c5d080f317462ea42cc84cb0b5221c498f84271cc503ce099805717422ea434e80f3096a136425f8a2d174a1154074848a81e704cc34e84270d7e015c5d08ba9174e166400185a910e221cc43a931f24c621bca198f8b0a4e14ac1e883d91cbe2e941fe8e63175a35540eb8073117e109431e8429013a024c5168ba50b3216a443e87cb12d625a44b3896d24d20814069817d01e53e2e5d48ba70b3216a4438931f084e1ec4731c00325de4f6a635c4e708aa4efa45fc05717422e9c00180a3085218f445f442782661afc02b8ba117522e9c2cc896b12ce48cc438887310ea21f494293e7263e498c43794330f9631ac51684d9084e2eb473183d107b20f4c5d1869d1cbe2e949e983fd0e2e14ac7c58b0301f205f4a3b84950a82113c3a0848d0836034c0794f8b843a000a731cba71752166402b8ba1026648cc438931f10e6498c43a943318d628b426c842729a22eb2213c0030aea1e3c731842707a20f4c5d1869d1cbe2e941fe842500e601fc2148659070a03dc2af87689cbf139c92844278f1e109c72f807f0cb210a2731c78f0c56397e00194211726087498d8b029aab000c3a487430c7a1cac214837f172531ae114800291171aec44548618a7e0ff41048ba501de525a099cba9174e015c5d08bab026621845d648bf800625a44b6807301320234213926907a651e45d148618b321f6443a886f0e2e52ea3e8c3850d9f028c0eb4133a6762ea402b8ba117562e9c3e886cf145a2eac2cc87d910e24c7c001886100062eac2cc87d910e6498c0bb852907a62e8c295870b07a221dc450887d0f9621d4a198871263e4f9c942857509ae25a44b68423174a11540998429070a4c6c5c981a924921cdc0498767262a0a6407283791cbe1232367c1770d9d22be0d281f124ea4c52367cba70b321f6443992630a520f4c5d183d110ee228443893e709ae000c9a980e9174a0ff435586cf093218ec0778429014652723e8cbab174e16643ec8871263e4a1400187d110c32c0ca3994488fa3000c977811917251e9e24c81270da5194e32985e2884703e495743218e562e4a099c07f0265070e1e991f8826718ec1908427084a04dc36983d307f60ff407786a317462e9422a84b281ef15d41c281dc818b18343f740a18e564b7202bc05717522e9c2cc800312d225b40508073013e02940548095145a03140998bad038605dc98a87170a56498c43980f70d3a13e407292ac838725a44b69269000608140e180ed017e22bc43041c392d225b49348205175a000c2b980e50046068c0ba81db07120d74a2487a6826725a44b68003013e025493480a50cae1e3c09981c3039a4c5421187632646168c938871f0aa21cd4065937c8267195c001878f28422e4c4b6896924d2081419a813301da006405f833b0fa222be0d292708fa32e4c1d6824b876a4152099c6570f1e5084934869d09f203943798023034605d435c86b5067a4bac3829462818b25a44b68003013e025493480a5145a01cc2cc821d03a22c0c2118bad0f4e2e8c26985a910e221cc43e928527ce498c3e5824b18d6031438b852723aa3c9c3e8878123a5031651680d301da04cc06280bf117d1e9e5818a2d0d3a13e49fb87a7098e53223d3c5990b5221cc43e92630f9604cc06992fb091d108e5818a2d000625a44b686570f1e50843b1932317261c6c38f85510aae1cd4a1a85970bc60ec422d845f174a047407c83b51f1503de9148ba281432e9c2cc800312d225b4211865b014205dc4578ba301ee1e9c25a916f0ae60e143c793231173157c0ef47a792da25a400184230cb62e9c05088af174615cc7e7844b175a10145d284b90f4d03de00185730b3208741148b03145a134c2d4887110e64f9c931824b01ee14a2457c69d09f222ba050c0030ae622e40ec88a70aba0694516844b160613e40508ba29173000c2b9859912d225b410e8229160628b40508ba309f24fdc22584470aaa101420383e3174a50d426385a91172227e42588768a5b06940ef442380062e9c2cc8429113e108c6aa817703164a8429684b51cc645bea508bac9cc712d400181770ae616644b4896d0cae398c22483d101c143d629f84949cc7062c2ad854f0aaa10242039463262a49a438f92eb286a4aea296c177000615cc5d385991f9e2eb438b852b24c622aca4f8ba3000615cc2258447080a14b45d284b91cc643d4141920a9f9f195c22584470ab614b4a314d55974e166444f84231746000c2b981d9034a2c0c7e78507014228b2211cba7000625a44b6869d09f245bc0bb88af0c56195c5d68717084614aa457c185088e22bc1f18d5501ca4c528b7c4f91f9f))))) (q (q (q (ReplayFast.packedGroup 6 0x5466769910305ae4302802c3452009545e8618ed505ae4412a8ad08705a240f2a89d29f0d0254460668596aa1f0b3c7d4508d84fa4232a86c29d2541427e84f950d059e0b3478f550da19a0b44761509fa28e427c16c8eeea36746cca869173058e4332a86c2cb059e42c28d9d14722620b5484f4fd9a3663f641a490c4aa17542c76182c71e05542e16682c921615426777913105a6427aa83c607066d54162b19312aa0715dc2d455018b3616a2a7fc59b09a216a29b5c4d900fa16b49b594caa7ab08f411d82b2916b012402685308137026c159804502cd15f60cf872b076222d42be85aa8dfb13e434e86fca78b21bc9b493c486eb15949aa93d50e1605dc1ba54fd8fbe212c3ee80f907fa20c42bd8494a78b4f14a1454fb90de286a9e2d3c5037553e6462884b24690dd63958374a70b046ca5041afa99a53a491881e9042e06440d79384a9ef141c32d844aa9eb1d0c9c88784a9e7117401154f1896212bc2ae8593043553be2b293d4a9db173c32f444d8086011c2984101a99a040410cd4cd0432085c0d7844ca9d7040c0848022a9d348c4a6681e90a9a06bc10b82050a6202fc0238022a9cf0114a2554e58636412a9cec4fb273922de2e4833c82cb043c0b1816501ce22daa71c0a702c9538626293b6a9bf15342ae8448a9b7029c27d8446a9b30b5485154d18bae1c92a4ec0a72939203ea11880f27f15176073945ca707141c0b3480d83de4e0a1d5c3ab033e1f5c0f2880d25ce0842a66c1ab2461532616982d91fa553163d98888892f114424b549f8fae527c08c4415835e105291ac4cd08a20ff491a54bf821a085a5c9c10d043120165c98746869f20141a754bd89fe16f2a58c07308892d765ae85268faf067c3eb54ad8bae1a82a52c1eb294311842cb549fa5ce2032990d321042111d62ce83d308e9527632d8507088d51be003946ea92f0124a40c60b258551de004801903254ed62cc93b4a8e70ebc9ae534383324d0a21dc04b0fdd10b621d842d0ac1187630e861b0ac151b635e8306a8b35164256545b899a4c02a2cc30109554e7e9cf852aa88f1c5ca23544f8e624ede9db85a8a897181c96154478b3206f29b6d36d245550ee0ce81baa83f05bc0c954058e2e16740de452987a614a2a01c74325b616a2911c70524454ff627885bc916b15e4922480f901e23221bac19d06e9201640288b4a7f713f42de53f9875a2d4298dc3ad0e624c6a83cc56b262539de20d90789bbf39dc6ef812d1ecd499e054837f0352499a5d0cba10b554fde1f4819125354fc60598ddc9cbf1a7472f53b7a76e21c2998d331174d4f8e03d81c0a7bf1a7424353db823649629e0c5710cae110a9dec00901594e9e4178004a6c3046c2595321a946126298dc33503760d6440387cc90f3019443c52e9879e165a5d6c07f026d2eae1e88488974f16642d44ba58e52501232ac8c32635193632686550bc52e8e33a85e297434b6ca14486990d21a0c1ed4aa781f22a9c24b4b038cba1da24b6c0f9041125a60f294da8fd3464c2928fd680af18141fa400380061fa40c6805690c318dc39493208df710442b040578006015c43087e90ade4d5c2b786fa8fd32e9c5d5886100ae4c2c5d68729174616743f4817707a91fa6430805726162eb4001856f0e5216e45d1896912da1c5c5d08b03034a14cc0f487e924e12e862ce851700ae07941d787871182498c431852708a20f4c5d284eb174106de0cf81b68fd30764102803b28ad11d629387e908e94ab62ce92610fd2149a3a0c527273e1d025d5c8610006015c2b793e90b722e8427e84e517562e949858bad24fb18dc39486ab17523e2e4618784975321bc3a34b938f4a22ca516c7311062230a430c0570456000a319d0f504110c8630483f080af000c02b88610ad206349ab871d06424ecc5c9833d25d10c8602b80030ad206349ab870b12da25a495686331f162eb41bf8321172622a498f94228c67000c02b88610ad22ea44b4896d085206349ff853126ae2eb49f783d10e1601cc9239361174218cc31e8a2d09b249f29b0c057000615a4430818d27fe4fbc92393570a62146c5d4896912da4f540528095086a2e8c516926909a652041028da50eee519a319c18d0ad2023431952518d3a1a641fa4f8b8e423e2a430c00300ae15a428d8ba9031a087411493ff0a624d5c5818a2d175a1824385925108524e9c5d084d90b5a21c443a928510de50cc190936117420f440018057031a4ab42b481dd00e6027421083f507f60ff45d284e703ca21829d3c057000606349d352519752015c001818d27fe2eb42b493570e1614c41e88229145a4e9c5d084d90c7a49429d3cba900ae4ffca5653618ab215749f88742a55b000c02b818d25590c86001837f06421d0a99dc1a903bd4bee20284aaa55b000c02b8bab0ad22ea49ff853126ae2eb41e8870b255a2e8426b863724a34944a5e52af834e0762956cba91756015c9ff8bad000615a49ab870b27aa2e8c268859b0b5221d44379283085202a43a1872b17260dfc0d4926aa50718e43a4525190de50cca5f522f8126069c07b5229845202940eb520b831615d47c5838501e61c7c2af85510aae1cd40ef92eb286a024c98a9269257546662288864a32b011c1f9516f8aea0e1407990558abe076a7e7c59309153e2e2ba8385016925ae30483f692cf) (ReplayFast.packedGroup 6 0x30c0678775040a165c28d9476a94b006429094a48da31a3c3684a978b9a175432f93d4830f15a40c38a96abcf383c2b48327265539a62a68e68ab9f0a8c219804e84d3042413495ceabcb3d7c1a28f20abc70b7c16e837aaa3715142a981d8a303546c8c082d5058e458a8c0d1a5059e450289bd13705ae0b248ab5137a31e0b4489b4f81a2f63e042489180abc3068c0ba55df8a8a154c0ed50558a9641529f6c573014a4fb491455dd8b2a0812aedc32d09ea32a2aecd507066e182c3c155d79d3a3a3416a8e92abab090411e8378aba7154428f834106f14fae2a493eaaba3479c7f48525239d573e2048070ab9b112c22285ff0fdd572e030803b015d57262b981d903b602a41c44a7389aa134425d8a72a7a323044098398a4ff145c2ce8862883f1ca49e8408ba4fe107a044c0890002022aae3c6bb25f5571698f95a2ab871ca4ae0c6ab0f1656fe9a084968f3f167431b83d30f3e1d22a7ace0f265653d419349358352028c1bf81de926724cc49a8022812b069c04a81d896bb16741e9871716b956f63be932aa6f715bc2dc8099011a4deaa68c5c729a1535e08884ef29ad56ee39486ab295556e618c83b8ab6f15ac27585b8ab6b0604a0255b38a9216e204dc32d04c2026aa71c50729c556c618b83b8aad34c7c9d2526d89e616e42a4854d095a164c10945298b3a14a204dc65b014e141ca4e82b3013649b262ecc5d2ad1517e114945e915f087c4574c2f984630baa9ac4c52a69072601e81c8a90b1664a42552f8a9254ba201c3c7080521e61498878aa1b00fca8640e18b320382ad7c5630a615506115954087cf15941f35275843e49d2ad1c3a3274920561cc881510264b9c46095a2a6b74d6c10654f3896212bc20694f2a5af146c96b55ad845a49da978c21d25e120f6228883ca97f1144a9c4db1843e07a4a5f4d719ae2345c1a28db0ab570f2c1e780e90a021222ad4c5672699510e1e583cf2885569e2b1934cab4b0f3c1e684f3022212b2282c3cb079a174c2e5856b0a0a110c22280a70cc1566627d9598aa430f2c1e780e90919425639493b69c730a743fe427f86ca09fa712d52113c9382e2cc93b690f7141cacc427f9c1638e443d909504fe3892ad1c1e525eb0ebc97a55a1ab3e453c16a9132ab3f0b1c167917ea47315cc1e583cd0cb648e24b3c3af12cd567627393de939312d49e093df137f272425c84cb137d27264e484bf13794f7e1e583cf27bd383e2b48e0eab370f3c28e81e90b2d56661e583cd014a15cc222559787960f3c34e848ca2333c1479582cb1de138e67058e39217609d488c53c187960f349e05585853e5612acac1e504154cc62ba851d079a1cdc0d4856084174cc410555939f3e0d147cb52cda59a1f5aac8c9a707a626baac7c10508ba12b2955c4f3045a16f2693c4ed2555194e3258652946f16842cf8a371a4e2f142618bb49a4f131c26c8bb0946f16842cf8a37146612fc51743f9808e18141fc46b9899e2ffa35ac6b90d6a178a689c26106f1209611a882499ef167c636c75b0f2d317662d86ed1a5a348413a8c7098b7317467b8d1304fa316a62ecd2718ba09dc6364d2784ea0a0c6934879829a21e2ac6c23f058a1764011558b846233d2ac4c59b1145561e6648cd5058e3342ac2c601008a1ff2ac1c5590a8e08040ed4d91a61a48ca69fccc919d60b5466a4c999a1a323e2aa85570ab2151c6c88c8e990334fc64082cf193134fe16682d91a7d33ee63e8cfb05a2345a6c2cd45059a32826a5cd4b05ae3612ac0c2d91b6955fe0f2943eaafb12fc2d655798c0255e2abdc1ff03b955e6152956b807e1ff214cc2992ad5364616c8d90aaef11b45d755758dc60cc2ab9d56d19c155c62c385850d6a1a1aab7c61f04dd328e07c8ca2aadb0eb41d185a3075e2c4aab5c61f00ca09baab4d5691a4a319413a8d00aad355a4139827918b555a662e827f19ed559e2489240aacb00f4057556380a602120dbc731036d55862d1955f874655761d78af0aaa30154aa8555b85ca0de2aacc05504b919c63f292d125710b0633882c0aaaf1b243088640aaab016caa8555380b6096aaa8c61704b5553e05f811caa9b21c45d3554b8a7a1e1aaa4c25b2a8f1904aa2c86d0fe5550e030811caa8315bc98943578aea1da21aac3570a820d52a9fc5710aea02c2953c03307b64a9c06d553d80564882a9dc56f045e4dbaa5cc0f9098e52e4106553987fa12fc24a51af9fc6434c1a191ae985f30bc61484bf187954de86b83432361308e2688c22aa6b12ec2608c269847131426b8c22985f12e42658c2eaa67159c390934c8d6f1adc20584aa8d371154273869b07d6121a21cc4390bfe01041fb50638ae2418aa98c22b283954be2ae843103b154b62fd86030ec154ae25f85a8aa53131435595290f0a14f42d4889f092554a6463934b0b51549e35592350e624f0aa7ac5690132063c0ec545f831a15a429893570c12517c102947901c60fd40528e6903b1502e02085ff08720fd2846c67b0c0e1a82710c72929e9383e0c685309c17383c140827b050a382a707ce0f050609dc7104e0fa11a383a940c42928164a045e95525807a02c282bd00d204a09dc82b5523827a054c256552193d218dc4e141c9839202aa01cc035007200c474c47cb8f9621f2a8fc4e50b6d547634087e6aa3742b488182cb2181)) (q (ReplayFast.packedGroup 6 0xaa433356858782208c42f49f993f2132426d8ace93f327e426089fc8947128c2b04ba98a822ea2b40c71720d159661d083baa97307941d094b88f7712e43dd47d78e564e62047c08f0fae15bcaa095bd275a5a043eb808f0ade08aca138c190e520ebcb2c962d17f9596693b95b714a659646075683864655fab40c7292cff0ebcb3ec7872c8a230ab3dc6390c6e2daab3bc3d32c1d598e3949662ac1f167429347d7a75a1f5aa3ec73b28f94cae18e8b8c8cab1ca49cc886f0ca91f5e04787d70ae64cac9cac3af27294cae38587172656305a9cad3a52c1e230a3ebcbff011e118c1d79625274a18f446088c316e6498c40587d717ba59dc9ca8c16acf3491c0ee56778ad20634af392472ce159d63be91b4ace718141f8567183520dfc0ee566f845206349f6566d8ae608a40c693f7012a592670783cb2c9159ae18883b8acd3101427795ccaccf568cb32d2c72b7149ae0d480a906fe49aab31d3992ca3571445446cf86fe1b3ab24d26928bd47ee1da8537a3723fc41a190e8811f023c8fd8536ac8b21bc9cc54b58ac652d28fdd3ad23f521161d081e5077648dc422881ca3f74d148fd8ac324ab03e4b2851fba68a591456285170b3a47ec55f872903ca0ebc44893a501de230492a844f10c559169a2856323f6591455f51fba68a47ecb168ac8a3f7118c9ee879309e22afc9c784cf158a0f4c8fd91952c923d3229bd3ad0a6d598618c86d0a72b16749ca565f84c20acab2ed3112b4514de047934508c627dcad6822d0faa2afc5648637099a5974561964109e614dc562565d8faa2b24ad68abf099a2182b2dc56b09d616dab2cc4d501f25702b2bc68508c1595619183c0a4c312f4930484590de211229bc3d30a6d59061169640aca712f424a56518e522242b27c56326ad1fde1e687f6ac9b133c09c564b8f8a04dab24c0d7000558762b1844d2c39591e4548a1aac8b56dc275938f247f1df4a5a41c9a47e0722b21c2a9072151ee3dc87aea81b20741df507b8f9204da239c4d501ae1a3c2395075a50e04d229bd07528f641ea104c45101f212f4a5182090a6e5032b20c4f3251d58fe228927e881b209402a87ea80e301c401142658e464d5a085c72b10322074403886f26d20d64a1483470375023e9d69345158d01c688b8265011e042c2068070ac33445cb0c563d8c4a09bab1dc5d30bba1cf4af5546d847a51b2b1cc5cd0baa197ab1bc5cb0ba6197a22ec3cf08ba4c52b1ac103262958ce03f84cf0c7a4c02b18c5cd0baa1982b17c343236d036606c818504c241561bd83730e720d0206cc1a920aa03629c1c0a527052a7e54f807f13fd58b631b9624818b0134062562b8c725892b14c07d1c11589e31e96258e520ebca1247c78f8e04da21fc43f0ccd588e024944a8d931a3c364562182de0d02b0fc76f058958762b19357064e56bab0dc68f0636035c787561988124b5aa56c5c92959585e94f8596ac1719ec1625391a722286a07dc43301f558260248192812f102404b8448ac0b03e424a51df80c202aa0d6c37306f606b41a046c9a2fe476436491deabd3182402387eeab8f06644b65537aa6e3f921b8c37106de15822a3c5470b2d56d630186050a6953a625c9500821304241834e47818603b2082c1051c8d535630587fca78f4aa4b0253bb8fba4da49f953458e52521a8a2c4f50d764eea862c5a1080a4b5a84ac0c906152e86130830496bb0ebc9d24b5189da571a080d60b020226d460e89b716a205dc0c688af1832582452b4b518b36512484a84cb09a630049a28a568b4f22bc9a24101ac1626d460e89b71592166c5d08c01099616a443888070b4e2f7c0ce936b14ae087c5ae81771cc630640c88b5102012d76b058ac9183a2e8460085a717be4dac52b821f0b36132c2d4819d0e5621c440389b7136a2d7460c94e916a30e745a845a78b36300426585a910ea4da48a28a5700fa16c4600859b0996451452b807d218a30642d4887526d250cc43785a7095221128a2c1b1212a4f1a862c59b099616a443a943307a6108429f85a69743582c60e8ac9136e26d42d1873f29aa2f7c3958ba102ee584c52b821f24ea0e2cada8c192bde038c1f38003244a4adc19a8f17236a4314af482cd22892e86395859b2b6a3064954870b17415356b058c1d15925354a088c1927ee062497f960b03d2087c0d88c1d0b3626dc4da8a5709a6425421354d58b3616aca088875183221bca6a5095873a4252b0ac19d101d584e0ce936cac2316ac43a886f26d2524ab07c86f29a51ffe22487ff088d583624f8510ac1730742cd88a3164953562b294d526ad582626994a6a4cb132c1e992650b51581e25784b3080a1452b02d2bf0a69298e2658a62ac071d0c5a1870b271958061d793b6a72b1c5c9ca55ff831a579cafed24703b1521e0cc94868f3f1c5c3cf5411ab6a1504a0855fba0be16d48e255f9911a0c5c21454a388a203e410494a3092957de18f8319085157d61d4930f0d1b4c7c34655f3862e0f02af8c1e507424eaaa08c59d282157be0c48191004550de39483a9286d1a361d493a48d171a343458866aaff0e8c926d3a92b4545ee8bd85b5230922961d08199249a55fa421c84311491d062ce83d30e2e1d02addc3fd2b7536b66ad8da70d9236b2a36c5d5047e176ca3655ed858a171c96155eb879a14742b055e983da) (q (ReplayFast.packedGroup 6 0x1b3c0bb873f0da606cc209837f056a24d42b48071275a03a40c58185117e49dc5eb82b8a507529c60c527789ae58e2914c717174e4b6c3a44f8b8e7e17342ef89ad0e4a1c5c12290fc97af529c4d747d981364eb40d986d300e254ec3ec46d380e21404b4c846581d201c215cc3292d2906f6b6988c08367026c038953b275a0ae40d981bd17ba195460b41bd836601c423284fb0136566405281bd05724eb439f939d01d2057c5eb817703161b4c7c543ab87562f7a7c5c0a50e7e0e2445593a3020639a25ebc573014a48a49f793eb2d4906ce232809b00e254ec9d68bd7136206ca5ebc09b08ca02942b981a903b205dc9338071037a0ae49d688ab036702942b981a903b213ecacc80e902be06ccb1a48ab935a25649cf89b488cb0ae49d68bfd08ca19545ea4465a75a06f460082b917fa026c038953b17fe11940bb818b294e22fc42ec4c517f5119607487172a762ffc2cc86cf28f22dac2c992830a4e22ca0dec1bd013601c4052832d27390c7e2c98204837b4eb404d80712a762ffc15c8bfd0b321ca438b81bd02ee5aba15cc09b00e2517c04d8071275a268c4d092ae80e3026c9d68071063e0ae4604856f2d5616e460584f30e523014205c6ab29f63e2a18fc071275a0c7c93b808f17f10ae6038808e8143102c2b04071a75a119403882b917ae0284603407188ca169418f809b275a0ae44d389a5180e589c5b689350d9e15240bb818b030a529c25a84bf00e2301215cc59b0b4a0ae418f446581364eb423288ab17ae1cac966885c9157026c2d2831f0996166c2d48875114f21bc394885da70e4e32232c09b0ad2169418f84132bfd0c7e9d6831f2d8910ee35593c329510cbe0f08210863f4eb423288ab25fa0c7c5eb8655180d0c7e2cd873f013622ac97e831f275a1ca4af496ce863f02942839383065e527418f865b10ba229c1fc843b0dee183417f82b2a70715cc1c493ef03be1574ae6804b08894bf6455809b0ae602949d681a903b205dc97e8c070e52511a97ec8ab0b36026c0528573035207640bb93ad031659a43949405181e12e4b0048ab81364eb445589a52cd922ae9d688ab01364e0c2cd96cf09a216a443a886f2cda4e3497e8986a707026c1f480a5030e500c1979382a807026c39f966e9157026c39f92672cdd11969d6846529b6527c5ea44658e524eb45fc859b01360264af38bfd0e2e4e64a0188ab24c6583c23281e524fd536e9d68bf90b36026cb4b8bfd2d3a5894a6d569da75a1c5c394859b280612e4aed8bfaad2f026c0d496aca73f166438b939f2505589693389350d9e30042b481772daa529c5fe54db96d630045fe96d50e2e16a496d92829173152c45c4cdd8c72506a3ecc4130e7e1e5cb4b446f8a4a11ba04dccdd275a026c9a287d92b5a58b455f47d9a75a5a749a283af274a231c9a58ac729b62b142cc87d92dad536e9d696250c5618dca6d8abeadb31ca4b3e569da75a4d145608729011e166caf4c4d12c01026e66e93ad013603a49a28ac92d560cbc2808b5b075e2b1c0b38163089e11549d280a701de2b0c4628abf109654e204dccdd275a1cfcb4e96cf2d8a0cbc9a28ac12db22afc053949d063e196c283809b02ce57a41fc8ac501ce1bdc38b80030fde183417d9180adb3166c15cc7290996580204dc0a7065e141c0b380e70cb60f9c96182b901360e2ab4ed3ad2d395b5e3698abeac2316640c087172c210abe13082aeadab135c2688bf8ada7204c1cd53b583024ed2b68d5ab136d58e625f8c12856b58e415a56cf8202302ab4ec5a52d565a72b66d3ad183a2dccb6285010d3a03a45ad848f253e000c12682451d8a435c16890a099bb4eb466e56cba68a2b2266ec73f0722000c66e8cdb20d61dd43be877f20d2419cb658fa1040607e4755859705a24a7c81956cb868e0d24829900f2d934a8419b96c7801617241a056c5811e3022ac7ccf50b2d01c6ac78070975307941d0863717515b0e16c904a8f9f1c5c3e756c190425afe9a585acad7b135c2d656bb8c1a0fdab5cc0c32d6f0114af656b5902e1fcab59c1a907690c9e298832726ad53de97185ac97530eec91b8ba9103950963949424a7ab012495048bf89d222fa9c1c0a50cb64f542b980a5063e0cbc9c194f7017e1fda1f4c573031e0fa2b58c569031a53d4b57d4790b262d6ab56c56929e95aae3c985090b795aa61c5906aad4f196c3cb56a58552112ab51c2792aa1538eafb831117191b4e053832927390c7e19794e284d318e418f86d2836706cc13456a180925352445c11111155a7e1fe84b7084157fe0d495fead3b023c60556978e7e199c8418bab8c6e18f45ba485d81465a5a293d34b10ba16a429384b517555a6e33d80ccad330cb40b35697865e059ab4ad4eb02b95a4e344911905a20b5c899569180c2008a3d8c7b109115a3e2419194ad1b13fc9475075a0ea0832afcc5cb0045289e1f58534911b2234afc95f7144d259e0f28966a7af4f5c1e05247866257dc824404f87da491c02743e987d2491c226804f916a013a099c4b702651a361d4872903321a349b1c87126c649123a4c63d0e91517e1f08e0ea55f517c2b4818d1c1e07b40f583ed00464e6c957561987c253bc37c9618a9b70f84a6d51db8cce476aad9c4e52b6619229adc32301f24d6ab45c4e50b715a261508248ac334fdcb0c95eead0f) (ReplayFast.packedGroup 6 0x15b42db4ec98aea1d9201cc0391f763a3401b8ec89f7700bc0198fbaa1ab42cc86a827b21213ede7db834721b557a60f48216abab40747cb85252025572e31286faa9fb2d441888a22a9f71cc41ad54b78d6a1bd28ccc59b233118ce26c8632a94f1264936c53d0f091b4e087926c89370884a0e420f898e1b4ca5b420d841e083429f85410afe4f0c24d43eb90e20faaa02c221246108e60248f9d20820d1c827860b00923e740b68239009a41140228ea7007e37f4012833704e20a8c14590492046106c2f5861300aa096c06ac3c50fda1fc4414879d0f660f6c06a8084a65b002c00492f3858a175c1a04c4b804e179c2368c2b88360f6a293c3a103ca2294a1f86b7250a04c4a5b42ff875250120fec1b303fa529ca7d8527280648cc0db947517b62ff40d4873707060bfa293d4032466149a5f5c1a90e6e53f217fd2590d9e0bfc180837a83fb07f4919932d29f652ec26384d909ba51d46258c2b036e1e3c32b942117d507f6a5d811f29f6131c26c81fd074221c494281e5041a04ac97941fd97f6517c99a81fca9fb0e0caea54bb8b5a529e97a8870a80b4c7c9429404a65f13e432b869d0de54c8e3c7932287d70fac10646d3a7ce4a143694bad863a2eb244fc89f0b594cb6a5381b329f60ebc0f28c15265e4cb42cc8871189a500ca5d54a7a9fa529aac4c4c71f16529e43894a6a9fb4a144b3526d844e49b29e4c13b2b9502562b98094a6f34f2c9e4520b92b24de23d3c4c90f4d45be905916e91771e3c45d54b1898653f241ac4b7106904de18d813683730f849fb94ef0aca1be40bb81890fee52c40dc55038a7a1e3221cc4d901f210e2a7dc2070b4a047c118468788ae1a1aa6dc3e12a652fae2738beaa5eb079498f928525e952eea2f8c30a94f131c2d65475831a4ffa293cc1b28be300a21cc3fd0a4d010621c804107ee18243b3532d87524cb2a23c4c71f15501692d820ea80713642d653bf86220f029cfc6eb0dc2123a9cec6590ed14e5698f8788a70f0ea440c9367263e496a9c1c7350ed14df6010800f03254dd6511807d16f50ade300922484c7098c15b4a27a902289c9615363879e0f2c246534f8a42147c19f47458cb21d1297ec7cd26d24a1443a92fca4ef496417786ce90bb217493b8c0090bb135c42e5347a6964b9c97ec5ab0af250fa974c56726ad4b6e6a785969f174f9c94280f90ca3083c106853f28e906ceafa81b31f1619449c6870b27291946ac486509f1706ccac48f8aa4530664394956926c5194699a8c068c8f19443234f8ba68a2b02723c0451c8d191e32385e292b3147497446b7833257c21f6d5c510e106ceafa81b283e749a42cb41b387da16b491981f3036608a47c5869d0d6e517c4ac4f8b896a123c2458455245207f41f08a4d056b131c5fd41fda5b6294a0d9c3ed0b4a081c1188f8b036616b49198c192d7a13145fe9375181d06ce0d996bd2d9506ce7c583ed0b5a07f40d982b5098a5b2a7c5c2070b4a08c41f685ad246607fc5ad8455056a12fc0fe94ef268a2b1215ad345158507f69a28abe83e70fb42d692330b4a081c07481fd03e608c415a86b729de256652984dd18311ade7c58a4d09ba300215ac0e9096a4f7c15a84d92452239452985a108aa1adc34d851b26f90ad607482b517fa294c2638959181d0ad607484b51c1e53bc23f8a4d098e1ca444882b517f54b6e2638c0ea59b123424784550a254a0e857910505a23b52914c4d9097e29427c5c4d909ae295a5ebc69d09f2121a5d5c62b0d120cac37a43ed87da21c25acc4dd098e2fb25a8c317063a10a25a7c65b08852a9e2d08b4e92b311545a841b388aa138c0d9404f81d6013a45fc64107b622ae41488868da703e436947d986361b42369caa70a7e1262367c45509c64bea319c07d026d139e34e845509ce4d1a293c7df250a212c4389503092911960c094848757131c2cd85a910e24a149f383aa87d715e42d443ab88a20c7e07c8632856b03bc9df41b387c253bc0fe848880e3026c15a93ad00e206cc04c808d01460c7ca9d83ab039a2dcc31e84130e7e5b3400192a10d7e091433390d4875754ec4d889b3269d0c7e1d5809b056a023404c81b300e24eb4232831f07d6028c0bb88ab1756104c39f8667039a023404c88bf000649dc5eb9283262a11643d88159294e2dc418a917c87d7104c280869d16b24f7c247845907ee173498a431f88ca0eac04d82b50146023404c81b300e24eb418f8bab08261cfc33388bf28f2000c950927707d649a44d7922912b50fae7c58958863f0c7c5ac43ab813606349d6809b00e20ad41d580a30e7e0e242b481db03460faa1d5c09b056a028c046809903664eb40d484130e7e5ac4707938d2c92199c5d5824d000625643be824521fd0ad604d80712a764eb415a83ab182e149c32a8bdc8a4f1f649d6809b00e20ad4367953b136226cc074818b030a0ae21f6d31f16b90eae03893ad013654ec15a89b113664aba15ac52702ee0fb415a87d90da606cc038809b275a03a40c5818507562f5ca5389ad0571149e1f682b50da606cc03893ad01d251e42c992cd0a4e527c5ed45278b321c5c29388b329754b369d68bdf0caa30621d5c4b509ae057c07783aa87db0ad4038809b275a061c1f5ce0f271a03a41e583eb07da493c00192af25861e0411f8987066a427a15ac7d90136)))) (q (q (ReplayFast.packedGroup 6 0xdca440c5eb1855170696892b3251a17044405205843a49c2738ce712436106c90254958e521e2aa26c3e1090d0f5639483d4a7b30f6417b94cca7a3069ca4a53aba86216aa33dd29f0cf65442964c63925914e6683786c120e14dd60cf95f0a6e35a1429446678cce0aa415581d6a4f749ec9e9536788b24c529a7d4b104214c8600689a1137226944da95e70f3e26b297dc335162d4b1e0c580e7040949b618b88fca443023c6105199911a000c18ac31516ea0c6c50e431586260c5452b516f941a023c52747b59d4e04846fe4083905e1ed404150eb88364a9a815c1e9127224dc9345025834e019a7d2c347207d031e06381e9023919f6168909c893f19f424f84609f471ca49cc4f9f8ade08bc49a4cd9853e4ad2359c6b325f512061fe84c301f24c82015c02b2ab212049104a7d85360cda53dca7b21e217c48754a7b8bf217cc8fc4a79a7ce4c7c93694a894a708b42dc437783520dda14cc29914a520560f283af102929c61d68a69866a4f44a114a45873e0eea14cc299142721f44118a128533291414c85ab14f1291614c8a790b36291251ad3710779284e1d183ba890b54b43504299946a284c2d2829914d2023c53e88570909297e278944c948b0a645344a35946a291452f4a35995a29f466c8a7b04424fa42b595b714d216e453884b52b461aac46288a12cc228d2522ccad14fa25545228cd914f63d863958de9aca2286a66cccad14fa0884a0e8a5f0532509c9fe8a690a9a29c425b940524e20ff4228839d01de125442588c5274932b62b6879115a308849894a2383324eaa4ffc56f0b711fe6aff88708c372bbcad1438d8f1e45ba14cca35071a29ec5298319053255fc53e44df8362501214cca53053229141d38a35071a137c53d42998ff228d41c68a7b14a60c6430d930b0ada1e44110951f142629c435582988c3727fc51a838d14f6294c18c8a790c36284c1d4819926ce0efa30dc38d14f628d452983a32b72206498f861b0f1123d61d996b08ff30e3453d8a53146a215c1d187f92b7123ce938857503be4ccc0548093262a010408a85130df11fe61d18a791032208498f934b0f121a8c3558a710d9e5af452f44e78746137eb329422871b294c1d1931109be1fe41c68a790746597453e84e714e21e24351932f14be12fca7b44df8f1e137c53e47f994a623cc3c787f891e72b4452983a3146a23d447993ad14fa32b44ff916f144653f4aec82450772437440c8383263e508c5224cad94a60e8c9699073264e284c1d98a4495a3294c1d188f511e61dd43b68777275a29f445d876315a227fc98b83bb264e1c9c2a0881d148a518c9b48381012a06fa568c7750eee28d452993ad14fa23cc3b688f511760e8c8b7942129fa291454fc3b910d34b1ca1147f9a75a29f230dc6ab07665ac4538454b8a824f6226fd3ad14a50e36110822b071a27fa242d2d313fd0e3650992d314a50a661d4939526710a5e25c9501233221c214ac3c510d108e6ada853526ae12142b294ce812b02549ba808100f6297a04aca9f15a101b6233841907b5014614b854b012a4ad411c8051071a0a5426f861f0eaa1d7c14c834920b633bc036429999920a62036c35f00d9137e26f900d06be0e2226fc2950c3e0d241c8838903520d7c66c905b0bfa137c332438d80a2409430d96d50719137e2b9952f0ac10e3695a90071996333481586670bfa514438186610c3a1594392429980da0d7c806429599ae0d7c9a74051a56a32b46558f971f3e3e641af861f00da01443af82951f5108e614b854b012a4ad41c68f971f320a647d4823905290dae36184de853301441b28fa305ba0e4c7cd405185ce3d846558cad0c3e0dac14c956f00da37a416e82e900a21d7c7cd8fab2db60b3c7d2812909221fe21c6c297012a4ad41c6969d2dae187c2fe86610dda0d0c80f44df8922137ab6dc6ef085a199a1b5c54d06d601b2b6bc7552d3b0d0c1a3901ca3bf5a7480f438d852e0e3230dc75b20590e3695a8343200d08e63ad8fae812b0a5c8118095071a0d7c11c903e871b187c300826f000e1ff211cc60104721ff204ac0950eb64142036d29d04de01b42b040959f3a402c8118297012a0d7c1a1903e812b3e7430f826f071a025433285fd0692413a2a5c2970a96157c3a7861b06da477c0ec838c8c370a5c7cc90232daa186c3a786610c0217f4803902b869240aab6ac6ed20590a5e154829720451ae635c8a54ada72ffc2618c10a3eb004400480aea3df0da43a782ad0711477e1b682989c47477c0309449023911060ea844101651fe605e8e2301fe1f043fc5071a3de41c42da91f4ad9f0e8c3c456cd83de084ab65c0612ac95b1610f9270ad6306c408d96af83d2086a9fec79327f94bde97b8528a75707949d554f58ad259b411492af29e95ab61d99448ab8312ecae056a59fd20d0c8da569d9f5e0d0c82e47ffad3a1ffc28a569d8ae215b428a443b897610eaae1c4bb2b855a6619d92b702e207623e5c4d301ae48ac3e58134abf308ecafc87fcabfb15a40c795fcad2f1c0c19e5695845a5412957c229255d59be2f5882507b658e641487ecac6b0a9cb13c1d10155589629f8424a12b4254162560f86463872acac19f2b2907ce0eb81df0316154c2ac81a703e5566e2d1959aac030fb42d651878cce4a041989186abff4f9c98f94a69f77) (ReplayFast.packedGroup 6 0x38e2372d00905a21b92301d62125160812002c0050c060b4416686e5a0321dfc80f4603800a4024123c2d920721dfc81e4005848e1eb437282390c0600143038a7d0f021dfc417ccd90ec5001616880050c1629f4833400585a23ea4062907700e6421400285250c020a6466880d720c6537c2b8829b03b22e0c03d8ad8848f40cc37280c5206a009c11c829b14fa4a842e286010c0e182c3018007206e40e481d8f9b083611b4b378347204240c41af82468f5b08e475887ad0c0e29f481947ad84723ac430386e5018a1e043d68a7d20c11eb611c8eb10dca588c3d6877f1f5d1eb6303800514fa41a20bcc7ad00eb4b444124005878a02ec11b802700e6149414c80d7252a20bc53e81d715b201d40bc80049d6308e43728eb100e633647d2860d0c063d9c14d839127de15cc66882d11f3640ec81b90350a4a11b420d8c2499a3421483b8cd11f52149461280d705313e9653e8f67a0ce0b4481946e58dca1e04758c77d2a293346840841b20ed1b9611c93c70c07180c02492250c0e4a8414d90668c07012416892a1094b0a6c819423999a208e406386e50c0e180c912804d007e12941648f9b206a37ec0968781207614949e38298894b08e466884a50f023ae2252c239018e1b94301803f1b8201347578cd10c0e489474585251ece0a6418b831b02623ac42528c189ecf1c2c3039225278d1b963728ea5058e3a82372c2d305924022301d44b19a112963728eba818f08e4668902f1d4e0b348058607244a08140f595dd1f3a1dfcaec8781258609c49e3904f000e013401f90451bfa149414c834701ae1ed4097903f252a3d9c823833b104e031c252826125a24134aa89022847333447d29587298e56d410181fb0c0619dc350877f25461de43c080ed2416165c11c803b008e414416395d51bee0a6409381311eca128480a46038c0656d666982c7198d180e10195b50c06172495180ed00160d04ade82c7294d56f680e8347201956d67ce82c71f2d531e7d28cd12012080c7cd8781069240ea7d2d4e719a13906350876f018133469ed93d11f4a33446758ce920720b1c80c8203008a3ea4a3380ed290200648428e41296b0d1c82c4cd185aa0b2c8048cd1199e011410180ed28ce0064a408e4120623e6c1a3903a9f4b4f6c9e8902f20960b3c805804501da00641018f9d008a4b04a4085c9209e0d047d254a7a07e503e1a3904ea7b74f6c16b82d1205d4f6e81c82c920954f467538eb505963a929e1c22f00e14e561138bf4a72758945ab410b833a042a9bfc19d27894d3e2a68abaa48b0ea49ca49ff845627fa29cc53b0a72491297ec7e311921f7c42580f90d56529a96ac8c10fb6496c9814651908e1f6c3284b038ae21cdc1c08b02a55f4dfc056803b04092fdeaf793fe826704cc2944bf5821a1e8a5f9c4150ac12fb639b857528424b543b24b698aea2da25f3c19f0e620ec49a74be187fa130c24c4bdfa78612623fcc7f9174d2da61c281de96b34f241024b17834a087455dc10d24e12926992922a8c37166430d499baa8215bcade45338b464bfcb1d4115843a27fc2b78533284e0694938850f27a2045498a821d034a49c408a86d30ade07a40ec9393040904ce42a93e70265194e3b087650ca60e1a4ccc0ad1bdd16c626194c6895316c425448918d461e22189c313281d1f3e30e86628d1b06cc038452797be1f3c58b83a90d1a149c5fb95b5255e4bf455d45278a4e1a3644880ef17ea1a342ad8999149203e45f6927317ce1c9c0478bf710ae521c55d4999845a01c49858bf691231a3439388908f9f1f3cb288bf48f9f1a343938bdf0f9e0e8c3c396bf118d1f3e346855f0f9e2924416c10d2d891f3e26c84d316b22f849ed8be68d1b57c43468b1717be26644cd94b5043a069490288f30f9e2fcc5b48385105a4cca5f9c31d021a2922479c1a5240a0baca2447cf8f9e52d42ba868d162e069410e81e90b4626644cd8cd30ac223cc1028bf3070a076a5f9cb6920821d5494e9049204609dc124900a8f9f52d43468b17034a481408687cf16d21a3458b94b5043a51d45f98575034a4814a2481e90b462f7c4cc899b14920bac18e904f19a6158447982051f3a4fac12493c9069210acaea48f3834a4814416c18b030a0f623e7d4b528ea2fcc3468b17034a08743e78bf51332266c1c2882d26662f840bb88af1cc623cc5f354b597be1f3c5fa94b517e6284e5099232a96b2aec9ff817717be4be61d1854ba62e152c1dd52e1a7fe54cc02587210ace146c3b28761070e17fc32592f9286a4a443c1468d8f9e2fd49708bf3255e2aec5ef868d296a2fda957d475255d4d0e0c09342a5c31f3c5fa92e117bd56d699a8bf2a96b2f7c1d487cf17ea4bf697e93f502ee06049ff8bf28f9f2f7cb288b170f9e1e44afa8bf68f9f594458b8bdf075256d45f987cf275a2fdc39094b4ab6b56d455d966183024d723e7d5b515764c2ca828bf70f9e2fcab28c221261657c65fb93ad17bd56d65ef8857275a2fdaab7c0a30fa20e140c581851cd20ae2a06d369281954be1ce8db0aa5b0e741dc55118bfe1d82a7ec0d71d6939a62ba80e301ce39a4046939b262a068c9994e699cd2077aa67c0e903d222bc10252af97ee149e0d9852700e22922422d2af2cda579a293c52717be21143858717271a2fca293cabb0a4e2f7a615c241047a)) (q (ReplayFast.packedGroup 6 0x404c023825300ca405424180ed144e0302032c253008e332466380871bee0a9c8f780bd200e019443c80af03aa10ac2b0836d2c7902f615387ef1eca0cc402386cb0bce19bc05e888f110a05ec20991f501da118c348417b80b6184c1fa825f0fe6205cab3817b20350fd6309863f0e7e0a9c1a88388817b3d9402d861325a221ac12f80bd2ace406a05ec2ed075a4042043c6cb0bce10740438f65017a0b9c80380c705de406a063c6110c8201d444240bd84fa031a043c07301de02f40298129010d094e2f3811f029a04f40a98df71eca405405e80530d96021e043901b0922490412980fe810f37dc7b2841d010e0ba4803417b8dba407a043c61304fa1904aa2928c80a305ec0438ea1202e014480943938d86185c24880ff0d62094e40b87c280a3402c154866f00a2094c1984169808e374ca334051a0160aa4625901500e6047c09e8f65017a014c0b486bf0db6406c24880ff0f86205c3588617040601420b4c393055205a410187550cce10dc9f741698bfe05a21c9c5ff1d6205a610180e907e9021e0b49045112a3a9a041c24705a20b2c3728087088220ac04181691d4e531c8244169853633641248eb2810700b42f883c50d12402c75090170552312c80a8467083201b441392a510a2094c198811f027a3d94041879906d606d40b4901b05da40441c9900d07223ac41a0875b0e0e1e0a415c82b1c11312e37781530661020e029802d0be2106403681290105289e3ba901e8f3308dc05e80530f3120ae0439065048e0b4434494c719b24f42220c087048e0b441658441105637f46e095851c0920aeabc950d209111063728df70dca021c80b82470596402c1688ea10556053419880870dca405c12382cb2016094e376901e82f720ac6638cc920163a846fb9017054e00ec0a691ef08820cc43f7817b016602bc0329047204905ee32b860720c5021e12382d105961b9404384130836105c129817b105720ac12492a1007e3702415c29b054237f20bdccc71992402c7508df7202a05ec153803b066202cc05793c923de1b7c0ea8065240a0c3451390248d0715a49a6425384a638222f7d46708f638e2129c0870836091c16590412a1a37fa0bdc14d02a6380a043c24705a20b2c372808702f6402c1248ea682f7021c0bd8249048e021c0bd85f1078a0b4433782370d123344950950d1d7201246e08e8b00de209c34192d11112209475182e91d6e1b04308863f0e1e170a0bdc087048e0b443728ea104a6401c0bd82e9203617bc233901502a60cc437fc6f1203d17be2f883db0d8219bc41544a580260d02129c6e504a637dc21ec27d0949094e2f786130dca091c1688ea1010e18ac807814d0fde3d94198803b23de094c6648cc70be219bc10192711f2e1bfc231846701da40548fa86df087a10bc1868561144f0da41da46ff80b602f412983c5046e0a541ed86ff104e4b443cc928d04be05a40b6905706a20cfa3f7c03b029a02fc9e482ef1c461b3c07645ef8dca091c1688ea102f700dc8104087848e0b443728087005a00dc817817b05960a742f7417b8596289c6fe4087848e0b2c37280870c26402404386131bf61b9404386130c223a92043c24705961b946259009189637ec372808718963d94063c2e7200d021e13887ef0be20f1412382d1059608dc37280bd251a3e6c4428887111220a43d983dd07b6118c0638df900a6021c3cc817b1f320a24817cea12043080c7cb4f999d46080c7cc40c784e2091c16586e52016408c063828d023e558c6fe4f9b84e217c432086c11f3640268059023051641027cdcdfb1d4b401c174901a9bf70a6c14490269bf337ec6fc82891bed37ee149829d200d1fbe2f887ed0fde1fca625c271094a091c16586e50bde289c14e82a71c11289e80582a1208117be6fb8dfd053637fa252c613083600b42f8966f104a1a3caa34247a066289c81a84a50dca40243448cd118960a8414d8dfb27b617bc12393d0989740ec2f8841325420cdc0058049007e17243008f9b1bf640dc037882725a24082037c03700dd289e3729125201112963729009144e129451386e52012312c66c903698971b9480493d5254637ec3729009049a40d47cd82491d4a312c41392d12542002c94c8337207617248199021868e40c419f835106be408412ec0550c2609f412e4a278dca402434493db27a20114950868927b64f4410186e520121a249ed93d1008a4a8c6fd8f9b0bde40d495f8a272d7517be37290090d124f6c9e88045205e520481d85ef259e1a0c44493c72065531e30092c0a78f09c414582a3204240dc309841b0d9a1902967c0290dca402434493db27a20114a40903b0bde01bc20d92cf206d4a8e3729009252a0a848195295807e4a82823c6db208d47be03181c70155388e1758e22a0c71b6c21880510ac2094c823d1ef06193e9613b861300b6552271cc1fb0b2d20ae41586908dcb0b3c3728e3920753d9e3bb85969d630aa43aa83909c731df481e46e5859e1a2416c8ea504060d243724e09a01e0b3c8194cd1a532182c9608cd127b60a6c7b34cd1a7a20a6c75547ef905221b41ed868f0c811eb62cf87968dcb543c7cd43f5808e0fd495487ee8c0f0a9c0e68390848f080c7cd4005800a1b941668246800b001411c86072a1a381c1688dfa8c0f001411c86070f5a1dfc70447ad807e) (q (ReplayFast.packedGroup 6 0x21c5844865901203f403e88a50005202698580fd0b4a28ec5048809145621942de879300062ea451c488d8c6e5092432d30b14761cac07e84fd106b225451c466980fa22921edc6ab27c909fe08d8c6a82f701f431b84db143622c445992791cc24e4a099c00304fe0f6c483890902660ea433489f3275a2ad43c894150ada1cdc25a883510ca4f7443584f1076205ea432c3db04fe04cc33489f307522acc19187ee906b4e042728ab30f8e2ab2334c22d020e01c455a43db826607269698002826709fc0998221045a000c5438a090cd22c3c19181c92afe2c420e4ca0900062c3c191859f0f2250542b68737096a0f6c0e48381160645ec3b48b0505562d4a0e4c429066201ec6b18e3f03923f5a3a0c07d086d19a60998221045a2824498892f04fe2a1c35f87930cde01f41fd8b11282a1cdc27e83b1160e10dc58543fba75a000a099c27f25fe03f49858a8716220fec2b18b0b0a2e19a435f87930faa4ff49fd8a270b7a2c24583807d096a11442ce83d32d3e20d4099883301a605dc43281e3040904ce2ce84512c6604cc214930110721a8c5d54669a5fe0fec2b18b0b26162c4407e8413161e19d439480fd0e2e1d047108b070d461aacad98b0887f74bfc9858b110e5203f4a1380031bd22c3a13fc56f000608ac42b92ff01fa509c13f8b11161e1ca46f4427f845603f4209856f284e215c00181a9075225cc334827f07f6076400a800d13024f0c0574669845603f4209928113fe55043348003035215bc0ef8a31011a0cc4446917c87f708ac07e841310ae15bca13928100060ea40d4827f03b20fec9e1888d1c390fee11580fd08264a044ff95410cd2000c4c18bd326f6491a13fc22b01fa104c94089ff2a8219a425a81a90ade167c0bb818d03160734950827f278654ec22083fa84ff10a40018331111a09fc8c343fb979a2f041e980771b3247a41fd83690ac128c611580fd08264a040d4856f2766076c0ef817700e655949e1953b17a62f34a2d8bc092e715bc11581a906fe077c0ed818504c23e7cae981f9012608ac07e84130ade509c4ff84b510ae55042cf85a50eea25642cb844f12e6139422c9315130225f4add897492e7143c22e8981011e25ca517c59708f6519a513c5a5141220249fd8a3890d71cdc1c0886a91bf0e043b448dd8e524e44a4a489d845a01c244ad2972c8d22160ce923a91030c741e04879821e5b12435c56d0f2a4e723f7d2f526711f1e264882a8f8b4c7ca414701864650da24bc0a916d103f607e8497000656dcad6953127d21f1443587c70e021fba3e3d5ad0f8d21ae0018bbf14622eec58383230d560694a24927105d60c0482647c593fe12d43e28bbf146220ac5dd47c593fe12d42d2808f0fde1694435930b0f8921ae415930b178d20ae1d48268901328c40478a3a8f8f16949f48003261656dc3e2856f0b7212d4adb930b00061f1c5888bc70746069435592710f1203bcadf47c7800615bc2dc84b52b6e1ca4ad183a311862314437880b11421f1c58486ab08764b2429f842924ce4fe458047c78e5206944cd927101de57047d18bc28f8b28c451d8a33011e0e8cae18a0901de1e2e0d292048e03000c24b8701283a598c5e54701933603f2317c1a5021a084a24bc00326164eb45dc42698d564bf407c820c81fb03f41348bb7092e1e4c9fd449781fa2ebc07e8497177209a45db8aa9284e158ca088bb2892f03f41348df3176d042e08583be84d3000c07e8269145e5a0c9858bb884d303f41348baf00064dbcb46856d1766598c5dc426981fa000c9858bb904d25a0c517426981fa4c2c5dc85a5011e2c1407e8aa9272a1f1207ec7c727d215ac00185a52b5a56dc2dc84b5261603f419182692afe2f02134c003096a03f419182692afe2f1a134c003096a09a407e440185de0bb4af4426984d22064b2a435b87460efa134c6ab14f103f65188a331476023c39486ab141203f498f95ff0f1603bc1ce95e881fb1ca4454889d0e8e1d0c317862d00061aac1348a090e52114446f88dd27ca52ac46188c50a7e1004405884b092e03bc93895e903620e74515835b06b21c0407e868b0fda096a07ec6ab08a2554c3f687f110ce1f0407e86728f8f507455987c725fe2c3c9a287efa6162f4a3e3c00315664fa45df856b0a4e06749858bd328222f2c9e288c326391f16b0a8b948ef706c439b877a8f371c2c956479981f22f9a23ec0f909860ff40cc847d16ad1c1e45a94808ceb2c3c5888637160919be58793dd1609199e3cd95ca81170f4c25b83fd0115082e269820a887338ac1bc43eb81f210e4a2383ea8c7f159c39080b48c1b00b444045ffa81a2d5a140d11f050244522a1c03d0325110602583f282f710a45a893e102f62aa45d881991f164b7a0bdc17b155a03e47c587c5175905ee0cc817b01f22eec5e1843783024bda1fac1a5043a49c40f48b5903b10ec62b395330e424ffc9e587610bfe518c0c893cc84a70ec4398819d04a50f6e0bb818127fe2c2a1b6caa5033e2a1a129c3351011091e3c086f482f701f43e38b56817b02f425f8bbc817b2ed425c8bae810f0ff42a140838bd6105c36383db115618fa032c6750dae1a82028c06500a23822032c0510106449483040518106091c16882cb0dca01440328eaf24ba0932032d2c10492183492f405180a2331c664900b1d42) (ReplayFast.packedGroup 6 0x27242cc88088b870d9c1eb890511b652ea1ebc3670ce60f2c1e19533116e233448d83a30b32236c5d3944f276e21c4485872f0e5a4c7c34594830f1215c449386ad12261e3c1d991eb07a60f5c48b85c30d3a223c34891f291b719cc26289c9124d22de2d18575034a57ac3939449073a4c5a404c3cb2a66277a29cc3a325aa14e44314745845a4dba283c50727810d9e1d192d30ce60f2c0078021003a005ca9988db128a0d9c4a5923310e221d498f93692846520c92d8933129e22dc49d81bf00e60204496838106561d121b3c3a3001e008400e801706ce202449943678f220f2ca998945036a003c01086a7032606047f883671fd1236e1d18673195a238c464887d2846520c46d88b3132e270c2b8868a91670f2ca999233116616b246dc6732afa104c6568673132e0ecc46d8db1098623e2471c7ab10460f2ca9983a312c625cc47189c1246621c498f942313164bfc10f893f91d656c44b748e38ce60e8c25f88db074612fc2d68871263e496ca11893f0f1e06fc1e5808100fa255c4718659043e39dc84148db995a06d4007801725fe0ecc10f80ad12ea020403e877b11b525ce4b18673195a0e8c0da800f002e21944e1851707fa25944cb897325fe0ecc10f88f9015a130c4bace551ca21e3c2894973995a02043bd895e92cb0674516942292c71eac65683a30ae21a2c4b18809132d258e1e59533074619cc45b893f118e4d2c91985ad098a277a49fd4232906149a45bc57107960f344e486570b5a11244388073263e496c0df477b87021dea459c9c913bd21961e5953313b520c603e88648ce726ac1d18673261d1a9e39b86a68ce720c44d5931f25ea24fc1d195a328461e1c4eb898f0e4e15b433948319356274c4188a1313a120c64d583cb2a6620c2458c4fd27bd229603e8dd090634eb44eb47139fb23f9c1a190da8d4f167c2b695ea8d171cdc339c5a3036257aa316c2610661114e7628ef1059e3caa201c2d921650e5639b8796872719b41c9406f8bd2106c03743598542535202fd3a5118621bc66e851710162314460819d2852506ca7d835910621c4c386862d00be096c3f687f110ce1a2c20184530d4e19cc1ca927e8f4f1e9ca0441238246370244ad4d50ec122367828ec5058e3bc2220d19508820812432c3fd07a61144b4f9419092920d657793a48ff30f2ca994165916e1ff2085c0032a5e05943fc810b162e2fd441a84d129ed20d65558809172d042e043810b162e2ac23fcc08710561fe44bc94cf1562042e404810a9057566c3bc95208ff307a4a3c81770a96168c3fc8907105607c4a3b8459032a154c2af81b10b2e2a943ba880f25c22ad2415c7f9120e07a4a3c92752bde2abc2cc882b03621054552804b289e4d4c2628aac905749c443c80ef0a022ab23fcc1e928f20694a679205031a21e4077897712ea140626286ab0ff10596043816524ea000c2808bcf12fa25fca6783a3156659744048bd3173a284c0d88bcb03e22fda280c1e928f21404074869d091e012c5ad84592b56000c55d81b1034a10544b18907074620220b2c1651056021c39883ad2846230c4058865162e20d2432c7cd111a219458b8aaa911b2c5c55648658b36508c463934b097216a23e6d4231186202c1d687cc905720ac0b24835910a2ac21d8c78f076120aea1188c310161cc443c8195247a000a404d4231186202c3e6c731110905960438bf5173625944b18527172e1f345cc84f5065a05923e6c4b91b62000c380c39d29ed089e3c086f282172fd45cd40fdacba000a043c087021604649a88227261603f45e98b172c2a2aca07ec0fd0267089c9a7936e81fb089c98580fd0da64d440018701074e04ca380cdb1073a2232099cbd3178e549c5e041198266021c0858119044232b42cf87010ade0694b1d8003074e15bc2dc84b5034a03f420987310f26481407787cd17a6260408a84e5178e0ff43558bde8f9b000c4cd83a70f261f345e58fa326ca22a23e6c88d01f91c06656800301fa1e4c3808ab51ec22aca380c0030e0228ec7b08a38823304cc0438221195a0462380c669156a2f4c0ce8323074e17fa334c3a7033a2d5cab487cc8233505cb54410b810e04cc001822126164eb45cf40878216021c0998003045608b408c81b70cd119be27e94148cd308b41158a2b0a4e2a949ee866917290466001811925a627ca08cc32326ea4b4c552410b810e04cc58081191412042c001822b150e01f40ce81bf26d220743378b0f06460e9c1df466f84562a1c03e819d037e1f34403866f1622505427e8b07115a1d04585466f8e560e7c442410b823204cc580866f160a042c588941509d62c2450480030ceb0c8c1d3836d8f8a4ce2085c087021608ac543410b823204cc580866f1412000c19183a7021504661168087826603f498580872d5604645888b01161e3d840014119a61601c45cf83a50005021e09980870ade509c98580fd023228ec5048a2b0e5220d208cc56f0b7212d4a1380032616169408c8b010a4e2e7c415808f173213945cb41198ade509c00180fd08264c2c0db8b11161e19d41d3960e810f4c2c0998809010e2ad45438aa506da04643c980030e022aca08cc5a526162ad40478aab0e5603f42de84e5155a52c408c4087901203f4209930b00fa21945888b01033a532c9d0872b0f5619d43c993fd19e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252c41689e9032a06c44078996813727a44a989c7098e0e841f5405f815a029c474809b041226ec33980b11366131c02f817f0f2a21c498f93a5073a51220bfc72911d2131c4ad88cf07960f0c00783cd002e243c055807b0b5a21c443a931f10de50cc9b487850e861d1c9e993f303821abc356862b0c6a268c29d819b032e37bc22484f90aca269c4d782970e1a05fc0f38256816302b405388e90136256c10489bb0796174c2e5805f0442126ca1389a30cca22c43c985630c7a56448fe40ad814e23a410489bb0ce6495449c40a7841226ec05389b3015a167c05881a50ade4e54b1d40b18ce608244dd80a7136602b404d895b001e17642e985cb002e243c9a889b70a0a198435e86390d56268c05880811ccd02b639489392786521c48740a7841226ec33980a7015a141c18440a7898a12e405345078b3620ac4d3430993761ca42ec801d276e16a41ce8871263e04343c286a30d5626dc19682c5061102b63468938813708244dd8673015a23a404d890f0a0e26cc39683cb293a268c25f872b1272088c3ca8871263e508c5fa89888f2b0f2c5d38e0f135d1cb63398209015a23a404d890f0f2a17644db80a30796174c35e872d0d5658dc73889a28f2b141c3cb472b845201c2283c9bb0b3e15bc7cf93c312720694b1d409b815a23a41048673013626dc28389b313764d149a889388a0f26dcb6889a70b360f2ca4e89a3097e26ec2ec801d058a1ca428340a7ada2269a04dc2091376026c4c4819d0e56029c35f81b5015a23a4339872d2c6e268c1fe8805071635fa04dc0ad11d208244dd933d127206d404d8939036608b44d9472fab5e525cad3472d8ce6082435f8505136613142ec89bb0ba61af43cb86ab27ca485446384fb269654044d340a78d7e02b44748209137619cc1e583cd0c5618dc4d18505014e26cc22484c50aca1cb2056c0ad00bd1cb6a4589ae80bf19cc4db84c9041226ec35593e5118e4d2c02f85ad1365017e4db8673041226ec35593e5118650cc462884b1142140c4d188c725ce1324396853f00be07944b6405f8ce608244dd86ab27ca230ca1988c51096228428189a3001e005c49c902b0442566c97f93e91312017c4d3472da95212644d380f927d2088449c4503899218dc1fe87a680bf0eb439484c9119e0f2c1e188612b86268c077907904261dc40d295a7121e017c4d740ad841226ec339872d0a06495400189a3023e0f2c007801d002e24e411094270f2622c4a0b8563134e03b448780ad2b22035c452472d93761ca41e585d9003a26cc26382c50e5a268c1fe85070aee1664a5589af0d46383c195890f26d6521c4c4893907662e82396c4c70e520f2c1e78bd7134e48ac2cd8b4d10e24edc4c48a79073a0984351832b0609141e9db952b073a0eb44388989263e0cac130942d0f09140e1e583cd0ad6140c5a743ab83ca0664a51436781f213241eb4209875608241b389b287570eac1b3890f0a0e0eac010800f079654cc0c9867306ce26bc2638ba710ea4da401085dd0682003c2e5818108ca1c2c961868b037607040ce807b13120e044ad471383ca571a345c7131fb20d147db450784120d9c474868b12724cf44c48731075a24e44d986731056269c2cd94e1136e141c4df872c8d170eac1b3890f04121a2c4d9472d8b364eda353c59d10c91a2e1d781e5287e4a143f18871119219cca4188b28a7307e42cb43ab875614e410483670ce60f2c4d988e9098e1cc41d68e0f1c1626ba1d5c5390aea08241b38673003a005c4d988e913124cc43458939023a328c1d581fd134d0eae0f283aa8a7308241b38673079626cca9989af0b3214e44d1959910f6269c4db84512a5114e64d983cb2a6626bc2cc8539263e1a9c45189388d4f15d43459423131114e64d984bf2a9a26ba104c85706ce082429c45c392ca263229cccad127108261b386730a72243c104810711d108261e59533135e16740f28199041114e61b394150a72269c27f88e88a73081c1b38673003a005c08f811d134e047c3c8800f002e494c056890f01f21e444d1807d1bcd0f5e3f188c90fbe212c35583af2a0612621b3c67307960d9c39685c3074207941eb856d0a721cbc48595330f221a9c48d819526061f6c44188d30f2a245c458935b124d1e560f2963e8e5f215c1eb45398e5a06dc2e143d78e5a170c1eb86730e5e219422881e50b3a14e2397c3d70e5a170c0f283a10ce6272c39789e52b5623e407c959727be034c25a9075062e25ea397c3d706ce247c39685c303ca0e843978997033e48da397c6bf0ce617642e9933107061af43558d868e5b0f5c1b3867307461cb439785a3266232b44cb89e50042177419f81a5001e172ca24920505ee0bac19a879513961a744bd92c323651e5665681a5240a168c998810d11f2265c07785752bd61c9c22884bd0f0e230c462880b109643d491e472d87ae0d9c396872f995a247a396c3d70ce61cb42d19331132e508c461880b0aea0694af58727240a0434534923d11f21324426472d844a4c2a2e1c67307ae252c1b389050b86253c00b801d001e00842cf933112660e7c2ec85d313fe12d435e83b50d5641c22e1c7952a810f5e33983d70b860f2c3969533128a48cc438931f0e5e253c404c3a329051cbe0078021003a005c3c7942312664cc41c18d8e8e5b19cca5d88a3098a) (ReplayFast.packedGroup 6 0x2294abc82d70592456c716910f22c20154b5182790fe21ecc4198419226e22cc151824c8c4f22dc78791a3232e446c33090bd2af238ec02a9125256a44dc13884192aa2189c41948b7919a1984168913f213a442c89c86012af248947138fc50052449495a88b7226d23367888eed1e163b641678ec10c0255e49128dc91d2600a489292b51e1222de138806d2c725542459d69322320b248a748b1ad2645fa452c8a505a60b5c16490a8914b224c76782c71df5224e16582d51d7d223e16982d71a2922362368d96910b1ab42cb487b88d6366a430c4d909ba30a242bc51b0b2d2146897921d04fa39ca17fc2ff10e121365ff8c0303662c6a424c84909aa1344530484994b6137461348398f42224a419c027025e02121c9c05b07250dae0368419254a21441b5439381720e4a418c7391c6d20ae446882b21660b24850482b85a60b34899432187e20c84a88480f88360f72402c24517191fa6016966e80db17c403647df84524b1a3ecc1552c691f563c7932e8f4f166c93246ad8a421ab2353c59b0d4d1e561ae833c8d67116c3594771ab4a017a1acc03f06b1033e06796568e87510c02f472dab3a017a395c05f26f109b6615826c8e1b0ab4ae7422f845e4dea357c4d50fb11ab62a995d28ceb167441c46738f0a4d045f043578e6a187c1ab466984d60dea330c2d9059a44f20b9c173249d194616a82d71d4118e61a18347221118d63f491aa8b8742e416b8eca8af7435c16b8ec485030a042bd90d485030a04848457b84e609dc8be453b8b46165c2a982148a6740147e044b9897229d2283c337254214162e380090589140e2f9953c8977154c2cb449b8ae6027c0ec44999e9a484c16c90f6892b0d0c8294423836241521edc8c307b502b60d280ac84d3132413443f5823a0c2a1f6c05120950fae06b8f4684130824801436d8b5a49144384309a5e20e141fa42978c765022104c5b51fed05fe93f86508117201c442405f81164eb402f40a78aca4d32045c20900be0a5c4f48673011605fc49580a713c648cc4389285267e254c43e8823263e0e8c98e899f076636c448195b1130505fe05389e313d216640bf89ed247221ec4b08903063a131c2d4887d061252e44a94309a8920e74a1c417f82fe27a214bc05f0412022c9ee8505120619cc4f683230161079e56887712b3502c61d1836c814f0f2c707892b014e05dc97c40a787964a6a045c05f041219cc04580a7052e079c4f489c701625af20f3c05f0116029c18481e68787252c04789ca861319cc1048297098a580214bc9c513da279425f960083cf029c104808b2c6e38942ec85d313ca19cc35e87970d56486a0bfc4c5174e02c6438931f101102b61118b92814f022c02f80ad016205fc11082090ce6271c1fe84c110121aac46188c526d2212c91a8499139e03bc41592711206029c0ca8b57125505fe05882210ce605fc97f83a30d5623744c5867511d5029e11080a682ff20ac04383192b461aac46288a102fe26f425d86d082ff13049d740b1841219cc1e589c513da0ff4ad1872911862314463886f109602c441589cd08a212dc24a80ef12aa5b14293819528521e9438585172b4e277a058c9ed04424bfc47e85270cd2249c053c56f014d02b62d2808b00be082433980ad129e27b4ad1808f118e27349738969124e54ec4b388fc815b017c1048673015a271c4a983fd0982202435588c5118e212c9738499246a25a407c89cf125654ec48140ad8bb2022c2e986bd041258dc02f8673015a24ec26086372b461aac43088c3118a482449e94331096228427f850311ad02b602f86732c5a169404789bd2b462314463884b25ce25a4489953b13fe23ac25a8422813744147ac82cd22c9022e02f808b01361f543c988b1041219cc056954107fa169446989171256130c22895a3011e2314482884b04422b4424a854d01de49c2056c2090ce602b49d683fd139e240c4a984b7075502b6104867304424bfc56885bd2a0a153425a927101de02b44e789031062278a056c3fd02fe12542bd84510b85029e0d285328137017c10493ad138d022e02f82090ce6022c4e389c30746568c46388c92696208ca7489bd2b5624fa045c08b014e19cca74887127ce52fc077931f0b36017c104809b015a02c4a11899e8163228c4a981b12d89026e04580a70ce6017c10494e910e24f9ca5f931f015a03bc481809b28464ee44cf40ad87da53a2053c673011612fc02f8209014e19cc104805f01164f7cacb869d03ce1bc425f80b10bb20074162800f0b96080405692c32b0d079e1048673097e02c42ec801d058a003c2e580ad258636d469082cf1a8902c6b008982815b003c1e785dd0a3a00842e58203040207ec1a092c30b2e1dd48ef40a7ac02273a045c08b139656ac104805f11f227a405395c51031029e1d195b112f5022e10489e90ce60ff402f83cb08c612dc05388f90a1a02b404580b10836079c093832b2319079e47c867308a208244f4965302ff212c46295a2816319cc231850d096e23e40078017133212dc22883fd02fe5814058894a82ff0f2c424943308420f4c70789da8163069425b845107fa12540779204811712dc1fe808b084a5714419408b91f20f2c03e891f1c1e276c2ce8717011502b647c89e9001e174c2e580170cca257c057863d00fe3972053c9e9011e)) (q (ReplayFast.packedGroup 6 0x5142dc8c5519c610642348c29184e044461146e1827a051463b46b18e361c22206c02708191a460288eb520720b3480c466b8ace1582330c601053e198a313c571088918568ad8f47059a43c2014c055104a107401487ea8bfb2fac4ca45fb84ce0dea2fcc1810e2e3f9a2e1c54d0b864f3a2f8c00b015d170e2fe87688b7f4e6c0ec45478362043410d450589e632a21f9c3a326bd0fc61f9850507e103fe07f888d1b410e4e6958d1f04ea31ba158c1d101650a0621a94c2846b33046d785251b3500c61588281085100be018802f195d03fe234887a816f08d467c80ff2af208d467c80ff007e0e3c697858b0a3e146c2908d3b072634d405b8c7f0a8e3504699836b054232cc4b885251a7a12342368b8304f60d1c6918d3106be0cfa2a3c51f0a3615442a2860b06b21c943be876889c300fc150962681ff08d467c8d3301fe097e15192b481ff34ec07f823519f2317c2a78545224a34d4224841b09c21e04b118d4104be32ca270cd3518fe0e3c697858b1a7a123416b957684bf317c11a8cf91a66449469a841b071e34bc142851b0a4a01bc5bd88270516097a07fc38f1a5e317c142823519f234cc02280ff0492539c10192c3290244941458d3d196617946a08d351a461b34037861311561902235c19303fe077a127c2a3049d0e3e11a8cf9071e4a6411a846b19f10e4e11a912519f10e3e11a8cf91a820e3c1c9846b853634ca1c9c23527aa33e21c7c23519f234cc1c78d3b0c0229f21c7ccb3046a33e4699829b049a34d4292838f18be153c2a985450c56106c224839303b211ac1248c7e88d7146c5d9858b01a611ac6128489091a056c374833088d7035c11482988727153c2a2838f0c56112462f8d350836162c28d8095199e05440ad8c7f1a6e12242348c24871f08d4a868cf882db18640b640ff8a3603fa1b5c51b0a420bf60e6854284df106c3f4425f80ea348a11ac2351a821df46a142358a3e14841a283411a6105b628f851d0bf62e8a07fc4130836107469a968f1a6d014e0298127010902de1008cce80db147c290834080bb162c28d87b107e5016e01d851d0a4202fcb4840598a8a151a000c6eb0dc21b6437682fd00da000478791a3232e3e1c05c8125092201648c7805b00ba42f4330929f09150176abc824d1c7609c41478053116e446a02dc0b9281638ec02980ff0f7e1e8402d90bd049a196c95f405b8cc20bc488d82752aa9016637686d90dc21bac17e806d00023e1c8cb91a309223c3c09280b90d7e0e741e8803308d24e7c02c9579217a19842fc82f122364a7c02d84af01fe30143df87c3254a214c1ef92e509c10166787919708d23e1c8d18491024a058471d8a670832324452d400180da1bb436c86e10dd60bf40008f851e160b4416c913921724a7cabc80df095e01740b08121273e46342368a670a0e0a8c7c0400180da1bb436c86e10dd60bf40008e7d05a20b647bc8f6f253e55e40b08de1025e01747c1939f0c4e09c4283400180da1bb436c86e10dd61afc0008f1105a20b6489f90bf253e55e471e805923220176126865b0f81016609280b908d617c420c92a6800302dc0008ed905e23bb41678ec10c0255e4147824d0ffa3724784802502520daa000c491073a0b64235816d024a02e4235849101fe0004029805d00b208d412f80db112d097e33686b10c2a097a06dc7b901b5097e3d288c70f0d08d667e957918c105b633687bd0f8621fc40b86b10b7e1a4205bc4910cda016c30b838f0d6222643d0825f06a202dc095c125072502de1388e4b1e0901b637686d90dc21bac17e862b0d7e09bc178816d016e0b5403685c31cf23b4475e812b0cda124402d8617253e0e3c35884af062209e42bd889914a2370c3ad87a102c6305412f81d127422b0a036c6eb00da3c9c151850680db55e430086eb0dc21b6411a8e7b1b7a3a14912827900aa5a8c0988e75253e1fb43f8802910521ecc03680851cfe104c3e042358dda1bacabc81610db204ac11a8ee71bb209e433582a31e591f0624592be8cd71b64126939f1e7e119c50f4235825619b411a866a86d7119c1b5466b89221bb4375957902c21b6435f838f253e12bc51082a31db90e3e30b95552d6a1ac205bcf471eaa3b94741812b0922016c30b838f2af2375c05b96a2871f185c02d8ecf04e6555405bc7f10fe61f0440b80ff0d6202dc33582c482db09bc17886ed0db21b8437582fd05a60b5c0b690971eea43c4880805b0c2e02e40928491253e03fc25787bf0f42555412f8271062215ec1a88a510eb60e3c1da822302c505b630092250c0205b496148b7916e55520b6c6ed0dd655e40b082f10dc21b64026939f02da37bc7358e591bca04ac234849114ce4a7c257416d82da08d613892b482db013401288cd1f223fd48fc920f225202e402d9555265a0f1411a87ed237a05b43ce48cd825a189c8ff91271f1e5a8c02a80b9092222de3f887c101fd189e20c8469143e196c52d426f8dda1b6437086eb05fa0c1c452861f0c020a3c3fe800704de0d9445942fd85ee0bf431388a50c0255e445b88cf11ae233446d92251d39236e16592251d21235e6e382cb1bad233613c88cc919f3b5c1658ee4919b00a445288cd05963bdc77e96a30fda20a403691251de9233602a8029114a3d1c7aa81312d461fc43d980850832449479e48b78c4e) (ReplayFast.packedGroup 6 0x22ee1e688ba8d631ccc35845478766151a2e1c55f0b851ace2b48a7889db13b435940d5804e0352063c27d018d2cce1148e68875712f41d545ed8bda3e9256cc21d299d1ed611f93d88247377c3da812702452aee07c90748e5f449439742b384c20ca41594ab38a4e2fa45f78a3117c5274eafb89d306222f4a0f0c1e113552abe3c481e1267d16fe40681f08143168439d80a083e3069411181f10b7d22ee2e585dd11752aae59f83fd165d2aa619187ee93830f341e789c094f3063c0274a75880a189a534c4db16a928e6191932a94674b8c9154a31874653e4a41462f844618ba256c4ad00bd28b602f94ea8c931aec32447ef87521fba45dc6b5079e4d8402f45958f1e16543b68213117615342af87609457195c2b88d2694534af42474a27a5ea2062510c3810ec90dde39b8376943f0b9c1be4a1b848a3ed20d3c1a7011a077a1f1c48f09160f8c732464989ca19224f1d07b103d275e18c83231475274eafb8b9090870f4c597438f871e2d4451d46fb89ca51a2333d3d72875068e00981a30df5020e3088082885b10b4333429789820a5a357c81d0a8250f2239c6af108611ca2ddc4db1af516062c088208a7b14f42dd45738ae60294b3449d1834e077a04ac09527e1273eb038510826f136c09b432f83ca0ebc197496786ce259a339c6ab0ce527361c187371d9127260969040938b18043058766938312cc02f41bf898a57fa098d31d153e067446188c726d24d2c0df81310b59041e0838c06937f08842de49bd86460bac82845ff86464c3209ac0050269041e1d185ff053226f461c932717ca041c62084c729ed26f696c8b33264e23d45f245ffa5b22ccc10f932717ea2f9208cc1a90706578a083c119053217fc0838c448bff046414c95f5272a2cca08cc11f12aa2ccc2ff8317023117fe2ff9437188917fe1d48791282a12d42ff8c4327ba21ac2788c25170630e403f80f91f16592a2ffc3a90f8e30e4b2d8c252a822b640cc85fe93570ebca41429781020a5a112c56f044a06940ec499b85a239324cccfe121a20d0c8d6498f9f9a460c1a3916a88a71a2c3be88e2828305048a78453059a435a4acc05f0b4225624c6d03b203a0b1c827498b869245d24bfccaf1a060d1c68d497d9a0a32c41a38d1c92f73b0c85882d7219925e684483491f5d25dea85950880af1a6434e953326b2012ca31805692eb3d5c1a38f1e925b246c49648fd879e23f2206c41b081912ae1e683cf0956017a27ac3cd079e017c27a94ae92e71ad437a40bd817a2f145dd84cb176123f61e688fd00bd1ad635d805f0d6909ee4b9827b04f237524b9cdc5050a3b8a4b8cdc91db209f478648eb91d63ed2384c78112bd0ce62ef873900460ce438448fd89ea12b23dec8fd0f7925be061958c92db0144833421987b208623dec7bd2165258e02180450d1522662b4870681b306a406c47fd8ffa22624afc05112c2257c825496180a240e24afc2c7203119464af865120320b4c75a495fa0165b0c7534393914a0e4a4abc48d0a15253e01f957929021d8a383d1250e0d24fe1d78b0a9277044435e428d807e0a34950492d9f8e3f1416b8e90924f450477f82d722c5246e48d82c905a23f4a48dce9305963a72489d2250b925882459d44b116322cc45847078e0e4d32485c2c705a63c0245bc8b721850e4e1c9867d92160b6433e490b9d820b3c7764899913242d247ed5a121420b2c86b48eb8f6e0b2c7df48e3ad4a437246ec2d51e55236e68b82d71a01235e3b6946b2c3d233e30e8664919b587c2cb48bda1663f341a1916a916f450c1668f149157469c16c8f148f631ec47834899a3120b3c89a48979daa430c16490ae911b0b5c6a447b980da1ee22bdc57b216521fe8f3887b9fd20d2486e48538b8e1724419d46b0589205e0c08e628cb31c6c38f8659296d1ff63fe90e3058e454a3fec2cb29b11fa68bc91c905aa43423e1d1e329ce3cc2147c28f25691f0619e833b0bae006416245878b0e1e0a3dfc2cf1fa51ef6acf91328f7305cc2cb47b79f8e3f1416a8fb28f633cd416a8ec68f4b0c3ca8b82d505a63d623d0c8a30b320a62370c07d15e5148e7d48fab0d823e9a213c09903ad0cbe25584ad0d4603bc197878c8727229485e913d059a3c3a1c7c317062228a2184cf21219e0b348a442c1819a585a14fd3db27a105b60b6829f21460b44763429f85b20b3c779416d9e6a438c16691528283114c16882d9214104f68c190b3068a45aa06ec5750611036e0d883b3084d0226ad394992c9d0176a199369117900be2b086e10f420cb40a28561029204f40a0851b2bd6148c23182e1016e0374017804b00ba104c225938b036a077c1738141023e14840b68c6f0176009c04480db0f5d02261c9808882db0aa43ad963129d500be28d8149028200bc06ed2bd049a0a7c225402f85ce05140a08c55005e051409e81490b16122c17080b70176118c08f82c102da01742098ccb00aa05140a4811f19ca331c1c7827501b905b601782e1016e02ec231800d02da332c02a8ce5198e0e3c6738275083a037606e947b10650b06231838f005e02ec06e87b725660b0467645238ac2148c3d0438f998e0b34170838e8a4705142c7813d02920504291851b2b9a01723d0c145029215843d08ce4881b09f420647a18ac20cb4370813d0292162c2448141088a))) (q (q (ReplayFast.packedGroup 6 0x7a410281410476012420a49c98f9a2f6a3f4cdff13923aaa1a7c077069e16cc115822d040207fc3be8791247e1fa42fcca59053217e44fb47e98fd257ec724812f1e451fa659b8b19075e17e459347bfa3a639340978f2a8d9b38cc8bd812f1e091b261708140869f167c3be877f0eea021c1a7964f0e5e080c0fc814107af4a7c42b434f8f221df41eb80770f26417c59b834f2b5a0ebc5938b1b0e2e18dc19491da869f2acc19880d9291e2c641998181075e2c9c7d18717069d0f5e03b87bf0efa1dfc04386cd07ae021c3ba877f0efa167c28d8563251e1cbc630934d2c9e1ef4431804b01f6544c36446cda2f21fa48e486cd05ae471ca638f2287af5a0459b421183ca0f5c1084b7b875e28323dfc0770f221efc5934b37875e2c82559c3af15652c661d78a888f7f0ebc82f45238f7e211c65582a92a26148a514ca2902812af655f927d15850866a66821883c307844b44ab3875a2c4a555c6b7143129b60908f6a8f5329b418b8bbe86b74bd459b407786b61e4c3be877f0eea1e440438077044a51243c5959b0316080c0c282f707ab0f64175823b072501de9c689ff096a08ac2b7859f07aa0c6455e953b2b5a13cc55981a91f3e07640bb8b190f52328c5a28aab167201dc5974b19ab5a22741d483b91032206c98f9263101230c46268529187d2ace18c83a319464ea45594abd86322af40d481d903be080c0fc837f27aa33e255ec31907460ee455e8819263e508cad18b18957b0c643f743d5a71a08ac2b7859f16f654ec55e81a91f3e07640bb8c3716962d0c59b859d07a930dead6889d18a2312461b89d326e12af6475938d045615bc55e4b7ba71a2dec0d481d903be080c0fc837f27aa466467cc33119e30e4c94f859719fe356c16c8c8496f723ac55ed699076a149c1d28b4b16864bec38b91b686b74eb455e877f0eea1e440438cd116f504ce36995ad0266337440c835a99bb4c7c4aa8ab3a8462aca668c1e90442167c61c8c5497271f346684b7b8f261e4466d8b7b045a0c643bf83a31996339434790671726412a5bdc3190f221dd43bf877d07460ef440c881b0ff633746738b7b19da339406b868f05b642141a4854a99db5a2c37d845503f601625bdc7910efe16d42d9820106320e8c1de881919ba0fac6738b7b19c9339e1d187c519c533969698b3899c71fbc59f4cdda5a6286266dd2d3169533464aa8526957b4eb43c9879115da021c2738abd12aa1e4c3c88aed0632333e3f78a94999756b43bf80e909fe31840b3815f091e0fdc1758cb3a24a05b2658d29f028132be97f852699530acc1c844d583f2215c94f869087d7135434783ea99470e8cb334c7f8e2e06042648ff898ef598c14c4c6f862e55fa630c7750efa167c2b1934d2c9e48fc2dc847718bf07e442b4c55a0ce336cb0b805098970c5c3f74c458302152a621c1a903b13106101961c94a7294c2a6882c987325541c54b9997322a224cdc99b1b9930be10186909337266c7144c2d844250142a685b898570884a5985b8985306641d4942f0779309e7038df705b23702612cac3268a2c7a611c3911c26393416c8dcc980f296460184cf18192fde6e18dd7059e371a5fac2d91e4d2fce877920705b23d125f6cbed059e0b347aa412982523a140978f9297df458477e82d921552fb688082d11da104a609481211e9103de07b823097d312e453f480f805a203a5f3c4bd09a6304225bcc2f186a311c25b8c4e82e305c419d4bb198462ec25f2c1ab2d9912b61e683cf09592f8e00893bc97bf002c19d4503807e140a44ad4a528b91f962a981dc8b83003400f81928a0754fc44a4067859e17043f2850280c7018c033474f807e535220ec74f0ebe47bca2a841c804f01540134bdd8b0a1872424c4db10912f4e3c583b506192f3e9348856979b15d41c3466b8a3619aa5e5c0b902422ed25e3c5a317e52f1620a9270977b1524a8f404d808a0134246406b8e6e0e1a034c11d00d201aa5ddc22d29792ede93689b6804f009c042441d815e02cc2ba902480d301a408e40538836014a063c41d018d298e0e6952480a700b42f58053298a555a52dca5b10c3134c43044b9897229b2234c12f08d24a9a52dca5b09a2298a5dac5e708da43aa52dca6d09ae296a5bec07b16f92ec6a9a8c2d099a30ea5d7c4cd14d52eb65ee87cd158d2eae20084b2975327dc55f807f15352e8e9d68b2e8103020450346e180f61b825d0ca59180611f460a4b7d80fa2df2421cb3910862d125ced22118152e66560808f15952e5e9448596935700eca33431f88a20c7a475c3af07462c92431c3af07462c72243c2d71f390fde94f84870916011c1fb85c70fcd1efe7ce8f9705aa3ea23dbc8eb0f6e0b1c3df484780a23ea23edd63f118226aa18fc8630fb6211c18f4b95834a51125c9c32907212e4616b8eaa86af0d5c5f646698e7619a25c1cecf068a3c7a5bdd51f0efe1bea5adca5914a2293493e8a5696b32c9c58f8b1b24fa2c925abc967181d2d5660d93c305312d4e5a78a1d010229325a7c07d00f62daa3a4c4552899129e93d874887b7129c2b041278c6e136c394867307b60ff420f9433024e10922fdc73b0bf52d3688b90c494f345dc1a190c2837f1aac0df441f8c6e107a015c2750055127e2c5849e912712aca7941198e6e046233ec67d05ae224a407c5eb101d) (ReplayFast.packedGroup 6 0x12ba339cd4d1e0e46242cb82d1253e44d2201d3ad0f261e4404387b10eea1dfc034859f08060e8c3ed8331054e19cc82f47db89aa07ec820865105420e3a3dfc59f03d2141410293e9007602fe0769467017e154c9384403a75a1e4c3c880870f621dd43bf80690b3e16d4100822103ea0e8c20187a9866254341538141253e0b7c6bb859688070e8c1c787a908061ed61c982a11161100e94f82f705f2100c2cb47a9871e1ea415091788f63275c18b8a828807354c6718ca7092235721c7c391071e4a548bf84031e091ea60b687b1253e165c4478d4c8d5f122c247929f1965197e66f85968c77154439a926e8bf300f411d92950bf2024c9b345f9a24a512c24645b383520dfc0ed45af93c60ef22adc77d27190ace18c87a881131c1c947808918820aca074d5ad045a01a407484ff1f9e123c1fb9479224a28a4a379525054e0e4a2a1c9550f7e06ac1c585f883571b4c02f81e904421efc41682050356150a291c8b3105514160f48505002e4aba282c1e9255e2f8c003801500c22f1224fc7171c41112e1dd86af262d0ace0ac85c7056510263c88b2687c7132497643d7866620521a7d5e9028630b219cc03d283d0ace1608392852f07943ed4225800a3ad209fcb19027e27da0b3c7cd149504265448071159503eea118ab681c70b7c34840778c76501c14b406980ee1e4c03489b701f6038c3df80770f2601a44db89b501c603ec0f48221040a22bc08440e381f601dc3c9806901c6080c112810881c701dc034879314ae03ec4db877f0eea1e4404380e304421fa42d7830f05c22efc0898b37280904265c98ac881f701a403b8793164a01dc3c980690b4a1e44610808f16ba302c4618c6110de3e8c60c40698f2201a2065cbed17dd01a603480cb0efe1dd404380fb0406089466840fb810e038e61c81e904420814acd94490f16062c0c287b507a901a606580770f26167c3be877f0eea1e44043849f00d208b4ad6877101f609a40b3839103f603a407380e319f21a3c19482610a0a2a5c15992c12bda17142e386bd02122252159c95f253e1f9ca8e85970b8e173c32f8dac81f71e44034822d00ee1e4c065877d0efe1dd4043849f0ac64a3c630934d271a593c397819101f632a20b3c22d2b5a09a41c882b30536059c0ae84b509e613fc0778abd19f20ce45909411164d0ce644e8199075e084460a42b3845a56b4043832902ba0e4c17d82f705e62f4c1594269aa7633e44ff84f32b5a047c5ac889d16aa07943ed8c1480d31e4c03b80cb0efa1dfc3ba8791010e127c2cf85a5069e16d42d9822b040207d40ff923f07222564658831b07d6148c1eb82a9052227142cf86fb0916116422b858b253e32c426f806916422c9c63f8b1e80d332c426f848f16ae29a422583e50ab6101c20480690d7a0ce418683e3073a09a44d44a6983322e945d044df9632137a1ebc3d72c2e0e4a291c391224a0a8c247844714d22e621ebcd5318c604bc642434f8f2601dc065877d0efe1dd43c88087093e167c1a7820303f6593c65883d70722148c14d829114da30aa55ecabd159530ae0288c2a94db4a7c16f85970aa61544036837c8a470c6c0fd859f09ab0fb4669961687af15bc621434f8f2601dc065877d0efe1dd43c88087093e167c61b8391069e0a6c1eb84d52c9d0f5e24f8c3707220a6c65883d7040a07b4615859f00a2148c16292890b275a7482d834920190f5e2d2947728de0f5c3478593138b2e64431cc0d268a2c722c9d3e90d224a7c162848d0b8e35521ebd4fd14da218c37d811d13890d3e04387750efe1df42cf834f2c9e1cbc0fc83d707250d3e3c980cb0efe1dd404380770efa1e4424f8c3718aa449465894e50d1e332c10281e30b2612341a74ccb810e1dfc03b879101961e4c3ba877d093e30dc62a922728ee0b1414f4cb196f61b3262ac651010d0d3e431834e986f167c2b781a906fe07648cc833103f24f54678449f87160ed4559856f04564e3424f874519f21a3c8374bd3a12a171ca76449f871627fc25a822b0ade2acc1da83890b3e1b3461b820303f64faca8d80c1145e05a42cb80eb008a4a7c24f87fd05520a442248bd30942143a61bcab3076a30dc154829b02da0b8c9cc906c986f0ed45598c31a0863ab40968e0094db41bc7038eb505d629b23ccc1e50f3130ae80c908506923ea2534ca6917f127166138a6d1d691efe07180e70da608840868c2b178a054ca3646cd94b25b6414c45f9810e167c42b872f1961032e06581e90442167c3bf877518aa021a2d7cdff1d5604847b44129938a4b02065c0cb076a16bc04387910efe1df403b85b50b6608ac116820103fe48fc2fc831b0f7e1b3417682df05d6266c0a0812919b21b0c36091d08b5f021c3c8877f0efa0e7403b8c310b5e27fc9478c37040617e46658cfc8b5f1dfc3c8808718621df403b85af267630dc101964f0bf213fc67ed0670d1e33e6606889d163930de04387910efe01dc3398c36987f45bc52c4c37873a22c415d82f702ba29645068b5d03ca06f2618c31b177f4104339c2df12d9137e5448269158504fe5448abf158604fc07c84818a8219ca09fca8903ca04fa1a7cb1d020e4d0c560413f95122afc56186ab0901032e1a782212bd250142a984df185a07a42cf877d0efe1dd4043959b0a7605c494f80cb166e04fc4b18a2e966f)) (q (ReplayFast.packedGroup 6 0x38c074c4e508aa547c2de8545040207d49bb86fa81c7045402e800300e6038c03e831b026e4d140744137964e16ec58f40e380d2494c58d9345180501ce0348ad10a9a07a41108215042608bc02e811500e601f400182eb01c501ce0348ad10ada158c4df84e500ba04549298c0317f602245fe405d80e605ec08a821100d215b498981ff1f7612d423193ff010e0a3403e83232be60a0440e881f0a7e065c0cd943326d201743e4842503820f1401b8137027218c40c080b907be25049d3421180e605ec08a80691f76139419192530d6e02c45944073842205ec08a807309b601f40348268851b0664140c07d285e5952134c32307460ef42d7881901de339c5de927280e701f4039421182f60454191806924a61adc5d1417b822a01a4568854d03d2088410a89bd0425050e35b8b2c822b01a40a18fbb09ca19bc08a925311d605ec6008b2508fa304a0bdd30f25ea2cb403e844a828704540a1838f010e31bc66d4143828601a49fd820109fa4e3c929869d010e123c72b83f7224a1e0c1c9896b065651945a98c22828701a492984fd27f6080404c938f02f64eb434e8087091e0c5c892814319c505ee5d195f502f506ae1d18ab282f72e8c9848c328287130c24c411580d208844df8ad10a9a07a410982150a8a167c04382f700a2421c084c47926ed038e18d8e3e813301a4a8f85490c910226355849e80e7136cb2a817b0c6e14f440e40698f22038cad6810900d201cc04481150132579c4ff84f30a12050c2d28b5904d22e7208ac7912b5a2afc560822d0b4a2e64565834f0da60e7456183fd0da62b0c394843b0f262b22071c0e30ab61e4403480e313fe042414080730b3e16943bf87750f26000c0d59321022a30fc10880d7051a2e74047868f1806306c1e98d9b13563cf2146c409164908465fc8c0d163a58b46054115ab3604520d5c07300061e4c3ba877f01c608ac08480690b3e1694054809f2b6e0c541988435187e06ac1088b9d0d1e586c6ad946684232c7c5908b250b3a0be20d5cc0d163a302cb158b6c81c71e44084808900e616940718b988213022403981ab045a54ec3a284ff0ada294c08441ab8f221e4c044807300d2167c3be877f0eea31843a181ab051a15bc4ff822b2d1612d427b8297052629646018c15075e03e4240821085270a5c1f583e3040607e42fc81cd000607945ae83af1182204c1cd82bb02da0e4c198829305da024c35680cb0b2e1aac22c89a926290fae14b8b5b293e2f640938bd487c70a5c00185b3062a0cc421f967b252a3f4485d8349233d0a5e1038c2114ae300460c8c1311d64e9432a871701f2129c46088c50a4e2dd4931884b0b6616c40bb85770a550a361038acb158a2c64b6c41ab80e61e4c001877f0e861dd43be808900d2167c0d5856f13fe08acb4584f716b207a421a878b28920c3c18a82f7013a100c1018a2f172a01b405b82a1058e25fa0d5c22f151103a61468c14811306d403980690b3e1e4c074877d0efe1dd400183e3045a56b41f581ab0a36158c04441abab5a01cc00187910efe01a4a6181ab19f21a3c204889d1836300c1e98297099a305427991f88813102458d879f164106ae0d5806887d70f8c11687910f2601cc610889d0f9a32bc59243e380e6000c3c887750efe03a43c981b500d2167c2d280e3187e0e3c431868f01ae0f8c67489ab1d690f8e2da820107d50be622886ab08e503a60da807305f208b4b46877f01d2000a17cc793036a01cc034822f0efe1dd43c88c6105f24fa4676838f07c632c45348b5687c710245068b1f0b762c6a1c7cc21268a2c9217cc07300061dfc03485b50402122c247929f224a0e4c19882a702810a36389928707c508be11093e90a09070e10192ee81c7088403485052b6e017c3be8775071e1efa039c0690b3e4eb4071828d0f261dc403989ff014602640468159029e1dfc3ba8791010e0e8c4e99295072612bc11f83b5045e49a40e685ee80e71e4c14680e32b5a4eb4034807305f21dfc3c8808709aa0c642a1964109e6530c2dc8c2915ae2b7457384cd0d1e070a2dccb2f1672210c266868f23f1150e2878c2915ae2b8c5188adc8a1f2cbc59f8a311671135666d8aec85f3038c116968d0efe03a4043428d81c601a40a187910519050e4ff81430f150a3607186d300be07a4034877f0eea1e4c2a140e3a75a01a42cf877f0eea1e4c3c880870f620be42b789ff045610d414683312a1a0a9c04e809301c6080c0fd95df145d038e1d180e302da08fc94f82e105c62704934865e851b0e8c3d885b9076a0a340fd84d4851b1ec41d185b9051a07e42d992950ca10a364ac8205039a17bc1c9823b252a0a342fc80a901261ab4287845d0b2d17be94f82f1110916e66a684af007617ba257d1891e0e19cc16c82d103da42d489a803f2bd910d6a24878b05d651243c582f70eea566c0f489ff0efe1df4034859f080600ec1018a2f00da32d46a383471abd100e0f4822b010e08141c9823b252a17e40548114871f00f42cf85050ad656dc9f485b9086a10bc9a6819328ee007c29094a5178e173c2eb89550e790be69d687930f22021c3d887750efe01a42cf840305f256dc67683a3016619e43ed950d054e1a4416f905e85f34eb43c98791010e1ec43ba877f00d2167c2da820103ea0e8c3d4838f0ce61ed494f82f705f2) (q (ReplayFast.packedGroup 6 0xd1c78c4095810e1a3c35f80d70ada0174034859f0e6e025418d86bf01ae586c6428677090903c606b93ff282a03c455983b51d2e03d49ee84f1022a2b14590825317b504560c08a89157e2b0c3cc8ab681eb30640c08ac881e3035c9ff94150ada1cdc078832101ea300460c8ac907a6060474c40f5896a13c443580b301ea2b145908bfd0266303a07ac5170b3a03d4544813f158503d60c08b4f1b7d03c6a0a84b527ba2c0c18a811480ff021c04480d700e64c2c0ff82010ada01a4568954100fe0e8c09340c5818a0fc40b6407f810e0c5c06b80730ada0174034873700fe1afc3478f15012b3d641988781144101fe043831701ae4ffca0a816700fe0254475817a812b21ac04a407f8ada1cdc190831701ae12d403f88eb02862a4c490892515aa07941e9813520ea3c2474c8f33062603c407a862d030605f4176879d1dbe04dc79f41438e82050a03fc737096a15b4278886b0166065c0bf83d31e123744377807f0ec21e6c54e417f959e2a2c22880f9074607940bf4197830236fc98486e082cf021c18b80d727fe505425a93dd09d62c0c475833119063a4c0b3817b95ca288c5a141678b3a06045498ae1027f079418f41399b3e36cc2368c9e826f1fb4aaa41358f92207c1db413387fa0eaa093c3b51e710226039856d00ba01a4044954115a22b044fd8a8d1896021a044c073261650542b6805d00d22b440ff93ff020e02240848a4f163a2fe40cc807d027104261d18c448113021c9ee84eb0112293c58e8c0b12ce3012044c3a305660ef440c881d06b61f149b4947f166101ce034805d01125504039876b11064aac11696950a9a16f425a80872b5a04240938c1b186631445188c4c824f0424ad6859d02662bb4571812715ad04cead68109030204d434781330a5219d442a8451250a305499f8cdd0a1d04cead68c0306324b4c099850e826b30844168cda824f0f4c355868f07fa20f2084cadd181a31246728319026501ce034807301125504502816714b24b4c4aa8a1881c716740c083d3292251fa044c07300ba01a407180872a8204243b592ab2d2a22740938c251642022459241278e52568c65188c32c8a2d0a084c5a5275a45ba071c06915a208840f4854d04260434110806915a215340f48215073a158c0398c770d9901ce0349541023e017403480e302122b2c0398c07180601f40939505044207fc59395af12d20ebc1e887dd0fc650cc464954b0841049e0718109159601a40398c0300fa047c02e8c07181a306c1e981810a52216c42f92790f56108429f87e080e715ac9b9965b15a230840398c148213038c02e80690b4a04240938abf026a2b14a828221173104d602e8ac1099e01a42ce83d300061c5c06b9677255a11d442d8ac30d1e2104564847109e24ff422785b7040207d402c87771e95049e2b593732cb62b4426f8ac8822b4f74b2d8c0b11d62c9460980d703ca2aea084c0e300d2167c084800301ae0454a82872f040207d40ff8ed52c9e1e043bb8f5910ae0b3c94f8f00822b4d14a08811f16422b44110856b0a0a58a45fe410980ba01a4394886315a208840f4854d0ac60854083839d2cf9038e02e80690212038c55a8317199e2ad418b8add15a208840f4854d0ac615ac918844104262b9c56b83d305d6464a071c10900ba01a4043831701c6339406b83a3076e206440f87c9022a049c35b8b2e824f01f4b264115a7ba596c6738cda821331bc04340e3862e2b44071854d0f92501440f952c81c7047c4df8ad1044212d42a6940524e203bc17b813480ef06a4216837880e7259c593405d80d255040348bbb00d2017403b89f700e615b45689313141a07fc9ff80e3053101ce02e807713ee01a452c807314a2494c52687290212102c52b410989fa4e3c4df829901d32834071cb7b2cc101de02e806900ee3eec33784e501c6280c4fe89f3063202c2071c06900ee15b498981ff15a23eec272866f00ba4ffc14c9309142e28441d19311101101de02e8077275a281204cd309142d01de02e8077010e0264071831919462aaa071d2d3142d0266043806924a613f49fd869d271e080424783f7257a22949d68aaa80ef0174034859f137e2b4411081e909fa15142a6821524e201dc08482f705d6021c18c83ec80ef01a4568856318ee2a0a02ec06924a6017403b8abf01323eec2b6866f09ca2b445448ac301f22b243558be1109e1f8c58c820c8133026403b805d159601a492980e300e604fa071d253157e26fc27281271585026603b805d00d22b2427e89bf27f6080404c8ac315124e3c9298abf0d3a2c64001848f07ee1abc95e80e305d60e4a03bc05d00ee01cc04380e9195a0c8c62580b1151d03a603b806924a6017403989f9010e0c8c09b80e9189604545474137810e01dc19180690b3e26fc568822103d215142a68215021249c417b82eb07d903a60748ace822b107c54a40e98f8e2a2a071c4c301f23e4474082d11ef901de02e8069010e0c5c03b866f195a1fbc5494077862e01dc625957f152901de4df84fd18de2bb2039c0690b3e03a202ec07300ba0454034925301c63eec2b684b509ca4c4c0fa81ff27fe000c18d813700fa01dc0cc8139a5ea4b7a03bc56d26261afc2cf8b1f16421aac3e6818100ee08245898cc315e218ec937861911bd04de58d8bfb06ce1c4a071c0690b3e) (ReplayFast.packedGroup 6 0xc840ab8087147626044c1813129ee2e7c98b8a33096a13643938bc12c322ee2193c77710b10c860438a13000508ce55a877b16a20efa043c08704662e6c9938002846709cc1198b0c84e74b640014233800608ccb568ab104d70e8c2a581770302099e9ff815684674eb45e841bd875e06f49d242118af20e620c3d3f70fee4b5a0abc157010e2f220abc1571616061c14c810b843e042a0c3c00307460eec40c8821263e4d2c91594030b5a041c5d984c7178622443674157840e24fc00180a5a70e0eea018c9a90d5626d2015c157014a00c420385d10ba6173c2ea864700561cec2e28211030e1b7c9a442118e761b5c9a441878d6a1bca0abc5d1005600c420380a50ba6173c2ea86470e761b749a440a5806200ac2ea85d3017a0634422926b066100c60ab80a5006200ac2e880bd066209ac707834124a209d40c382010421055e0d4873b26320294018802b017a0cc40ab92511c1d055e015803105be02f42b48157031a383c9c681fb2bce08043be8777090621640448a371b49055e0ab8365042317542e885c50056029401883310d6a1cec2e980bd035215a428d8e0f271a579c3be877704221bbc23b86290aaa103c5e742118de62f7424541578e7606a41b340a586fe1cec0d4826706f217442b496210b6608ac01585690ba20dfc39d81a904ce0de4b1093890b664ffc2fd82eb05da0cac018851b0142144c3c082010f2e475c89191e31e6247940958f8c806306a42ea85d329e900ae9c681a90a3615a439d802b0ac2103c31086250c3a51f4018837f0642017405085d5017a1df43c086f5014a430c8d4911d2342469c13b86c1171a2e245bf84bf2c92144c8cd40a58352146c2b4873b00561584310877d006218743c0837f0baa174ca7a86f5233100ae018837f0642183c1a880a50efa1e040ab802b0c3236d46b28d211a5a36dc2f986c50cda0b54139869310724ae2015cdb51aca34846968dab0bce0b540158c7103a233d20abc6230c3e0842052c03106fe0c841c1938904660734052877f19e90296307835104d633246668c5719de34fc2fb802a806309ac2b4851b0352028439d85d10b9e02f41bc962106824e240ee93b100321e0419385a30b0a560c052954311320b141ef83070c3200c2052c569014a055c1db43278e7606a42e883792c424e243bb877d0ad214c428d85cf017a51f430e87b9064e11fc28d889905820454018436784d60de2108c5550e764d220c7c1a9001a003ca7a413f963a06cc60640bd831e4e243c087770efa017409f93ff07d2146c0d4856906ce0dfc05e88cf0e3a57f4359800f001a0024a7a81f510ae0f8c2f1867f08b614343798211066246648cd40bd831e4e242b488b5089a0fa435983eb0b9e1df43c085a10b12167c00487df058a14341ef80bd1b490fae0d4836706fe063c09f93ff07d2199400693890e3a003c2f185a10b12167c2b488b5089a1acc3be87810fbe14341f586810de60cc48cc8d6487d755c41ef92811b550f8e2e780a108c10f7e6408cfa87b3361469043d39a4256046504005800a3a821e2c345201d0ede24583268757121c74543678ad20d9a1d2c2d122850e6e17182e113810e3e80f908705b23aea1bbd109243e0b647af4367831e59e21abc73703520d5c21c89cc86b70444516434f87964d4c02f4323841a296c5308baf14fd098e3258262864315a412688b529aa1a0a18fc4e30e910836430820d186a133c6234315a7ee2d32189c64b27050be66dc8d9f0a4a330a049c09313a1095e12b87ce857b066492593f48567166c2cc8106852f06049d5416597be0592149c96903324eea045c73101150a36895827d24190a168c58e55025a3ce2140ce731cb614946fa4275802617c2134c7d50cae1e3c17786fc84270e0c39b932283e3088c10981f084af1d2ca2a4213834a168c0f7880d04260cf408785d10e0a05fa129c4ef14e908be1d18b7a818f1b1c0634221883211a2098c3a70261019e13a806684232ec425b420d823e2122029c28500a504fe391813e84130e0c1bb41a38bc222ea0cdc76d0d61065e3c7865880af015c9ff417f8a42068a06cc37f01b105ee0728e4082cf09ec4b8402984fa00a20a1c11b00be0f6209fc3ef0a6903c61d480f0826f132c52641358a4e2bbca114133abb6451444581110d76028c94f929d060d01a615e8068824f1e944559516822b22dc485889681eb3c0416c90ae81e34e1c1de40e9a12644a416c8ee081c708041c940c58ace1d8204cc3171469025626c84d317f10226028908681033cc48c282d723c501fe1c5814080e70a9c3b44069857e095a02ec0730ada01a44418073261607fc9ff820103ea15b40348ad12a82022403f829900ba03a44fb405d80e64ffc14c859d010e505425a856d00ba01a42cf83a3010202643478319077a206c40f883f11421b543158095076a364c7f891f30f024ddc8fb844f08dd025639b87610ed21e041c08331234d02061d193ff0532021c9ee8081076a031404a89ef074a27d204ac3a3030202541e98fea818b59cc06240998132280a040c3a30b3a145ca0a93dd09e221ac04089fd13de27c422881e50b0259aa040c095086e038c0404095a612283a03fc08700e64c2c10081ff03ea15b40348ad12a82022402e80d700fe03c435f868f012a2acc1da8e971e6a1e04a568f37067a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5c48194f70e4e13640c389c6801f017c00b800f09e204c2007c0f1002e16940a4805f001e26ec394808f290e269c48784e513fd003e0788017001e052408793ad155227b2087c5a50292017c4818b5d011e231c47692e709ca4cfc4ff88d281e302440a489531272598c4a240178122052400b89531272251430d894a802f005c4d793351365005e007805f07960ea400b810f1cbe0654001831901e22aa447c410f812207040ab40178292017c1e783cd096a12b425594590d760bbc3cb918b0422000a007c34f0122003c1168157056616ac438931f02924bd44a995a31271003e02f83cf228a0d3c0a485d90b961dc43cb86a1001e008400e80170006563404440918292017c00783cf00420f3400e85cb002e063c1a7810f043e12cc47e878b0f46068c001958d01220e2c96187bc8347017c1e783cd02362eaa0cac14913da58044f2418fab36063c3ba801d001e03b40f4805f0b420f3c28e9377002e008400e800f2b1a000cacd85dd0b961ddc1a092c3213e4a0c1a28376831f566c02f818f0e8613943b989be831f0f2c02f8e5f031e005c010801d001e563400181e9029216841e7851d0f2e4ddc1008088831f017c0f485a1079e14749bb936282af05241e189e88293068c0a483cf02ae0f3402f81952a460d3c0c7800f0bb2008400e85cb002e0ca41cd82ed074657e400186a102d9068e0a486a3032a0c3c0ab834f0346063c4db89b3134e1344a7f887711421b440014149832a055c2558149138106560ab834f0346017c2d083cb001e1774010801d002e06544d989a704d6243c99882291c1e0cfc2b989af1346564473187a702ee0d241a387d12bf24322135c1a3032a055c1a789a71366017c1e583cf29ae54cc4d18817135d06560ca8157069e063c00785d9004200742e5801700061a84961958d12bd06562f0800f02ae00841ad84ad096a017c1e683cf09661a8c10f822903460654353826b123e0db4482426b834609ac4a583a9155d09ae2d48871263e5b3a0cac157069e068c4d389cb122e065449e42338f6e46cc1a3918083471dc40ab418f89ea055e0c7872d031e09cc0d1826b138608cc4e581570e822192135c18f14be017a119c1a3031e017c52f88f883470f2ca998233031e09ac0d1894484d7284c135427380be0f2c515426b8466063c0d189388467055c0c7819511d21cb44d3922b10e24a144b4419587524d1c46387890d4612ac4e084b501de0bfc2d64157831e055c02f83cb14be247c0ca89052a661cb40e0c2b3114506560d1818f8ff2055c00785dd0042172c02e92c326fa063c474890f136e26bc4d984dd03022e9c23288750e164da405393e3068226244ad83810d15063e02e87f9000608440ab805f0b4214741e6818f0466247c4ed81810cce0f04a098997103a065439b93690ac207042b8807d138508ce3fc8003042208cc6c889de8467000c10887f9031e07262ff922c831f017414c8d9111f1055e0c7805f0b424cc40ab930b079654cc0d5800f0042007400b81c9132e24cc99a899283934c9c02f83cf079a24e44c481c9033e1cc425a832e82af08740ab823326c6017c2d083cf0a3a09aa119c15700be16849988233001e1764010801d0b96005c00192c32b1a09cc0d583b502da1ba43504273802e008400e800f2b1a000c02f85a1079e14741c9826b83ea4dda119c15700be003c2ec85cb095a12ac17d82ef0d76000c96186a10725055e02f85a126621774010833f02ae1cb40ab823300be14740fd8777154d08ce0078017004225bc10082030b96003c96180030d160e1419891990465099e85890c1068e3ed2119c98d207e0d1c7ce4211976e0c6c18c88e8839326cc49c89892b2a26ba0c7c00f004217840a1878a82af007400780ec82631aec2554121873e291419a8819104220449a582110b5503f61e084c72d81029e0ce9306800709cc00140a1a70e5962043c77d23bd000e07e800307f62c42001c32102ae03f40019475150d000e07e800314120c840ab808701422c1403e84d9280621d4a199369021620dc58840a181fa0c840ab80a11622029ca6d8b06814f03f40508b11010e000c504922b10ea21bc9b4813102ee4f8c2149613160208cc63440a18642055c2b2808701fa000c504892f1262146c0c785ad10e221cc43a93e7107e21bc9b4937f07ce534c580870b25524d540538177160e0f440e081bb032a14fc0908b090b4243140508739286a178c22d8c5e8243166c93081210f75063e19081570aca03f40018a09125e24c404384b509ba134c2638b0f160e2c241ba83e10df21a6c69384ed160220c418a410b80fa1364a01887510de50cc9b484a929a5000e001818f021603f4190815727fe4eb4588418f8392021c133818f0d1a2ad20c7c2670642055c70783cb010e06dc3468981173e063c4224267821604c61908266821707fc1908157031a03f40988a87021603f41908157031a04c454389071212080c0c48191010e000c9c383bd061e53ac07e8a87010e058c25a94ba846703f419081570e161c84a498b10826304c40bb854b000504c61d1800282170ea400140fd8216000c07e81e90b460c840ab8233026208742b4938d031a0c9a119c08701fa5ab447a8aad13e6131cb60800307464eb41194131a64e2a9207ec003074603f400185a3026209ac00141318746) (ReplayFast.packedGroup 6 0x3d20efc5450aa6077a1a7c8012bb103ae0759518865f21745ff8c1109823072193cfa120d20d2480743219f42125480743199a0e36241a28d66862b15d43b343099a9e514c65a42ff9a4232841698d6485f73d7c7a185251d3d0bb605b8d630592327a15ed109059a3d7a139ccd9051e0c12136c06d172d09ae37390dc84832e44820423f9bba0b5c71f423d9fca46c41a391e0846745cc78f82c9228d08b6179815c843310ac3354211a992575a0e0cd4b191903ae07582d9234a0b4c075419d8b1208120cdc539032b236c63e418f831e3eca098c1312159063e7df82d11d1904c688182d11da504860ff8650821b0b4c46e410b99fe223c63d40f985a60b648d2834522e503c60758b83068a0b5478140eb9eae0b5478940e9a53e030c0fd88cc819703a406580eb097a131c62340eb97d203a653980e9098a132453540e994e6299c26e8c3a8197313c25c84d3187901fe88582d71dad011e89b8ef48063446c8c7826f2339007e16582d11e1500768a891e305a23cc200dc00f289200340f4811b0226168c97f94cd043248c40d7833b0a9a154c2af801f003a066c01880470cee1e0400d4047a99a4bfc19d80310112000a018c00f0b46044c08d810d03d2512497f800d043206bc9188553003e007439f855d0a9a000c02e878f0efe1df401883870eb609c40238205009200f4025816d213e0e4ca6f82e70802144c96680cb14ba29ec6f780e92aa20d4c30b87f30a4e21b45f986c12936190a023c0eb008e00ec288844914ba01fa018c963006101fe028907c806308140248690803b000c1c5801d00621dfc4b6401d800653443c0846101d60072018c59100061e0c33b915108c2096434f82051e62489416690dc803f48c42af85530a9a512400181e90b4614ec9bb876f0eda1ddc3ba801b0716007402191e7236a0d1c7f4401d840a012403f401b801e00343294015a53e0bdcb0f853a801b0054078801b130e007449b800d135a166400f94490f160e7458b873111ca046c4d484c7276d007e00a801b121a1f344c3400d802a006c4c3800d137251d49ff890d033a05dc98d401d802a006c0db89868037005400689b90e6e08f4120801b126e06c40e0401b802a00344dc8beb121a0ebc0f2935d268605dc098400d802a03c4090890d001a58444d6400d802a048448680f1001a007449b801b043e239408589a103fe4aa200ec1b3003708b4001400d802a048448680f104760904385818f001a24dc0d981990d1a079404388e502ee00749b682bd1342269407780f924b226a2006c00f002a048439f85df0bb608fc00f800d003608f42e6872929a6388445486a3263e1e1c1ce826d11ea0c141c8832b0061063e00a81210e7e09044c3838b066a59d2090c73f002a177c2e68121031e04ec392418fa71a26b4a24839d2db1048600a89370e7e03c40d9818f02424e3438b89ac831f177c11d85cd0482063c3924121847609040d9938d135a084444d4067a07a407c1668eba802b03c4033801502420654969823d04824eb41d18951262e06c439381c187660df20cad3ad133900560ca878f00060e8c00a4067874606540e0878f0006005611681ff0402005403341c1838203c49d6895112520e8c09d89e10b32000c0788099162e23fa108d69d20b507060ca83a103821e3c10880f1040e08cc103823b048214dc1da8beb25ca2462119c5c117d60ed40ff9072842306543c7872127fe07fc10841c1a75a0e84494823b0482000c0e0938d031a021c1008014838303c497289e0834706a41be4195832a03c41d181a30776289c4a641a38b4a068c410934b2466000c18c822d03fe080400a80670f2e4ffc3f7894280cf08fc11d824102ae0c2200ac1c1047e08ec006823d048200543c0877d02da427c941839305d60d0c3ec8f631f8637d47e48067200108b611f8051045a1e043be8088845b08ec12082110efe421480c834520b1084611d824103cf407c82e83452111070611d824108a5068eadc8002832b4eb407883a3032a4c9c1dd81a3103220844f5899d263e4d2c91681b1101223fc43c89d483470e8c99383f325ca0eec98b859b103a20842a093692696068c9ff81770376248c48a96bd29b624420d1c9dd132248b499e8298832b04ec0ca8a1313b9065609d878b03922c5c07782990a02046c477413b843a1e2c0f481a50b46146c2b48e0f271a0634102877703b204ec0b4418f831a021a0c3c27d1c1904c69ff89ac81e301744d883a3136203c41878a9f136203c418783b910324c7c9d289e70bfa24742a5817703024ffc4ec40f1847e08ec0788131040605261c980028263080c11f823b0efe043e08a800281e3043c001823b026205243bf80f102af18e42994149847e08ec1208232826308fc11d8708821f01744d8810f03fe080411f823b04824eb400189e712ee4ffc19a89d9132a17f41c0891d12ba06041888a1a821f08fc11d800d0482000c29187bd04061e0434540f1847e08ec12090cf22920b1c8bb40918452017e007956e8043003c2ba8b33034e075c9948204802f21a4b35400f8122008400783cb1c1e005c4879345127100869d68016803b500c03e9430802f003c0a483cb002e27a42b195a71376383c0f3892b25a6254a00bc00f0292017c2d083cb0042178400e8e0f125626ec969812112a6267c0d888790746)) (q (ReplayFast.packedGroup 6 0xcbc96c840f03ee2cb425f8b3c881f0174207840b09822caa207c4d7098a2ca2205c05d16764b64608440980ba2cd496c8c088807000c02881ad05be0924201840781d201b46638cab0686335a201ccc919c20914ab0432180ba285496c8a54835b100c001805105be0c840d683810356338466f80e8835b000c02896b905ba06b2190c0c303f6102420396b706411026061805d00da587c94f859706561e5c67a440785360cac02e879723bd100e001805107fb0b8416f95e887f742647d88347211d006e6f58e10802b57a40898015003506b60018051064e0c8438187c100da0b7c0d6855701d10fde1f990a705b23be21f9c2cf05a23b321f8d14d23b20b44794429f84620a7a1f7c20112d90fb68a4834522d10f8e100809a87af332466a82d318f10f0e0ff906a877f1e0443f430784c20ca41834133870606a409941c38402070a1dcc6e70dc650821cdc26b02810e4e9199325277d0c7e3c0809a863b4a840a041338aea55ec924408d865a576c8a2808d08ba4bbc099424b86ce0812119d299105d038e071895e840f000c0068567076251d49ff83c30e0e1cdc399873503fe080c1c383cb065619420edc1ff25fd013e0c8804e8333179c309827d0c8105ee34082c482d3087c1024161924e46941688f12826b44c411982d11e050416022803f02c1040630086f681fb1b8c373876281b717ac20b8611117d02fe7908e9f068e3d7a052cfd722ee0d1c8d540a1a2b23d0c16690ec8133228c58e406181322a4c0db92f50a4e21c40309233062d026618b8ac90142087c50193ad264e2bb404c8526814332bc9938ac881332b243bd88f515462b8418e80fc80c3017c572831700be018404c80711525018602f809900c22a4a04cc05f159207a449193ad15da4ffc0c4819101b5018628d805f001a228c97a83af0b3621c4ac48adb28062b8456a85a109c61154202856507ce53bc18f83e124b21224222817b00c20e6a038c05f00e2081c475800d01324b4c0cc934714ae522445192f5118e30842cd88710f124ffc3908c0b0b5a1a8c0c4819126aa12d4082885c8133017c10388eb014a2b22038c071266a2b92038d2d30269017e02f809903ee01c4114821d14ae028459240718132017c0ed8a57017e01c46108169033d02fe04c805f136a2c9405f83bf033e04020edc09903ee017c0508b25017e07a4a20813b033e0e7460c8c210b3220d2050c8a30b32166c97a8c19181621c4a2f9403180102662d2831680bf017404c81db00bd0266aa081f7033e026410e80a1275a2d2a04cd54103ee067c001824b072604ec0f49441073a0ee42cc80992db218bc54143b9a75a31421c9cb4b2b461ca4461886f1f46580a125d54103b707dc10388eb0149040660581011841067e0fb819f0e6e50841c181a9139a15d4001878103b608040ff81dd2af2049caf1809a833f067c9938526833f51d40cf8c1883b7000c4e6878103b5082e95b8e2b1399076e39b838303522734977822b1c56080ca4b820906f218b41788392833f26d429383ad033e082c02d81b71649016e2ba85a303d20694a20862f0f16044c08b836703b603740ec8205070a126c02d8023083a05d43b087330f29082e29383ad033e0cd400189b50f025a5c1058b2503d251043c582f702260bac08b91b306ce4b14102420b8a4e0eb40cf8335040e092a0cfc229043a295c59281fd033e07941058c0a872b3cec20d8f4486ff19ec1864105820a224a1abd3ff05310c5e02e81f686234254182422b8aea06a41c192ef126a08aa12cc14307c507de0fb800284574e8c1ab41f7983a08ac12c8b4703d2151c53f8317074649340fb8c5284b3307412c92d315d1096660e825929c61fba12ccc1d04b24eb4629425984560dfc0d4873707ae344a115c527264e30720fbc1b103d2307497f96ad0a8e1dec1d98ae914fe28e45c68331100a5abc03d9179216a045c2708e3482d31e4405f8c1d28ea04d699a8c18817f020c02f8b24813f0d1c8d94083843a0174041879680bf07dc02e879728ea020c4a68b471686166404f805f142e000c4758098813f07dc02e879701062d1c04f8afd031605dc00192a10622091405f834b1006206c47583b8817f0ccc97d81a9072a0e0c104955b2165027ea3a8b430b324bbc09a40838aea1cfc2d181e9289206943c58b1702260bdc08b830105d600341b380dd25e208143ba81d9092e027c3bf877d0eb6092402d8003017e46640b487b7230228bc2318349217e42ec85b90b9006e020a0fbc229043a285c0fb887d1046000c47595b083ef08ac10e8b470f2e48cca3a8b4280eb203c03a88268087010c0fb825928cd0fae6ee8f431dd609bc7a9434f849a541c124834e87d3014480c41bd8d1634247b340f983ca06f2078c0f901e1098e131816109d21af2007c00f0b7d07c600781f087ab003c1ea43e3801e2f121e7c00f0b29015e0078056832f003c0cb43cd801e4d6206dc00f01b50f2e007942a8787003c31f43b1801e0ec2082c00f02090efe0078ad88777003c20a43b7801e2cca1d4c00f0b4d07ce00781f28743003cb0c42b9801e0ae21cdc00f2bdd06be00781ae871b003c326438b801e22ba1bbc00f071902d600780b486eb003ca1a436d801e4e6a1b3c00f26290d9600792ea86a7003c93440f5801e178a011c00f0045026e04d9283059e) (q (ReplayFast.packedGroup 6 0x4ffa0d7c19703d21cdc02b82990b3206bc4fb818111ea29443bd924301de226c280870b2756295ca318478835f5ab40cbc057141a1e8450693ff28ea05dca3989f6827304e414c8057032e14bc52c41978272062614c8a1300ad04e602b800d0272168cb56818914b20e8ca7b935f096a4c5c2cd872714de0e8453284bf11ea29da0c4c1e900ae1ca49d689f725fe07fc92188f501de045c52881890b5621c443a81bf10de295c3a394d30c561c2c9548535149a449419287d3143a0cacb2f41898aee166c52794ef149a54e425f889e827308bc09c8a0d275a286209cc05725b229649d292291186229c4fb405780ba000c52a832103d204e45408057062e139c52392b1043a07fc50093ff02120a6209cc05d275a295202bc05d06422954001800d0f1e015c14c8139043a042450041398f1e0174190800d02724bfc523805b0f9a280209cc78100ba0c8452a8003001a4bfc0cb8a47002e289202bc0570e424ffc3c188ad0322062410183cf05ee06ba07fc8e725b2239c0ef88f101fe232c28c83c70426234411a8901074625944708737027223ec1d8823994260a6209cc4c5027108d69d688e68427239c46a8213046a2402109c0ff11aa1e2c07781df11e204ec14c850111f6087447388cb06ee236410988e1002e000a109d24925de084cb654235ab46230c437813b1f460a620efc8e711aa23d499388e082730f1c1e486ab07fe124a07fc05d11ed039628d85212c11025ea8680970402025c02280e50a3614840ef819301ca025c11d82391b05025e02e851b012e4af411a823b05da162c246810701fe160c2a785510aa6151428a850b005e12cc09c86190cc104e62a28551012e146c95e823b046a162c246810701ca04e441d823b046a146c2c58097257a123408382ed0f2e04e604b851b257a04e2176c51b0b16123408380ff0de204e207fc0ff1926325c2338c94847703943bf8d8c846b08d411d87810a36025c95e877f05f108eeb11823581ca360c072851b0a42154c2a28235009254342354235aa1a08d42c5851b012e4af424680e508e6146c04b92bd19b235e46458c6719723604236841b03022b3211ac203008a146c04b92bd0472520411a4239849206b610081ac81cb0a6c124829b2a0e000c94c93d50a3e14841a085070886115c16880b6812f44940728239012e00fc001944b08e211d204bc5450a9e11243008445047608e4072809700064b0c95a870d0cb611d4846877f05d9115e6398c9b068e321a221ccc11b5e0d1c6b7438d9b3a32fc1a38d6c847708ec2c6858b0a3614842a785450092064c1c68449049e07fc0f9438d8a42146c024819301524f5211cc54f0a8a543466c844881cb153c2a280e52b0a543422440e58a9e151407294c70891039604b854f0a8a55e4221814f0006391c11c4097847614842a2838d008a09249608601012e03921c6c23b0b16147c2a78545091a512ca83803f08921a5c1c6440d825a10321f3cd1f1a42165a1f0cd091a0e165a1eaceb91d420d147544239840208e21d4c203064f080419340e581ca008a049c3670aea024a065c4b50196324419140ab80c602aa1d3c3a7153d0e7e1f0935517ae0f9c38e845701e9036e36380da804300340104017873e005a05ac00d0169015e34a8056871711c44a7422386c6488a0f8c3a907164bc40d282232462003c1ae81f085ef0bdc1ea41978656065a02bc72100ad1256124824d2a0e123a23ccb5317510406961944b020108fe41287f310da1fc43d9861300aa17ac20d826f0c82586c04240319c76463c88d919d0062035c20640818efa1e049629481007e4a64040828b054608fc8d38495258a520401f92990f02020414582a30efa08fc89291a108f2464a24ad2c5290200fc94c878101020a2c151877d1c7e08fe24a823f1cdd125689284951eb204b48969219081a480a24ac2d71ea63d0c16b8489887a3baa242cda91b4e165a241c829101d12066328c630b2d11fe6a892da88fb355c6ac859688f310f488e44779e020b2c7ac40818efa4b143c0808088eb322c4468d8288e715143f24047859601fc0238ef9087a371a238c2a1252911beb4d929f26ed11a60ff946088cb362c1a28d0888bb5a843a781dc862b0e1418a4455836205c2225c763179a1d82210c44b140d099e13384211f960d147ea44218686262a20fc421083d114e3c0877f02ad113e87f8ffd0692487210ad0af1f920d248b44173a8a21c0c0b98795042911362c995931f59112e96c8a1c888301b46b98d1f068a36e221fc05d04620c9a0b4c1e902d100861148020887701b418c43c5a0d20f1482944398b42128a21bcd751a420d146dd4435a35e5a5c216430586be0d74182442da1a63f8c1a491d4885706ac1da91f11fda0d2486f442994f23f5a12cc1ab23f5079e0ab81ff03cd055e0ab90cf04b2470a212c1ab076a47dc87483452371108621090e7068e431a210c3492c5d107e7ed8fb9068a3fba20ed1f721d20d247f8441992f2407a20ad0f7242e0d247fd425986923f7a0f7c5a300da0cec00c81ef270a2f92125c1e90495013e0068565009e0f84a7786f903fe062412c424b8f16087408b8113049504de35c84d3026d103e02e841525b2103c26e84c51421105e02e8afb25b22dca20ac4151822132452a441589ba1314528440f88161324190432f80ba) (ReplayFast.packedGroup 6 0x60c08c81890dba1bc43c78393072204ac0e9923f275a2d120c4c003065a0054034816b0226091408b811903321b6c37781a1031204ae3488ea12032406c80a82e105ba3d94095900683431ddc80f81f501364a7c1f3419980060cb400a806902d6044c12281170306046402e901f046207140e881f503121ddc04d82df05ba4a7c0cc8c5b10ae165ca688d0b070606aa0ccc24505be0b7494f8c5b0f720b042a881979a160df40d5418980060cb400a806902d6044c08b81190136000c196801500d205ac08981190f0607fc46b815682330914373869d0f02407c02e823103fe4e2408c4187801a0f341c1844a8307403c0ff81f50736341c94f83e111ae06f20a1c201201d045e0b58003002a0914101820108064064373901e82270054001816b048a044c08b90d7201e08040a08ec505c60b7486c909105c23dc409590d30de2437208bc16b002a000c122826a822723cc00a800303d205ac196832b070e4ac492183b311ea080417082e7022e044c1c883870e6e06c41be81e90b461e3c036831f0f1e0914a31872b241602cc3af87790277050c09d83f705a2061c845417791e60d041c383910362490c1d98737143d05ae19580030116093494c93d50a6a01a400a832d02330e4c14c810714922202045c34f0de21252034c05d25b2022c4a38949065a0c8400a8003048a4eb41d18b492cd61e3c1038819103620745a0880710224c7c401936902322a440778b150e620cd41aa878d247a0d341a583970c2e09540b587190e22060c034411983024f8a077c00306560e0c08c83b9038608cc0a0408b865a005c00a800303d20cb419580ef036a01ec045838707224ac40d89243076623d439b82e702260df41998201036a0e1c1c8873703d2168c122806d02ee206c9df41778f1e200c409834d0e16518c90582b10ef20e8c1cb8dcf05a2394a045c32b00060054077807b048a0c3c0c4839d05be0bac1d9966b103620743fd87f526d20a1c9f1862b02ee065c045896c832f0c3c34495070dd20b6c7b88125086906260018015048a0cac1d190d1252a3922077c00303d2005402e832b11e606241c383910362490c1d988f50e6e03bc1738adf06fa0ccc122805d074659ac40c881b10224f9c4018399069a15fc38585b128c62b4a0c4c8f3002a000c122805d06564eb41d18aeb0f1e08cc868900f05be08040a0878101f9046e0f4924305ce0b849588201076606c4195866903620dec39c800d08460f2c005831c8117080403a40158656000c08d805d065a289420b88f31542022c0f493ad074600545c795b1040207fc103881d17164da40c094dd014e3a5c5be8b6701ae490c1348b84811701741ce83b32b622d9c045881882370cb400b832b0312065c08d80ef00060c3c3e595f3264a500c91985ad096a131c5c08b79009e2e1a0cbc18901de4b64196800306560c3c21087cb15ea065c54283c1103e20843e4934b0c6616b457984c724ee2bda0cbd2d9032e21f441195f2832f48ac919940315ea2be4a2f8af283130cac001832d0312005c0cb92d9061e0f04410934b245616b457a84c718d62bda0cbc1e9042e490c0ff95f310424d2c915923328064c9c5b28b6329de2d820c4c39d06560cb496c830f002e1c041de84b509b2134c9268821269648cc0cb839d077a20849a59233103a4da440c931f001a0e9c92d8188832f2be41038afe83131e2c1d98a9916ca2d8c0dc8b6082fb441c8b382cd1eb905d637486f10135050e84b90f904fa386a09dcecd1d7a09f45fb4139a14a0b44765407582820fc445880752a1a266a03ac075027222c40a0813b02860b4488682e717963dea0a1cedd05124a649ea833725423cbc74a85c900160d1c1a08f16827701d421e8139828204e41689125229504e60a091251e4903563f9886d0fda20a420d860d0d1e066203ac8b10282453c79582372a1a44944cd91cd083617ac03a91e12532525c13882891fca448402a88250fda0354414817d101d01d689291cd0bd61c2c03a93d5066e4a84b63823c80eb106c13882892242184c07f86430e2e01d207fc41b110e222441487b30c1a035c01340dd8bd617a42f3920080e70aac0394083aaf20d643b440578efa0e3a00bc139002e079496c8a711479005e09c8057002e020c4fa8a3d0746284cb2e82990a96500452540838272005c505878b01de512402b813b0532046c18085991486140402f80dd1186231c041886f269611447d1952b1482292c3ea8a3e81bb04e400b8a0b0f1603bc09d829900ae512408d8a430a02017c006811702260d9c1758301147a0e74ad1878714961c9c06e878f0cae091ca31408380ae03bc46188c5118e21bc425934b1f4654e4a748a4b147e09a45204017802e4c9c5064017a846231c9a588c310de04e402b800d0106005c0d2821d0f16046c08b811302760d9c14c95c90fae2e9c53284bf14ed005e0418335075a508c4608813072e000c15f82371186202c43787cd0e6203fc50293f90e8e50a41aa81a10c261c54387886713ee1fb400b825a81071f340c48a7103c600340d2821d28921e2c2ba8301022e044c12583672666076406e803b0286515c0ba87d502e6020c02d4189a64e27da09cc0570272065c0c481af28ea08e20d7c3a325b227bc2a5810902ee0d5a0c4c139032e06fc0c441978272065c0d781bf83b6)))) (q (q (ReplayFast.packedGroup 6 0x195c05e807a8057010c37786db0dc600ac002832d002a005c00180b3009e0fbc0a0404f83d2003402e82df05c20ff410d94f1040202d4045848f091602f41f284590775010e0158005008601a404a804f0166035c0ff80cf0f82238a06bc005008601a404a804f016600ac20086f30f021a743bc869503de0f12067c005008601a404a804f0056000c10081ff077e0502059c00302360012027c8f3065a005400b805d06560e1c02788f5017901a6021800511e600ac00181e906561ba405983872562490c100806881671ba4021800511e600ac00181e90166033c958924304021b22059c015065a0cac05984791c9d033e37480050056000c92b84f9016a0ff44b640b583d2168c10081ff02820b7c17080cf0f82086c34585531ecd0256021800511e60cb400a832b00f6475c027c8f303d20cac1c3839124861cdc2b882ef044e1d82021c32b000a23cc378804f0dce00ac00180430f1e0e42021d1d301160804021408ba1a62fd48e9407b816611e46f7404f800a0cb400a801700ba022c02780bd04fe0252027c32d002a005c04584d3098e1bc400288f30656495c5b78ac3180a01ec0278c0f011f166414b408b8de20014479802b065a005400b805d00060cac5b982450116495c5f38c09009e305c3c7877d0722307c38b90da81170cb400a801700ba02f409b827f181100ae002800319b20caca83824900560b8403a81e9066e1724950800b02ed00ae124950719b2141c0f4924300ea1e2c1c34005865a005400b805d00060cac00286a30dae0b8c17482ef0dba1b7c35d86db00560914045808f024a2f9c089824d252a09241f5408fa1ee0a3494a80de81173e547bb8f7f05a20924744402b80ba2dcc578820f16dd001600a805d00060cac0158005011609145b98b770a5e2dc2045c08b00560014047832d002a005c06b805d0006044c37380b5025603d43948b232cfe305a06bc0151836035c05a820104061e0407740d780ba005460f8b27065a005c00180d7181a1a740fe812a81af035c2698eca811f0014045832d002a005c02e80030dd21bc405a808f164e307c76a80d7181a07f41c7408f8056022c00a808f0dfe03d60d9872925ba2c8205ac2010169023e015808b002a01741958417182e023c00a805d16460cb400b832b082e00ac60b8293158e0ebc045800501ea1c5c37786e9000603f407c83df05be326207cc05d01f20b7c94f901121ce07d47b340fd8006342c16f817481f306a40a0816d05ca0da409d81d50ac210bc5ff863d214e0fcc87c408f802a017459186f10e2e000c12281fb22121ddc1f3808f08f6302207ac389076a06ac86840b5a032010e1018402800b00ac00a805d000a305c001832b065a022c07a80fd048a005c0b5870b016a405426c84d317fa1f54083400580060cac1968015011600ac07a80fd048a05ac38580b5201e3324663878f01f211bc34e8779000a010c077c3f92ba902d63c7832d002e0174118820103fe15d4077842b016a0ed40d581d11d8e04bc70a416b8f1e000c195832d002a022c01580f501fa091402e8187046203bc1da81ab21a205ac87341878f1e403c80e816b8eaa089a089c05d21ee437480f82310402074476a812f1c3d03f65b8878f00ba2dcc00b80fd0de6044c32b8b6b09b243da07ed57515e2557434c87810d2a079407e818726862a6a089c05d16e61664578800d0de6195c327864516d6136499b887110220dd4aae878303ca1c2c1cc8343290903d637886ef0dd200ac045805d065a000c07a824502261ddc0b594210462407a0b5c1ab076a342c6869011040207d4b0b816c823343fc84d827d1c3d044e00182450de21bbc3748015065a0cac3b180f98f06161c2c6876d01f206ac1da833d202207fc20f40f980ba0e0c39b823128c60fa4059847901d2309a07ac6f10dde12d400a805d06562dcc5788b71174e21c494280f50e161d8c0db896916be0e0c54d40f5802a0cac02e8b730de24ed454d80ef036e2d7a015c207005501ae3b0806b0ec502f6b6984d9056900ae045802b002a0174001832b017a09145b98b7715e215f49a281b316be4ecc54d40bd8656000c00a808b005602f41358112817b146c15d82df05ba4a7c05e82451a1243440d5837311ae03b613682c0817b2ddc07c8af080af1e0402b402b86560e449c6832b000602f41c883890a360cb400680ed1c1e182401587810eee1df438e80f52ae21a1ca33809a81db0cac1c8818d05ba0b7c1958003017a0e442b483890a360cb400a800d04ca00ac3c087770efa1c7407a82c30d0a03b408c855710ae03a409fc1f5071d03b638e800d072215a41328389005603d434287770f020d0494587b9027e08149f780ed073e09d209fc3910402074464c8c5d2ab902f61c880bd0711022e0b5832b00060cb409f82492a0e022c0288224827f05ac001832b066e1724950800b04924a649ea9295049a3364121832d002a005c1a0808b027e06840c1413f80ba1bc43c78447109a068c09f84088347111c09b80d7072a385a0d0c32b00060cdc2e492a100160d04124950725324f540ccc0bf05a2487c0c4d1c1068e40020c1d1491f920d1c8b4416b8656141a0a1c9751d3904661c481a30721045e118906520c2409c21e8dfe8227050c0a0406985c2026a00ac117022605ac03480150006091496c832d0656) (ReplayFast.packedGroup 6 0x2dba058caf115fa02c457b4101820223ac08290f921de1b0c87d4105820a1b2c3639100820b43c436090f28203437c87090e51ee612448f6840b00e22cf2076c74d0eea000c3c7838105ba0b7c06783310efe1d74000815302b60564076837d259601b42b08c9918b65582076c3810ea6154c2ac836101ea141c226401b80360fec13e90fd1f7a0d1c86540cf8aba153c2aa837d017b4a7c076409f8aea069422e404183560ed44cc40018002000a008c2290316109a003c44d04060f52000c77d0082531c100820300021a2c3ad8011000e0aa40d193ed0359004602094c70002080c133809f0d120b544bf897d0406004204fc041298e080c000877f1ae2110c008c0e90022027c3db40418002010412f8cd901020adc0bb898f05ae1dfc11e40418efe1df4067804100021a2c05e80f101d6063413340cf80ba05243768c6d028101060008041017a033c3a88319035e03d60fc81be819f02f437681f90f5a1df43ba843b2c2d02f6376805d18d90106000877d01e21dd4010d29f0179007e09880f5059a0b648b1401181d603a48c040078dda0aa4198400180ba000437687970e961d6c3ba806d000e1f0494f95e30ab203b2003c00100ba1bb400187970eb61d640de877f000e0aac194801102664adc0d0401180ba08c44b64007800201743768cd90f2e1d6c3be80070b92588400840078efe0004376805d0f2e000c3ba8cd9012a001c3ad877d00230c9c02e80010dda1e5c3bf800319b21d6c0a04007800e01b43be800d02de588410181f903fe17442eb83df0cc614e4008801f283e51dc02581b704a613ec230401fab520644219835b02bd004670c8338800f01b43ad8759001a00841db8229256e0f7c92481a904ad0006008804100021d2c3ac81bd0efe0174001878f0f7a04a4300957925264b0c14792b50266002c325865d053e0d042eb800704e624ec181400780160d042eb812900ba4a4c099829f000e244c0368171003e041418382630872142a00fc11108220cbc1b8819d028e34e400f8da280031dfc02e879700061bac36c87bd020209cc0228000808300440de877f00ba1d6c3cb80030db2097c18281ab076a1ff2008c01125120332008c003002204743bf81bd25964a7c3ba877d00da01742cb8041036a053c0618195017a09140e08197019d053e02e8003023a1dfc0de92cb002201040da877500da4a7c2cb85a10f821df4162817b0bae58840ca8201029e362c68483491975053e3ad819706be0e449f683f48023004400992f2823b173c2e8883280831dd40368003253e165c2d0855700b2214c3e0877d259606f43bf805d023a073c3cb8cf7065e198c157804104060702020c05d25d210b4020814f12ad073e2ab855900061df4375878f0cca09840e7837b075200020e7c2ad08d234fc100819581d606540e2c349042104762d0800310a61f043be92cb037a071436c878f0cca09840e7819706220c2c161811c839f155c2ac837b0002080cac1843e838b168402e8cf7065e144c6be41bd8b4607a40de81c500da06fe3ba9616837b06fc3ad874b0eb21d440f485a30dda1dd403684550c3a1584416806d19b2168c198877b0cba4adc19d81bd002610420e2c1bf0eb61d443bf81c5075205220e2c0030c0206fc3ad877f038906fe0f485a30efe01743cb80030eea1bb40368597253e06fc3de8601038b4b0445841bf8b4607a40368597253e097c071401b803637ac72283491bd906f602e8597154e1274191842c83730694b5941b7891e189c2aa8405294106d632e96a683671af42d083db0b2d05c61b78170836308f40bb82d7131d043608688bc82ef05dc74a41af88ca35a20d6c75b2c85068e376875b2d0d06860ee967102e1066e024824f018a1d840e7819283130c3c3d2818908ee3d6404091250342066c7a192c30c023d4c7988471051612246ee4189861e0b5c16491650102487c0d18049265a06220d1c2d7224a480c96192a10c0248648f18471051639bc206912c833701240cd41a1a5424f540cdd32d017d065e1ae83b4821b04342bd418d92f60d1caeb82d71f7d061e48d8fc482ef3cbc1a38f1682eb3c6c76d843d1b95014e8928f131eae3d0479784711bb6097c7a8843d1dd20bd41798f5b00a63a1a0b5d16d222638c421e9170827746947e9834722e504e61a8825c825f4494040812b025e246c16589751e7a00dc45884711bae04dc7728279047e097c7a7413786be0a2c0b2412f810204ac8928efb124e3a441a38eef116211c409792b502ca0d7c023412f85460a2c023412b85920b5c07e41258b2e0f9c1a48cc2824706640c140ef8c2a03bc16c813881f30b6407c411b81f20b348b183491f8d03fe20d861301fe190a07ed16301fa3f1c0ff896081fb44948ab8347229e451c2388e2d01fa4ad40b2915d06a20d7c037910f0227209c309827d25a2556207ec03304e20a8c145829b22ba08fc88740f981ea0d2474e82cf1d2103d677f82cf1ead03be7658f47059e3bda06fc59f2b15015e001949703fe080c02b40d78aa6065a067d561191d02f6101810b033502d60028972816705740918016812b0014198408b840606b203dc575070a0c4a034c31b002d013e3a688b880870af48b4402b9ea63b5413b8eea802b0f8c0444005800a0cb400a801700ba0cac47980430dde00ac1c3839111ea)) (q (ReplayFast.packedGroup 6 0x24c0c281f9000201ec2ba801f0eca020c101800d06ca1e041618148803f028c000807b070a003402e87330e6e0cfc0018377033e0e2c034801f02790086006838503fe024c0fc800100f615d401082ab00e61d8c00fc71f003d0086006838503fe024c000807b0aea2da42e193cf06ea0d9422f81f2803f155c2a8800d079a0dd495d401b801a024400d400b870a002a00dc1ab1862005a005d449035600048e5400780c60ce4531821926990006001877f0efa0004003800b003607fc10080e3125a039c949807506a244942388137003e008401482d1226e01fc89d8e2704fa009a014ced902ce3c347848dc9004f015406a947080430b5c023401fa24a007c095827b1e9e3cf46eb8ee5006e08fa00fc0311e1d006e00381ff0016001c3bf87750efa000400d9125259614d494f8507040207d42468271036211c4145801f0b2e008409d80ed0286033c2428d29025a00b2010c1b108e2449401082d700a604141a38c74804311f4240847f087a349200fc44308ae0e3416b846d0612041a00dc00b000e1dfc3ba877d253e08040fa819501d6165c0e2806d12fd002e002801b253e001c0fa81ff0eea0174005950d012e141c2cb83290b46156407b87ac8017001c0fa877500364a7c02c81ff00161df4000843b0d1602f43e093970f59006e003820100161dfc00080748017006c005800700ba00141948231070a1e5a00dc007043a0014003821f03fe002c153800100ba1e5c1c093ff0036005c5d6805d2be6206498f801f28462ae200fc05d0f9a04245f8401b802e006c03087cd0a4d006e02e81c9003648cc438931f01f648cc43a936910e24c7c26e9305011e01f405381810e221c6403c8bd5130a03840dd83d10a821e1422387ff0d4a1aa4231829480372724562400b800e02540aa815102b6047c187877f0efa000411481ff043e0e1c1c8878f0162006c08d801f224a4a8419b800b0b9217941a08143019e03b407e80bb04423fd48de83472421007e87c804506be00a200dc39127fe007c24a80f90035007e00f868f020e1024919859910fa208c1e08098803f01740fb88eb00e20acc51a8b24803703bc0c783f7003e0d1c365909f11d60d740b64007804e00cc010801b000e0ca41c3839101620142003c02100660ca400380dd0efe000403a8507201d006e0a08021005e001c01980dd0eea1df4006800105c21e2c0278205033a07b40f580cd017a0db42e3832905ba0b7c0eb8a7d0036557c20f404f80424a7c01787750a72013c00287ac809f00bc3ba929f0a72155c0fc805900420b843c5800700661dfc3be8001009e1d9c05893d52ada0ed464c404b85364f52010c02700a21df40138007004200043bf877501ba00bc0ce804b02520b5c10281ed2bda00fc0198085224a4b2c0b5940f0755012e33e8101017a0b5c1334021800e0374013877f0eea012c010867c809707e400380330efe1dd49ea8049009611c4051811d1161012e0248007006605740a080c92bd900be003803301ba1dfc00685210b1e0814017810b01ca4f5402480f5057100be003858f040a160c28d85210a9e15442a985450066047c06e80270002025c0178c7b1a22341c65282d105fa02e405b8c5902be2ed417186f11a1e346402586c100be064a07ac0a32529039e0978161026a0d1c0c3400781a600cc06e80270eea1df402880f50186039caf680068067009c3be803301fe014406182032d6e113207fc03301ba009c3ba80f580a24b2c3f38cc9253e09b2019c0270eea000401980f501fe025414d950d03ae0a24892805d040a07a408b40ff80a24b2c04a829b012e489c16082df291e55ca07ac0dd004e1dd43be8051198e332405e80f5089900ce3bf8651006600043be87750efe009c06e8131224a4f541388eb31d5e0904238828b1b8203fc751414180a2009a019c0010efa1dd43bf802701ba04c40a093d504e2449416b9049208a00cc1208471051637f411f902282831dfc32841318262194416b80512596529c2434131820201449658eb91d520d1c7454129a59605dc23891250a0e0814138828b00a607b4af68025020a0d1c74d8e8f1d3208fc6df410582ea3c72080ced318fa042c33e8e8d068e02f476140dd8efa1dfc01382d902021b9412180dd040a033494483d481bb1df43bf802702021b9416c80dd00da31e407a40dd8efa03740824101859e04a44b082d500da080c201810082530b5412182030806099a082c0f5193a0d146444101840603a465b83491ac1037664383451935021616e822c809f028c0278314808b011404291bf06863ffa042c349068a3f72022d1031f7e0d1c8664027804e1dfc3be908519d633a480c83491f5203d461740278efe1dd43be8001224a04041389081210a33ac674907701ba419c14d82a10516381c8148027008a00b408f946708c609ba016c055083600b40bc8084804f381c75a8105004d047694f95ed00b21c1ca3b40ff805a08fa013c41b01fe009c38b84830f5d0446016841b00aa1fac12e4105a0963ad40968e0682030cdc2e4824927aa141c301877f0efa211ca5a908481db48047f98347237500a670d90f1212e00a47df40cf9cda37c41a38e4281631dfc3ba878f07060e043a68001061e000c16e833105be0b8417180cf01da12c408f85071b620404122841701624b640388a9b03c2) (q (ReplayFast.packedGroup 6 0x2400780130536005eb64801e801f00240008201001d004e014825f224a1c2c00380090002004c00d92932d9204dc012835104e200ac0168031006a17d400b915f0592468201ac0070012000471782c91c7d005e20d811104ba005c3f6882907b900c6004800122220b2488e402d801200048ac82c9232500ae6ee8e9f1e863d4c775811300dd00a610180490096006a013c08b243d008610084188033000401040138012000400c4011800e000470f8df5069239ca007d4e70111001e0008007001e0804835400f805a001c014400b801200048b4921f059646aa003c00f000e052c0a6968900060024000903d004e407a003c00f040200040058011000e33cc67a803b00560d8c00983910eae02aa009c013001d00ae0089697000d009e1639050800f003c10080012d12001c8ef400b801e08040089689000e0004005817323bd002e00580270712071c0ea800f04025a2401d80070002407c8ef8cf319ea0d7c1b18063205a158405784130862101421790832a9e41fc7b6840f0bd9009e007820100275a240048001054e40f4828901f058e000a008c00f04020004003800f2d121062007c007005a000401b8011007e55e401383590b9202fc00780130721003e00784a52a7d004e016800100550046016800700023a7c0048ed506923d7c18f802d000e00440008e9f1daa0d247af8035006e004c015c1d11d75004e00980011daa0e1c758835106be3d4c775802b0c2619c4a604013801200040874007839a001c10180370721001e101802d0062015c0e68001006e0e1c39b80072bca3b54abc85030026066a003c737039a0dac01e8361283e159c00340378012000415382a1021d00c60008203194100b60168002805f00240008042805b0004016800901a6026c08a8037006202541538781005e21fc16681ff203d00de018802d01a600240008003022a0aac04a4033870e002c1c44031805a034c0048001000604540aa8066805f002400090af07da08540b7915105fa181c11180c4805b5434069803f0006006ea25801a805300047984027854255aa00dc009000206248d383a51e2900660c180bf0592029200bc635050204b417d40098012000a006c001001a21fa004c019002e0b8416f80010f021de416e960b05c60024a25801b08820dfa00dc01b03fe005cb058009289600643bc82df00024a7c17080270f0200a4194843701be03643e04029802e582c004944b00321de416f8001253e0b84013969b07ce3654122955e8037005cb058009289600643bc82df253e0b8416e87812d3600a423780011b760f9c1a48cc4802f000400d878311ae079c000801b0b0e1e0c2c680e900320b848928507053a336414d80168037006417082e3253e01743bb802d04a24a6400d828906520a6c00282df139e032c013837303564712016c77700320b8494f8001005a0b7c101820103f60b74014958e804f168c0f48026805b00041e9801900ae000416f929f05c20b740148777027e165a014c5530aa201b41be96af0356035c65e83431ad5006600080190f0202040148126803300a4000929f005a5a6cb0587790012512c00c802f05fe165a017c06d12fe115c1698266803300a494f802d2d36582c0648009289600c40ff80190ef200bc21d83d70b2d00c63bc805926ae215c0ff83d6805f07fc17e80b2805b00043c1961f0192002446b8029005a4b0c30091250002062478a91a7230a3e248d0919308e22f2c71f402d800203ac078897b068e04847e040298002030cb0f80291bc61e0a014c2030402378c0408d3f0402020420340278976086a00dd29f224a013424680c32bd9005e8ee91cf23c63e347988bcb1c9d00460008f211daa0d0c74f400f80160004035400d86ba055a005c0110016006c3bb87810aea003c0d4838308ba003400181c300da05240e080bc8023002c00d800f001a1c0c0e18133012a0554301400f801a5a5c00d400d8036002c94c8003001e006c00887550016003400087810e3e1c6c01381cb016a005a013c01b0f02002c00780950ca2006c1018086802f025400091990851003e00d871f00160cdc2ba801b00220e0c0078001015a015c12c400f801a0ed402b800e8023005c2ba800d03e2000400881ab076a472a008c017002200342ba8229034e0d4c1db80010e6e08aca10820925de06a41bc808d06ce001408182f101a2058c2c5858500ed005e01380050aea000400d800b0052092404f845d0e9e005c0d481ab076a0a12014c00111c6000c10181ff00361e0432840278016000404a91992309008e000844f023221441a482831be9008684d8349225d007e12480012a0e4f54091401b801600044e68003003606ac1da801f2a0e141c124816527aa06648aa401f800227341da81ab084a082c20e401b8002003410e805a801715d400083850036002c3b193cf03ba0a9443f400b803e04cc00d8575070a4bc41da800a803f0e142ba801b25e2000402e80a30152007c2ab85a101e6144c1978da4803f00041c5801b070a15d4978801f05565084010401f8002000c1c5801b245e003404e8353015201ec1c283650f021ddc38d801f117a5784a9b810d00460b2c4b780b701810086b4b8040803f15d419e83410f721cdc22d817e80370e142ba81ff0406008400f813316d214b40dc801a803f0084006838503fe) (ReplayFast.packedGroup 4 0x60014003800b001200040068005000e002c000802f04024222005c009001629f414d860b002d002e0058009000202048d5916905923d7a005c001258a0924a738027001500363c08014800f000c004800122a200148f3878123c6007416792c521b90016000800500060034007887b000e461416482cb0f85001e000887b000e3364004800100ea478c0458248800f000443d8cd9224a1c2c00395070512393c8918fe9239e57448ee8347101e46d4413929325a204e2007c00500020f0a006c00900024542002c0030e160004007800504060082002c0010e16003c220800900ba0454033809b07b207fc0fa877908a60044092800504e20a44154844f0bd2004c006817d0032105400d8463252209bc050401b8002002404d81150dae001c02e8065295a181419e80a1088e0d44106811080331b5c0ad948d2c1900360ff800100120454002829100260aa422782710022026c229877903ea0f64220805d0d46003406384150dd2056c28894ad09421e541bf4013800200647e1400d800200241ec809b0882118ca469291082a028401c80da800b000400483d9013611040fa867703fe114c3bc8115000e0254019822902d20514006835f06c20d8c1c8841d2abe008c002830d0ebe18640d9400f8e16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35357 : (runProg 6 (evenMask 217) (s35357,get4 s35357 0) p35357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h44 h63 h64 h78 h87 h90 h94 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z7289 u64 64),(R u1 Z3 1)⟩,⟨(R u94 (R u78 Z711 78) 94),Z4746,Z7828,(R u94 (R u78 Z711 78) 94)⟩,⟨(R u43 Z1802 43),(R Z5757 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2552 113),(R Z6771 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z161,Z3767,(R Z7388 u16 16),Z161⟩,⟨Z1002,Z4895,Z1002,Z1002⟩,⟨Z1979,Z6052,Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z6895,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z4039,Z7483,Z328⟩,⟨(R u87 Z1194 87),(R Z5210 u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2091,Z6304,Z2091,Z2091⟩,⟨(R u49 Z2902 49),(R Z6970 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4358 u86 86),(R Z7649 u28 28),(R u26 Z475 26)⟩,⟨Z1448,Z5390,Z1448,Z1448⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6550 u28 28),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7108 u28 28),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7307 u16 16),(R u65 Z32 65)⟩,⟨(R u78 Z807 78),Z4792,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1859 u44 44),(R Z5783 u96 96),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2613 113),Z6794,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z183,Z3829,(R Z7413 u28 28),Z183⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨Z2026,(R Z6100 u64 64),Z2026,Z2026⟩,⟨(R Z2783 u86 86),(R Z6917 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z354,Z4105,(R Z7527 u28 28),Z354⟩,⟨Z1220,(R Z5271 u96 96),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2984 126),(R Z6991 u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4554 u96 96),(R Z7681 u64 64),(R u43 Z532 43)⟩,⟨(R u29 Z1575 29),(R (R Z5464 u86 86) u96 96),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6658,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R (R Z7178 u16 16) u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R Z7333 u16 16) u28 28),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4841,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,Z5823,Z1883,Z1883⟩,⟨Z2651,Z6833,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z225 65),Z3882,Z7432,(R u65 Z225 65)⟩,⟨(R Z1065 u23 23),(R Z5013 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2055,Z6218,Z2055,Z2055⟩,⟨Z2841,Z6934,Z2841,Z2841⟩⟩,⟨⟨Z385,Z4229,Z7576,Z385⟩,⟨(R (R Z1305 u90 90) u93 93),Z5298,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2224 43),Z6442,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7020,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4600,(R Z7729 u64 64),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5485 u86 86),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R Z6715 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,(R Z7201 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R (R Z7355 u16 16) u28 28),(R u65 Z115 65)⟩,⟨(R u87 Z967 87),Z4871,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1939,Z5981,Z1939,Z1939⟩,⟨Z2676,Z6871,Z2676,Z2676⟩⟩,⟨⟨(R Z273 u14 14),Z4003,Z7463,(R Z273 u14 14)⟩,⟨(R u87 Z1177 87),Z5038,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2073,(R Z6264 u16 16),Z2073,Z2073⟩,⟨Z2877,Z6953,Z2877,Z2877⟩⟩,⟨⟨Z402,Z4304,Z7627,Z402⟩,⟨Z1389,Z5354,Z1389,Z1389⟩,⟨(R u107 Z2241 107),Z6488,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3099,(R Z7037 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z617,Z4682,(R Z7764 u28 28),Z617⟩,⟨Z1768,Z5676,Z1768,Z1768⟩,⟨(R u113 Z2520 113),Z6736,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3465,(R Z7249 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z7294 u16 16),(R u65 Z20 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4769 u86 86),Z7834,(R (R Z746 u16 16) u47 47)⟩,⟨(R u107 Z1819 107),(R Z5763 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z166,Z3799,(R (R Z7397 u16 16) u64 64),Z166⟩,⟨Z1016,(R Z4927 u96 96),Z1016,Z1016⟩,⟨(R Z1991 u110 110),Z6060,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2734,(R Z6900 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z332 87),(R Z4064 u86 86),(R Z7488 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1198 87),(R Z5215 u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2095,(R Z6312 u28 28),Z2095,Z2095⟩,⟨Z2942,Z6975,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z492 78),(R Z4476 u96 96),Z7663,(R u78 Z492 78)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5399,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2321 109),(R Z6562 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7117 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7316 u16 16),(R u1 Z37 1)⟩,⟨(R u78 Z814 78),Z4796,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1866,Z5792,Z1866,Z1866⟩,⟨Z2626,(R Z6808 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z187,Z3858,Z7419,Z187⟩,⟨Z1033,(R Z4957 u86 86),Z1033,Z1033⟩,⟨Z2038,(R Z6169 u16 16),Z2038,Z2038⟩,⟨(R u63 Z2792 63),(R Z6921 u16 16),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z360,Z4110,Z7553,Z360⟩,⟨(R u87 Z1233 87),Z5278,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2177 u44 44),Z6388,(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z6996 u28 28),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4562 u96 96),(R Z7686 u64 64),(R u107 Z548 107)⟩,⟨(R u63 Z1582 63),(R (R Z5468 u86 86) u96 96),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6676,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨Z3337,(R Z7184 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R Z7338 u16 16),(R u65 Z69 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4845,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1887,Z5832,Z1887,Z1887⟩,⟨Z2661,(R Z6840 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3886,Z7437,(R u65 Z232 65)⟩,⟨Z1098,(R Z5017 u96 96),Z1098,Z1098⟩,⟨Z2059,(R Z6236 u16 16),Z2059,Z2059⟩,⟨Z2847,Z6939,Z2847,Z2847⟩⟩,⟨⟨Z389,Z4235,(R Z7587 u64 64),Z389⟩,⟨(R u26 Z1327 26),Z5304,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2228 107),(R Z6454 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7024,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z602,Z4624,(R Z7744 u28 28),Z602⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5494 u86 86),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),Z6719,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7226 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R (R Z7360 u16 16) u28 28),(R u65 Z125 65)⟩,⟨(R u87 Z979 87),Z4877,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,Z6006,Z1956,Z1956⟩,⟨Z2680,(R Z6877 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z288 78),(R Z4012 u96 96),(R Z7467 u64 64),(R u78 Z288 78)⟩,⟨(R u87 Z1181 87),Z5047,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2079,(R Z6278 u16 16),Z2079,Z2079⟩,⟨Z2882,Z6957,Z2882,Z2882⟩⟩,⟨⟨Z406,(R (R Z4330 u86 86) u96 96),(R Z7632 u64 64),Z406⟩,⟨Z1393,Z5359,Z1393,Z1393⟩,⟨(R u107 Z2272 107),(R Z6496 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3103,(R (R Z7058 u16 16) u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4700,Z7798,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,Z5684,Z1772,Z1772⟩,⟨(R u49 Z2524 49),(R Z6748 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7256 u28 28) u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7299 u16 16),(R u65 Z24 65)⟩,⟨(R Z750 u47 47),Z4777,Z7838,(R Z750 u47 47)⟩,⟨Z1833,(R Z5769 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6782,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,Z3811,(R Z7401 u28 28),Z174⟩,⟨Z1020,Z4932,Z1020,Z1020⟩,⟨Z2006,Z6072,Z2006,Z2006⟩,⟨(R Z2755 u62 62),Z6904,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u87 Z336 87),Z4086,(R Z7500 u64 64),(R u87 Z336 87)⟩,⟨Z1212,(R Z5219 u86 86),Z1212,Z1212⟩,⟨Z2099,Z6330,Z2099,Z2099⟩,⟨(R u26 Z2956 26),Z6979,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u78 Z503 78),Z4490,Z7670,(R u78 Z503 78)⟩,⟨(R (R Z1465 u90 90) u96 96),Z5412,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3302 126),Z7159,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7321 u16 16),(R u1 Z41 1)⟩,⟨(R Z828 u96 96),(R Z4805 u86 86),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1873,Z5799,Z1873,Z1873⟩,⟨Z2640,Z6818,Z2640,Z2640⟩⟩,⟨⟨Z191,Z3862,Z7423,Z191⟩,⟨Z1037,(R Z4961 u86 86),Z1037,Z1037⟩,⟨Z2047,Z6176,Z2047,Z2047⟩,⟨(R Z2810 u23 23),(R Z6926 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z372,(R Z4196 u86 86),Z7567,Z372⟩,⟨(R (R Z1253 u86 86) u96 96),Z5285,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R Z2203 u110 110),Z6406,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7000 u28 28) u64 64),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4570 u96 96),(R Z7693 u28 28),(R u107 Z557 107)⟩,⟨(R u63 Z1591 63),(R Z5474 u86 86),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2479,Z6696,Z2479,Z2479⟩,⟨Z3353,Z7188,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R (R Z7342 u16 16) u64 64),Z88⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4861 u96 96),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u45 Z1892 45),Z5857,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,Z6857,Z2666,Z2666⟩⟩,⟨⟨Z244,Z3975,(R Z7445 u28 28),Z244⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨Z2063,(R Z6244 u16 16),Z2063,Z2063⟩,⟨(R Z2864 u64 64),Z6943,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z393,Z4242,(R (R Z7596 u28 28) u64 64),Z393⟩,⟨Z1360,(R Z5318 u86 86),Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z6468,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3089,Z7029,Z3089,Z3089⟩⟩,⟨⟨Z608,Z4652,(R Z7754 u28 28),Z608⟩,⟨Z1731,(R Z5500 u86 86),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6724,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,Z7233,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R Z7374 u16 16),Z139⟩,⟨Z989,Z4883,Z989,Z989⟩,⟨Z1965,(R Z6028 u64 64),Z1965,Z1965⟩,⟨(R u49 Z2694 49),(R Z6882 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z302,Z4023,Z7475,Z302⟩,⟨(R u87 Z1185 87),(R Z5198 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2083,(R (R Z6289 u16 16) u64 64),Z2083,Z2083⟩,⟨Z2886,(R Z6961 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),(R Z4337 u86 86),Z7638,(R u65 Z446 65)⟩,⟨Z1399,(R Z5376 u96 96),Z1399,Z1399⟩,⟨(R u107 Z2276 107),Z6520,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3185 126),(R Z7072 u28 28),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4735,Z7806,(R u109 Z659 109)⟩,⟨Z1778,Z5693,Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z6760,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,(R Z7271 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7303 u16 16),(R u65 Z28 65)⟩,⟨Z775,Z4781,(R Z7845 u64 64),Z775⟩,⟨Z1850,(R Z5775 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6788,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,Z3821,Z7409,Z178⟩,⟨Z1025,Z4940,Z1025,Z1025⟩,⟨(R Z2021 u47 47),Z6088,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u126 Z2771 126),Z6910,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z344,Z4098,Z7507,Z344⟩,⟨Z1216,Z5255,Z1216,Z1216⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6338,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u26 Z2966 26),Z6984,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u43 Z519 43),Z4498,Z7676,(R u43 Z519 43)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),(R Z5447 u86 86),(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u45 Z2330 45),Z6634,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,(R Z7174 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R Z7328 u16 16),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4809 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z5817,Z1879,Z1879⟩,⟨Z2646,Z6824,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z195 1),Z3868,Z7428,(R u1 Z195 1)⟩,⟨Z1041,Z4997,Z1041,Z1041⟩,⟨Z2051,(R Z6194 u28 28),Z2051,Z2051⟩,⟨(R u87 Z2820 87),(R Z6930 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4216 u96 96),Z7572,(R Z379 u16 16)⟩,⟨Z1296,Z5289,Z1296,Z1296⟩,⟨(R u43 Z2217 43),Z6428,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3041 107),(R Z7015 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4578 u96 96),(R Z7711 u64 64),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5478 u86 86),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R Z2483 u110 110),(R Z6710 u64 64),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3373,Z7194,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R Z7349 u16 16),(R u1 Z99 1)⟩,⟨(R Z958 u23 23),(R Z4865 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1925 109),Z5970,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2672,Z6865,Z2672,Z2672⟩⟩,⟨⟨(R Z268 u14 14),Z3987,(R Z7450 u28 28),(R Z268 u14 14)⟩,⟨Z1114,Z5030,Z1114,Z1114⟩,⟨Z2067,(R Z6252 u16 16),Z2067,Z2067⟩,⟨Z2871,Z6947,Z2871,Z2871⟩⟩,⟨⟨Z398,(R Z4274 u96 96),(R Z7617 u64 64),Z398⟩,⟨(R Z1383 u28 28),(R Z5322 u86 86),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2237 107),Z6476,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3095,(R Z7033 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z613,Z4674,(R Z7759 u28 28),Z613⟩,⟨Z1746,(R Z5665 u96 96),Z1746,Z1746⟩,⟨(R u113 Z2516 113),Z6728,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,(R Z7238 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3762,(R (R Z7382 u16 16) u64 64),Z152⟩,⟨Z995,Z4889,Z995,Z995⟩,⟨Z1972,(R Z6040 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6886,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z309,Z4032,Z7479,Z309⟩,⟨(R u87 Z1189 87),Z5202,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2087,Z6298,Z2087,Z2087⟩,⟨Z2890,Z6966,Z2890,Z2890⟩⟩,⟨⟨(R u26 Z462 26),(R Z4350 u86 86),(R Z7644 u28 28),(R u26 Z462 26)⟩,⟨Z1410,Z5383,Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R Z6542 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z7095,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4742,Z7819,(R u94 (R u78 Z703 78) 94)⟩,⟨Z1782,(R Z5753 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6765 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3524,Z7281,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R Z7291 u64 64),(R u1 Z8 1)⟩,⟨(R u94 (R u78 Z714 78) 94),Z4747,(R Z7829 u64 64),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1807,(R Z5758 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z6773 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z163,Z3773,(R (R Z7391 u16 16) u64 64),Z163⟩,⟨Z1005,Z4898,Z1005,Z1005⟩,⟨Z1982,Z6053,Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z6897,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4040,Z7484,(R u87 Z329 87)⟩,⟨(R u87 Z1195 87),(R (R Z5212 u86 86) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2092,Z6306,Z2092,Z2092⟩,⟨(R u113 Z2928 113),Z6971,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4360 u86 86),(R Z7650 u28 28),(R u26 Z479 26)⟩,⟨Z1449,Z5391,Z1449,Z1449⟩,⟨(R u109 Z2318 109),(R Z6554 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7111,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7308 u16 16),(R u65 Z34 65)⟩,⟨Z808,Z4793,Z808,Z808⟩,⟨(R Z1861 u44 44),Z5789,(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z184,Z3830,Z7415,Z184⟩,⟨Z1030,Z4948,Z1030,Z1030⟩,⟨Z2028,(R Z6108 u16 16),Z2028,Z2028⟩,⟨Z2787,(R Z6918 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4106,(R (R Z7530 u28 28) u64 64),Z356⟩,⟨Z1221,(R Z5272 u96 96),Z1221,Z1221⟩,⟨Z2155,Z6350,Z2155,Z2155⟩,⟨(R u126 Z2989 126),(R Z6993 u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4556 u96 96),Z7682,(R u107 Z542 107)⟩,⟨(R u63 (R u29 Z1576 29) 63),(R (R Z5465 u86 86) u96 96),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6660,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,(R Z7180 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7335 u16 16),(R u65 Z66 65)⟩,⟨Z883,Z4842,Z883,Z883⟩,⟨Z1884,Z5824,Z1884,Z1884⟩,⟨Z2652,Z6835,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R Z7433 u64 64),(R u65 Z226 65)⟩,⟨(R u87 Z1084 87),(R Z5014 u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2056,(R Z6230 u64 64),Z2056,Z2056⟩,⟨Z2843,Z6935,Z2843,Z2843⟩⟩,⟨⟨Z386,Z4230,(R Z7577 u64 64),Z386⟩,⟨(R u26 Z1315 26),Z5299,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R Z6446 u64 64),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7021 u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z593,Z4604,(R Z7732 u64 64),Z593⟩,⟨Z1678,(R Z5488 u86 86),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6716,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,(R Z7214 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7356 u16 16) u28 28),(R u65 Z116 65)⟩,⟨(R u87 Z969 87),Z4872,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨Z2677,Z6872,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z275 78),Z4004,Z7464,(R u78 Z275 78)⟩,⟨(R u87 Z1178 87),Z5039,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2076,(R Z6266 u16 16),Z2076,Z2076⟩,⟨Z2879,Z6954,Z2879,Z2879⟩⟩,⟨⟨Z403,(R Z4322 u86 86),Z7628,Z403⟩,⟨Z1390,Z5355,Z1390,Z1390⟩,⟨(R u107 Z2269 107),(R Z6490 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3100,(R Z7052 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z618,Z4684,(R (R Z7765 u28 28) u64 64),Z618⟩,⟨Z1769,Z5677,Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R Z7251 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7295 u16 16),(R u65 Z21 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4772,Z7835,(R (R Z747 u16 16) u47 47)⟩,⟨(R u107 Z1827 107),(R Z5764 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6779,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z167,Z3800,Z7398,Z167⟩,⟨Z1017,Z4928,Z1017,Z1017⟩,⟨(R Z1993 u110 110),(R Z6062 u28 28),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2737,(R Z6901 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z333,Z4076,Z7489,Z333⟩,⟨(R u87 Z1199 87),(R Z5216 u86 86),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2096,Z6318,Z2096,Z2096⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z496 78),Z4480,(R Z7666 u64 64),(R u78 Z496 78)⟩,⟨(R (R Z1462 u90 90) u96 96),Z5403,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u109 Z2322 109),(R Z6564 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7129 u28 28),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7318 u16 16),(R u1 Z38 1)⟩,⟨(R u78 Z816 78),(R Z4801 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1867,Z5796,Z1867,Z1867⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨Z188,Z3859,Z7420,Z188⟩,⟨Z1034,(R Z4958 u86 86),Z1034,Z1034⟩,⟨Z2043,(R Z6170 u16 16),Z2043,Z2043⟩,⟨(R u63 Z2795 63),(R (R Z6922 u16 16) u28 28),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z363,Z4112,(R Z7556 u64 64),Z363⟩,⟨(R u87 Z1234 87),Z5280,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2178 u44 44),(R Z6398 u64 64),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R u43 Z3009 43),(R Z6997 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4564 u96 96),(R Z7687 u64 64),(R u107 Z551 107)⟩,⟨(R u29 Z1584 29),(R (R Z5469 u86 86) u96 96),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R Z6688 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3339,(R Z7185 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z7339 u16 16),(R u65 Z70 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4846,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1888,Z5839,Z1888,Z1888⟩,⟨Z2663,(R Z6842 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z233 65),Z3895,Z7439,(R u65 Z233 65)⟩,⟨Z1099,(R Z5018 u96 96),Z1099,Z1099⟩,⟨Z2060,(R Z6238 u16 16),Z2060,Z2060⟩,⟨Z2852,Z6940,Z2852,Z2852⟩⟩,⟨⟨Z390,Z4236,(R Z7590 u28 28),Z390⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5307,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u107 Z2229 107),(R Z6456 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3083,Z7025,Z3083,Z3083⟩⟩,⟨⟨Z603,Z4632,(R (R Z7747 u28 28) u64 64),Z603⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5495 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6720,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,Z7227,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R (R Z7361 u16 16) u28 28) u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z980 87),Z4878,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1959,Z6008,Z1959,Z1959⟩,⟨Z2681,Z6878,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z291 78),Z4016,Z7468,(R u78 Z291 78)⟩,⟨(R u87 Z1182 87),Z5048,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2080,(R Z6280 u16 16),Z2080,Z2080⟩,⟨Z2883,(R Z6958 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4331 u86 86) u96 96),(R Z7633 u28 28),(R u1 Z408 1)⟩,⟨Z1394,(R Z5373 u96 96),Z1394,Z1394⟩,⟨(R u107 Z2273 107),Z6502,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3104,(R Z7064 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4710,(R Z7802 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1774,Z5687,Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6749,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7265,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7300 u16 16),(R u65 Z25 65)⟩,⟨Z772,Z4778,(R Z7839 u64 64),Z772⟩,⟨Z1837,(R Z5770 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z6783 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z175,Z3813,Z7405,Z175⟩,⟨Z1021,Z4933,Z1021,Z1021⟩,⟨(R Z2017 u47 47),Z6074,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2756 u62 62),Z6905,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z340 87),Z4088,Z7501,(R u87 Z340 87)⟩,⟨Z1213,(R Z5248 u96 96),Z1213,Z1213⟩,⟨Z2100,Z6332,Z2100,Z2100⟩,⟨Z2960,Z6980,Z2960,Z2960⟩⟩,⟨⟨(R Z509 u90 90),Z4492,(R Z7672 u64 64),(R Z509 u90 90)⟩,⟨(R u29 Z1477 29),(R (R Z5444 u86 86) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R Z6626 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3304 126),Z7160,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3652,(R (R Z7322 u16 16) u28 28),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4806 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z5804,Z1875,Z1875⟩,⟨Z2642,(R Z6819 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z192,Z3863,(R Z7424 u28 28),Z192⟩,⟨Z1038,(R Z4962 u86 86),Z1038,Z1038⟩,⟨Z2048,Z6182,Z2048,Z2048⟩,⟨Z2816,(R Z6927 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z375 u16 16),Z4206,(R Z7568 u28 28),(R Z375 u16 16)⟩,⟨Z1254,Z5286,Z1254,Z1254⟩,⟨(R Z2204 u110 110),(R Z6410 u28 28),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3028 107),Z7009,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4572 u96 96),(R Z7695 u28 28),(R u107 Z558 107)⟩,⟨(R u87 Z1615 87),(R Z5475 u86 86),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2480,(R Z6698 u64 64),Z2480,Z2480⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R (R Z7343 u16 16) u28 28),(R u1 Z89 1)⟩,⟨Z936,(R Z4862 u96 96),Z936,Z936⟩,⟨(R u45 Z1904 45),Z5863,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2669,Z6859,Z2669,Z2669⟩⟩,⟨⟨Z247,Z3976,(R Z7447 u28 28),Z247⟩,⟨Z1107,Z5024,Z1107,Z1107⟩,⟨Z2064,(R Z6246 u16 16),Z2064,Z2064⟩,⟨(R Z2865 u64 64),Z6944,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z395,Z4244,Z7608,Z395⟩,⟨Z1371,(R Z5319 u86 86),Z1371,Z1371⟩,⟨(R u107 Z2234 107),Z6470,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3091,(R Z7030 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z610,Z4656,(R Z7755 u28 28),Z610⟩,⟨Z1742,(R Z5503 u86 86),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6725,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3436,Z7234,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R Z7376 u16 16) u64 64),Z141⟩,⟨Z990,Z4884,Z990,Z990⟩,⟨Z1967,Z6034,Z1967,Z1967⟩,⟨(R Z2705 u61 61),(R Z6883 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z304,Z4026,Z7476,Z304⟩,⟨(R u87 Z1186 87),Z5199,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2084,(R (R Z6290 u16 16) u64 64),Z2084,Z2084⟩,⟨Z2887,Z6963,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z449 65),(R Z4338 u86 86),Z7639,(R u65 Z449 65)⟩,⟨Z1407,(R Z5377 u96 96),Z1407,Z1407⟩,⟨(R u107 Z2277 107),(R Z6530 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3186 126),Z7074,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4736 u86 86),(R Z7814 u64 64),(R u78 Z699 78)⟩,⟨Z1779,Z5694,Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z6762,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,Z7274,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7304 u16 16),(R u65 Z29 65)⟩,⟨Z776,(R Z4784 u86 86),(R Z7847 u64 64),Z776⟩,⟨Z1853,(R Z5776 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6789,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z3825,(R Z7410 u64 64),Z179⟩,⟨Z1026,(R Z4942 u96 96),Z1026,Z1026⟩,⟨(R Z2022 u47 47),Z6094,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2772,Z6912,Z2772,Z2772⟩⟩,⟨⟨(R u87 Z346 87),Z4100,Z7508,(R u87 Z346 87)⟩,⟨Z1217,(R Z5268 u96 96),Z1217,Z1217⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6342,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2973 126),Z6985,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4500,(R Z7677 u64 64),(R u43 Z521 43)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),(R Z5449 u86 86),(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u45 Z2331 45),Z6638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,(R Z7175 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3660,(R Z7330 u16 16),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4810 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,Z5818,Z1880,Z1880⟩,⟨Z2647,Z6825,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7429,(R u1 Z200 1)⟩,⟨Z1042,Z4998,Z1042,Z1042⟩,⟨Z2052,(R Z6196 u28 28),Z2052,Z2052⟩,⟨(R u87 Z2823 87),(R (R Z6931 u16 16) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z380,Z4220,Z7573,Z380⟩,⟨(R (R Z1301 u90 90) u93 93),Z5293,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2218 43),Z6430,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),Z7016,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4580 u96 96),Z7714,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5481 u86 86),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2484 u110 110),(R Z6712 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R Z7351 u16 16),(R u1 Z100 1)⟩,⟨(R Z959 u23 23),Z4868,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1930 109),Z5972,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R Z6868 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z269 u14 14),Z3988,(R Z7451 u28 28),(R Z269 u14 14)⟩,⟨(R Z1121 u30 30),Z5032,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2068,(R (R Z6254 u16 16) u28 28),Z2068,Z2068⟩,⟨Z2873,Z6948,Z2873,Z2873⟩⟩,⟨⟨Z399,(R Z4276 u96 96),Z7619,Z399⟩,⟨(R Z1385 u28 28),(R Z5323 u86 86),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2238 107),Z6478,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3096,Z7034,Z3096,Z3096⟩⟩,⟨⟨Z614,Z4676,(R Z7761 u28 28),Z614⟩,⟨Z1754,(R Z5666 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6729,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,Z7240,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3763,(R Z7383 u16 16),Z158⟩,⟨Z996,Z4890,Z996,Z996⟩,⟨Z1973,Z6042,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6887,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z4035,Z7480,Z315⟩,⟨(R u87 Z1190 87),Z5203,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2088,Z6300,Z2088,Z2088⟩,⟨Z2891,Z6967,Z2891,Z2891⟩⟩,⟨⟨Z463,(R Z4352 u86 86),(R Z7646 u28 28),Z463⟩,⟨Z1411,Z5384,Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R Z6545 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 Z3195 126),(R Z7097 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4743,(R Z7822 u64 64),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1784,(R Z5754 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6766 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3528,(R Z7282 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R Z7292 u64 64),(R u1 Z18 1)⟩,⟨(R (R u78 Z719 78) u110 110),Z4748,(R Z7831 u64 64),(R (R u78 Z719 78) u110 110)⟩,⟨(R u107 Z1815 107),(R Z5761 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6774 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z164,Z3793,(R Z7393 u16 16),Z164⟩,⟨Z1008,Z4921,Z1008,Z1008⟩,⟨Z1988,Z6054,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z6898,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z4056,(R Z7485 u64 64),Z330⟩,⟨(R u87 Z1196 87),(R Z5213 u86 86),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2093,Z6308,Z2093,Z2093⟩,⟨(R u113 Z2934 113),(R Z6972 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4473 u96 96),(R (R Z7651 u28 28) u64 64),(R u78 Z486 78)⟩,⟨Z1459,Z5392,Z1459,Z1459⟩,⟨(R u109 Z2319 109),(R Z6556 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7112,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7309 u16 16),Z35⟩,⟨Z810,Z4794,Z810,Z810⟩,⟨(R Z1862 u44 44),Z5790,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z185,Z3831,Z7417,Z185⟩,⟨Z1031,(R Z4954 u86 86),Z1031,Z1031⟩,⟨Z2032,Z6110,Z2032,Z2032⟩,⟨(R u63 Z2789 63),(R Z6919 u16 16),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z357,Z4107,Z7546,Z357⟩,⟨(R Z1223 u23 23),(R Z5273 u96 96),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2175,Z6356,Z2175,Z2175⟩,⟨(R Z2996 u90 90),(R Z6994 u28 28),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4558 u96 96),Z7683,(R u107 Z545 107)⟩,⟨Z1578,(R (R Z5466 u86 86) u96 96),Z1578,Z1578⟩,⟨Z2435,(R Z6672 u64 64),Z2435,Z2435⟩,⟨Z3327,(R Z7182 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R Z7336 u16 16),(R u65 Z67 65)⟩,⟨(R u26 Z894 26),Z4843,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1885,Z5825,Z1885,Z1885⟩,⟨Z2659,Z6837,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7434 u28 28),(R u65 Z227 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5015 u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2057,(R Z6232 u64 64),Z2057,Z2057⟩,⟨Z2844,(R Z6936 u28 28),Z2844,Z2844⟩⟩,⟨⟨Z387,Z4232,(R Z7578 u28 28),Z387⟩,⟨(R u26 Z1316 26),Z5300,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2226 107),(R Z6448 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3076 u28 28) u44 44),Z7022,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z597,Z4608,(R Z7742 u28 28),Z597⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5489 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6717,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z7215,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R (R Z7357 u16 16) u28 28),(R u65 Z117 65)⟩,⟨Z970,Z4873,Z970,Z970⟩,⟨Z1944,Z5984,Z1944,Z1944⟩,⟨Z2678,(R Z6873 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z282 78),(R Z4010 u96 96),Z7465,(R u78 Z282 78)⟩,⟨(R u87 Z1179 87),Z5043,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2077,(R Z6270 u16 16),Z2077,Z2077⟩,⟨Z2880,Z6955,Z2880,Z2880⟩⟩,⟨⟨Z404,(R Z4324 u86 86),(R Z7629 u64 64),Z404⟩,⟨Z1391,Z5357,Z1391,Z1391⟩,⟨(R u107 Z2270 107),(R Z6492 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3101,(R Z7053 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4696,(R (R Z7767 u28 28) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1770,Z5681,Z1770,Z1770⟩,⟨Z2522,Z6744,Z2522,Z2522⟩,⟨Z3488,(R Z7253 u28 28),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z7296 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z4774 u96 96),(R Z7836 u64 64),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1828 107),(R Z5765 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z6780,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,Z3806,Z7399,Z172⟩,⟨Z1018,Z4929,Z1018,Z1018⟩,⟨(R Z1994 u110 110),(R Z6064 u28 28),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2746,Z6902,Z2746,Z2746⟩⟩,⟨⟨(R u87 Z334 87),(R Z4082 u96 96),(R Z7491 u28 28),(R u87 Z334 87)⟩,⟨(R u87 Z1200 87),(R Z5217 u86 86),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2097,Z6320,Z2097,Z2097⟩,⟨Z2949,Z6977,Z2949,Z2949⟩⟩,⟨⟨(R u78 Z498 78),Z4484,Z7667,(R u78 Z498 78)⟩,⟨(R Z1463 u90 90),Z5408,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u109 Z2323 109),(R (R Z6566 u28 28) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7136 u28 28) u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7319 u16 16) u64 64),(R u1 Z39 1)⟩,⟨(R u78 Z818 78),(R (R Z4803 u86 86) u96 96),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1869,Z5797,Z1869,Z1869⟩,⟨Z2633,Z6814,Z2633,Z2633⟩⟩,⟨⟨Z189,Z3860,Z7421,Z189⟩,⟨Z1035,(R Z4959 u86 86),Z1035,Z1035⟩,⟨Z2044,(R Z6172 u16 16),Z2044,Z2044⟩,⟨(R u63 Z2801 63),(R Z6924 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z365,Z4192,(R Z7563 u64 64),Z365⟩,⟨(R u87 Z1237 87),Z5281,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2201,(R Z6400 u64 64),Z2201,Z2201⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6998 u28 28),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4566 u96 96),(R Z7689 u28 28),(R u107 Z554 107)⟩,⟨(R u63 (R u29 Z1585 29) 63),(R (R Z5470 u86 86) u96 96),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6690,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3351,(R Z7186 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R Z7340 u16 16),(R u65 Z71 65)⟩,⟨(R Z932 u86 86),(R Z4859 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1889,Z5840,Z1889,Z1889⟩,⟨Z2664,(R Z6844 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3898,Z7440,(R u65 Z237 65)⟩,⟨Z1101,Z5021,Z1101,Z1101⟩,⟨Z2061,(R Z6240 u16 16),Z2061,Z2061⟩,⟨Z2853,Z6941,Z2853,Z2853⟩⟩,⟨⟨Z391,Z4238,(R Z7592 u28 28),Z391⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),(R Z5315 u86 86),(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z6462,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3085,(R Z7026 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z605,Z4636,(R Z7750 u28 28),Z605⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5496 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6721 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3432,(R Z7228 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R Z7372 u16 16),(R u65 Z128 65)⟩,⟨Z982,Z4879,Z982,Z982⟩,⟨Z1962,Z6012,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6879,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u86 86),Z4020,(R Z7473 u64 64),(R Z296 u86 86)⟩,⟨(R u87 Z1183 87),Z5051,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2081,(R Z6282 u16 16),Z2081,Z2081⟩,⟨Z2884,Z6959,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4332 u86 86) u96 96),Z7636,(R u1 Z414 1)⟩,⟨Z1395,(R Z5374 u96 96),Z1395,Z1395⟩,⟨(R u107 Z2274 107),Z6506,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7067 u16 16) u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4712,Z7804,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1775,Z5689,Z1775,Z1775⟩,⟨(R u49 Z2526 49),Z6753,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7301 u16 16),(R u65 Z26 65)⟩,⟨Z773,Z4779,(R Z7841 u64 64),Z773⟩,⟨Z1847,(R Z5771 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z6785,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z176,Z3818,Z7406,Z176⟩,⟨Z1022,Z4934,Z1022,Z1022⟩,⟨(R Z2018 u47 47),Z6078,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u126 Z2762 126),(R Z6907 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z341,Z4090,(R Z7502 u28 28),Z341⟩,⟨Z1214,Z5253,Z1214,Z1214⟩,⟨Z2101,Z6334,Z2101,Z2101⟩,⟨(R u26 Z2961 26),(R Z6981 u64 64),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨Z512,Z4494,Z7673,Z512⟩,⟨(R u29 Z1483 29),(R Z5445 u86 86),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2327 109),(R Z6628 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3307,(R Z7169 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3653,(R Z7325 u16 16),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4807 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,Z5807,Z1876,Z1876⟩,⟨Z2643,Z6821,Z2643,Z2643⟩⟩,⟨⟨Z193,Z3864,Z7426,Z193⟩,⟨Z1039,(R Z4963 u86 86),Z1039,Z1039⟩,⟨Z2049,Z6186,Z2049,Z2049⟩,⟨(R u87 Z2817 87),(R Z6928 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4208,Z7570,(R Z377 u16 16)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5287,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R Z2206 u110 110),Z6422,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u107 Z3033 107),Z7012,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,(R Z4574 u96 96),(R (R Z7696 u28 28) u64 64),Z565⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),(R Z5476 u86 86),(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨Z2481,(R Z6700 u64 64),Z2481,Z2481⟩,⟨Z3359,Z7190,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,(R Z7345 u16 16),(R u1 Z91 1)⟩,⟨Z944,(R Z4863 u96 96),Z944,Z944⟩,⟨(R u109 Z1918 109),(R Z5966 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z6862 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z251,Z3983,(R Z7448 u28 28),Z251⟩,⟨Z1108,Z5025,Z1108,Z1108⟩,⟨Z2065,(R Z6248 u16 16),Z2065,Z2065⟩,⟨(R Z2866 u64 64),(R Z6945 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z396,(R Z4254 u86 86),(R Z7611 u64 64),Z396⟩,⟨(R Z1381 u28 28),(R Z5320 u86 86),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2235 107),Z6472,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3093,Z7031,Z3093,Z3093⟩⟩,⟨⟨Z611,Z4662,(R Z7757 u28 28),Z611⟩,⟨Z1743,(R Z5663 u96 96),Z1743,Z1743⟩,⟨(R u113 Z2514 113),Z6726,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,Z7236,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3760,(R Z7377 u16 16),Z146⟩,⟨Z992,Z4885,Z992,Z992⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6884,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,Z4028,Z7477,Z305⟩,⟨(R u87 Z1187 87),Z5200,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2085,(R (R Z6292 u16 16) u64 64),Z2085,Z2085⟩,⟨Z2888,Z6964,Z2888,Z2888⟩⟩,⟨⟨Z455,(R Z4342 u86 86),Z7641,Z455⟩,⟨Z1408,(R Z5378 u96 96),Z1408,Z1408⟩,⟨(R u107 Z2278 107),(R Z6532 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z7078,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4739,(R Z7816 u64 64),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1780,Z5698,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6763 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3510,Z7279,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7305 u16 16),(R u65 Z30 65)⟩,⟨(R u78 Z804 78),(R Z4789 u96 96),(R Z7848 u64 64),(R u78 Z804 78)⟩,⟨Z1856,(R Z5779 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6791,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z181,Z3826,Z7411,Z181⟩,⟨Z1027,Z4945,Z1027,Z1027⟩,⟨Z2023,Z6096,Z2023,Z2023⟩,⟨(R u126 Z2774 126),Z6913,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z348,Z4102,(R Z7511 u64 64),Z348⟩,⟨Z1218,(R Z5269 u96 96),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6344,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2978 126),Z6987,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4502,Z7678,(R u43 Z522 43)⟩,⟨Z1572,(R Z5450 u86 86),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z6646,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,(R Z7176 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R (R Z7331 u16 16) u64 64),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4839 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,Z5819,Z1881,Z1881⟩,⟨Z2648,Z6826,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z206 1),Z3880,Z7430,(R u1 Z206 1)⟩,⟨(R u29 Z1050 29),Z4999,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2053,Z6202,Z2053,Z2053⟩,⟨(R Z2834 u127 127),Z6932,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z382,Z4224,Z7574,Z382⟩,⟨(R (R Z1302 u90 90) u93 93),Z5294,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2222 43),Z6434,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3047 u127 127),Z7018,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4592,Z7719,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5483 u86 86),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u110 110),Z6713,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3384,Z7197,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,(R (R Z7352 u16 16) u64 64),(R u1 Z101 1)⟩,⟨Z960,Z4869,Z960,Z960⟩,⟨(R u109 Z1931 109),Z5976,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,Z6869,Z2674,Z2674⟩⟩,⟨⟨Z270,(R Z3989 u86 86),(R (R Z7452 u28 28) u64 64),Z270⟩,⟨(R u87 Z1175 87),Z5033,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2069,(R (R Z6256 u16 16) u28 28),Z2069,Z2069⟩,⟨Z2875,(R Z6949 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z400,Z4294,Z7623,Z400⟩,⟨Z1387,(R Z5324 u86 86),Z1387,Z1387⟩,⟨(R u107 Z2239 107),Z6482,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3097,(R Z7035 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z615,Z4678,(R (R Z7762 u28 28) u64 64),Z615⟩,⟨Z1755,(R Z5667 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z6730 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7244,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R Z7384 u16 16),Z159⟩,⟨Z999,Z4891,Z999,Z999⟩,⟨Z1975,Z6044,Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6889,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4036,Z7481,(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),Z5204,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2089,Z6301,Z2089,Z2089⟩,⟨Z2892,Z6968,Z2892,Z2892⟩⟩,⟨⟨(R u26 Z469 26),(R Z4354 u86 86),(R Z7647 u28 28),(R u26 Z469 26)⟩,⟨Z1412,Z5385,Z1412,Z1412⟩,⟨(R u45 Z2308 45),(R Z6548 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7101,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u78 Z708 78),Z4744,(R Z7826 u64 64),(R u78 Z708 78)⟩,⟨(R u43 Z1789 43),(R Z5755 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6767 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,(R Z7286 u64 64),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7293 u16 16),(R u65 Z19 65)⟩,⟨Z724,Z4768,Z7833,Z724⟩,⟨(R u107 Z1818 107),(R Z5762 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6775 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z165,Z3794,(R (R Z7394 u16 16) u64 64),Z165⟩,⟨(R Z1015 u28 28),(R Z4922 u86 86),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1990 u110 110),Z6058,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2731,Z6899,Z2731,Z2731⟩⟩,⟨⟨Z331,(R Z4062 u86 86),(R Z7487 u64 64),Z331⟩,⟨(R u87 Z1197 87),(R Z5214 u86 86),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2094,(R Z6310 u28 28),Z2094,Z2094⟩,⟨(R u113 Z2937 113),Z6974,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z489,(R Z4474 u96 96),Z7662,Z489⟩,⟨(R (R Z1460 u90 90) u96 96),Z5397,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u109 Z2320 109),(R Z6560 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7114,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R (R Z7310 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z812,Z4795,Z812,Z812⟩,⟨(R Z1863 u44 44),Z5791,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2617 113),Z6806,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,Z3854,Z7418,Z186⟩,⟨Z1032,(R (R Z4956 u86 86) u96 96),Z1032,Z1032⟩,⟨Z2034,Z6122,Z2034,Z2034⟩,⟨Z2790,(R Z6920 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z359,Z4108,Z7548,Z359⟩,⟨Z1227,(R Z5274 u96 96),Z1227,Z1227⟩,⟨(R Z2176 u44 44),Z6384,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z2999,(R Z6995 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),(R Z4560 u96 96),(R Z7684 u64 64),(R u107 Z547 107)⟩,⟨(R u63 Z1579 63),(R (R Z5467 u86 86) u96 96),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6674,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3335,(R Z7183 u16 16),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R Z7337 u16 16),(R u65 Z68 65)⟩,⟨Z906,Z4844,Z906,Z906⟩,⟨Z1886,Z5828,Z1886,Z1886⟩,⟨Z2660,(R Z6838 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3885,Z7436,(R u65 Z231 65)⟩,⟨Z1096,(R Z5016 u96 96),Z1096,Z1096⟩,⟨Z2058,(R Z6234 u16 16),Z2058,Z2058⟩,⟨Z2846,Z6938,Z2846,Z2846⟩⟩,⟨⟨Z388,Z4233,Z7584,Z388⟩,⟨(R u26 Z1317 26),Z5303,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2227 107),Z6450,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7023,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z599,Z4612,(R Z7743 u28 28),Z599⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5491 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6718,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,Z7223,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R (R Z7358 u16 16) u28 28),(R u65 Z118 65)⟩,⟨Z971,Z4876,Z971,Z971⟩,⟨Z1955,(R Z5990 u28 28),Z1955,Z1955⟩,⟨Z2679,Z6875,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z284 78),(R Z4011 u96 96),Z7466,(R u78 Z284 78)⟩,⟨(R u87 Z1180 87),Z5044,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2078,(R Z6274 u16 16),Z2078,Z2078⟩,⟨Z2881,Z6956,Z2881,Z2881⟩⟩,⟨⟨Z405,(R (R Z4329 u86 86) u96 96),(R Z7631 u64 64),Z405⟩,⟨Z1392,Z5358,Z1392,Z1392⟩,⟨(R u107 Z2271 107),(R Z6494 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3102,(R Z7056 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4698,(R (R Z7768 u28 28) u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1771,Z5683,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z6747 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R Z7255 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R (R Z7297 u16 16) u28 28),(R u65 Z23 65)⟩,⟨(R (R Z749 u16 16) u47 47),Z4775,Z7837,(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1830 107),(R Z5768 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,Z6781,Z2575,Z2575⟩⟩,⟨⟨Z173,Z3810,Z7400,Z173⟩,⟨Z1019,Z4930,Z1019,Z1019⟩,⟨(R Z1995 u110 110),Z6070,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2750,Z6903,Z2750,Z2750⟩⟩,⟨⟨Z335,(R Z4084 u96 96),Z7497,Z335⟩,⟨Z1201,(R Z5218 u86 86),Z1201,Z1201⟩,⟨Z2098,Z6322,Z2098,Z2098⟩,⟨(R u26 Z2950 26),Z6978,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z500,Z4488,Z7669,Z500⟩,⟨(R Z1464 u96 96),Z5409,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 Z2324 109),(R (R Z6568 u28 28) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3301 126),Z7154,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7320 u16 16),(R u1 Z40 1)⟩,⟨Z821,(R Z4804 u86 86),Z821,Z821⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,⟨Z2639,(R Z6817 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z190,Z3861,(R Z7422 u64 64),Z190⟩,⟨Z1036,(R Z4960 u86 86),Z1036,Z1036⟩,⟨Z2046,Z6174,Z2046,Z2046⟩,⟨(R u63 Z2804 63),(R Z6925 u16 16),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z366,(R Z4194 u86 86),(R Z7566 u64 64),Z366⟩,⟨Z1246,Z5282,Z1246,Z1246⟩,⟨(R Z2202 u110 110),Z6402,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6999 u28 28),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4568 u96 96),(R Z7691 u28 28),(R u107 Z556 107)⟩,⟨(R u63 (R u29 Z1588 29) 63),(R Z5473 u86 86),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨Z2478,Z6694,Z2478,Z2478⟩,⟨Z3352,(R (R Z7187 u16 16) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3688,(R Z7341 u16 16),Z87⟩,⟨(R Z933 u90 90),(R Z4860 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1890,Z5843,Z1890,Z1890⟩,⟨Z2665,(R (R Z6847 u28 28) u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),(R Z3934 u96 96),(R Z7443 u64 64),(R u65 Z239 65)⟩,⟨Z1102,Z5022,Z1102,Z1102⟩,⟨Z2062,(R Z6242 u16 16),Z2062,Z2062⟩,⟨(R Z2861 u64 64),Z6942,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z392,Z4240,(R Z7593 u28 28),Z392⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z5317 u86 86) u96 96),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2232 107),Z6466,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3087,Z7027,Z3087,Z3087⟩⟩,⟨⟨Z607,Z4640,(R (R Z7753 u28 28) u64 64),Z607⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5499 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6723,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,Z7232,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7373 u16 16),(R u65 Z130 65)⟩,⟨Z986,Z4880,Z986,Z986⟩,⟨Z1964,(R Z6026 u64 64),Z1964,Z1964⟩,⟨(R u49 Z2688 49),(R Z6880 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,Z4022,Z7474,Z300⟩,⟨(R u87 Z1184 87),(R Z5193 u86 86),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2082,(R Z6288 u16 16),Z2082,Z2082⟩,⟨Z2885,Z6960,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u86 86),Z7637,(R u65 Z440 65)⟩,⟨Z1398,(R Z5375 u96 96),Z1398,Z1398⟩,⟨(R u107 Z2275 107),Z6518,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7070,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4734,Z7805,(R u109 Z657 109)⟩,⟨Z1777,Z5690,Z1777,Z1777⟩,⟨(R u49 Z2527 49),Z6758,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3501,Z7270,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7302 u16 16),(R u65 Z27 65)⟩,⟨Z774,Z4780,(R Z7842 u64 64),Z774⟩,⟨Z1849,(R Z5774 u96 96),Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6787,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z177,Z3820,Z7407,Z177⟩,⟨Z1024,(R Z4937 u86 86),Z1024,Z1024⟩,⟨(R Z2020 u47 47),Z6086,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u126 Z2768 126),Z6909,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4092,Z7506,(R u87 Z343 87)⟩,⟨Z1215,Z5254,Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6336,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2962 26),(R Z6982 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u43 Z516 43),Z4496,Z7674,(R u43 Z516 43)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(R Z5446 u86 86),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6630,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7173 u16 16),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R Z7327 u16 16),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4808 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,Z5811,Z1877,Z1877⟩,⟨Z2645,Z6823,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3866,Z7427,Z194⟩,⟨Z1040,(R Z4992 u96 96),Z1040,Z1040⟩,⟨Z2050,Z6188,Z2050,Z2050⟩,⟨Z2819,(R Z6929 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z378 u16 16),(R Z4214 u96 96),Z7571,(R Z378 u16 16)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5288,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u43 Z2216 43),Z6426,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3035 107),Z7014,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z567,(R Z4576 u96 96),Z7710,Z567⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5477 u86 86),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2482 u110 110),(R Z6708 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3372,(R Z7192 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R Z7348 u16 16),(R u1 Z92 1)⟩,⟨(R Z957 u23 23),(R Z4864 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1924 109),(R Z5968 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,Z6863,Z2671,Z2671⟩⟩,⟨⟨Z263,Z3984,(R Z7449 u28 28),Z263⟩,⟨Z1111,Z5026,Z1111,Z1111⟩,⟨Z2066,(R Z6250 u16 16),Z2066,Z2066⟩,⟨Z2870,Z6946,Z2870,Z2870⟩⟩,⟨⟨Z397,Z4268,Z7614,Z397⟩,⟨(R Z1382 u28 28),(R Z5321 u86 86),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2236 107),Z6474,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3094,Z7032,Z3094,Z3094⟩⟩,⟨⟨Z612,Z4664,(R (R Z7758 u28 28) u64 64),Z612⟩,⟨Z1745,(R Z5664 u96 96),Z1745,Z1745⟩,⟨(R u113 Z2515 113),Z6727,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,(R Z7237 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z150,Z3761,(R Z7379 u16 16),Z150⟩,⟨Z993,Z4886,Z993,Z993⟩,⟨Z1970,(R Z6038 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z6885 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z307,Z4031,(R Z7478 u64 64),Z307⟩,⟨(R u87 Z1188 87),Z5201,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2086,Z6296,Z2086,Z2086⟩,⟨Z2889,Z6965,Z2889,Z2889⟩⟩,⟨⟨Z459,(R Z4346 u86 86),(R Z7642 u64 64),Z459⟩,⟨Z1409,(R Z5379 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z6538 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z7081 u64 64),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4741 u96 96),(R Z7817 u64 64),(R u78 Z702 78)⟩,⟨Z1781,Z5702,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6764 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3517,Z7280,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R (R Z7306 u16 16) u64 64),(R u65 Z31 65)⟩,⟨(R u78 Z805 78),Z4791,(R Z7851 u64 64),(R u78 Z805 78)⟩,⟨(R Z1858 u44 44),(R Z5780 u96 96),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u113 Z2605 113),(R Z6792 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,Z3828,Z7412,Z182⟩,⟨Z1028,Z4946,Z1028,Z1028⟩,⟨Z2025,(R Z6098 u64 64),Z2025,Z2025⟩,⟨(R u126 Z2777 126),(R Z6916 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z353,Z4104,(R Z7526 u28 28),Z353⟩,⟨Z1219,(R Z5270 u96 96),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6346 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2983 126),Z6988,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4504,Z7680,(R u43 Z531 43)⟩,⟨(R u29 Z1573 29),(R Z5451 u86 86),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6650 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3321,(R Z7177 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z7332 u16 16),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4840,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z5820,Z1882,Z1882⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7431,(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),(R Z5012 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2054,Z6206,Z2054,Z2054⟩,⟨Z2840,Z6933,Z2840,Z2840⟩⟩,⟨⟨Z383,Z4228,Z7575,Z383⟩,⟨(R Z1304 u90 90),Z5295,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2223 43),Z6436,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,Z7019,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4596,Z7728,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5484 u86 86),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2490 49),Z6714,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z7198,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R (R Z7354 u16 16) u28 28),(R u1 Z104 1)⟩,⟨(R Z962 u23 23),Z4870,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1936 109),Z5978,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2675,Z6870,Z2675,Z2675⟩⟩,⟨⟨(R Z272 u14 14),(R Z3991 u86 86),Z7462,(R Z272 u14 14)⟩,⟨(R u87 Z1176 87),Z5037,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2072,(R Z6262 u16 16),Z2072,Z2072⟩,⟨Z2876,Z6952,Z2876,Z2876⟩⟩,⟨⟨Z401,Z4296,(R Z7626 u64 64),Z401⟩,⟨Z1388,(R Z5353 u96 96),Z1388,Z1388⟩,⟨(R u107 Z2240 107),Z6486,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3098,(R Z7036 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z616,Z4680,(R Z7763 u28 28),Z616⟩,⟨Z1756,(R Z5668 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6732 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,(R Z7247 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z160,Z3765,(R (R Z7387 u16 16) u64 64),Z160⟩,⟨Z1001,Z4894,Z1001,Z1001⟩,⟨Z1976,Z6050,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6894,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4038,(R Z7482 u64 64),(R Z323 u23 23)⟩,⟨(R u87 Z1193 87),Z5205,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2090,Z6302,Z2090,Z2090⟩,⟨Z2893,Z6969,Z2893,Z2893⟩⟩,⟨⟨Z474,(R Z4356 u86 86),(R Z7648 u28 28),Z474⟩,⟨Z1447,Z5386,Z1447,Z1447⟩,⟨(R u45 Z2310 45),(R Z6549 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R Z7106 u64 64),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4745,Z7827,(R u94 (R u78 Z709 78) 94)⟩,⟨(R u43 Z1792 43),(R Z5756 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R (R Z6769 u16 16) u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,Z7288,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35357 ok35357)
