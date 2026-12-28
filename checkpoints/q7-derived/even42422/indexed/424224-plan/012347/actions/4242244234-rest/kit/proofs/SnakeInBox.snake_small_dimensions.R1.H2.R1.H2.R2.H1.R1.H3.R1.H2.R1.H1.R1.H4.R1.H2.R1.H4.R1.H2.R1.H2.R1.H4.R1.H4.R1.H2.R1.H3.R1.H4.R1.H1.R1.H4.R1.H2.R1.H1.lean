import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
set_option maxRecDepth 524288 in
private def s35007 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210207) (lf 3589) (lf 3589)) (node (lf 5372024291182003210) (lf 11978409008158) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14112034373) (lf 15349722937394) (lf 14112034373) (lf 14112034373)) (node (lf 12674084652486696) (lf 6908803342692388) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 45956751) (lf 211277) (lf 45956751) (lf 45956751)) (node (lf 8386960926004390) (lf 8953345766645800) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 15187877449) (lf 6204150064894984) (lf 15187877449) (lf 15187877449)) (node (lf 34288819887) (lf 9020140830095398) (lf 34288819887) (lf 34288819887))) (node (node (lf 14863981684872) (lf 212349) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664854567) (lf 34139077686) (lf 7664854567) (lf 7664854567)) (node (lf 25473609) (lf 6626088460504078) (lf 25473609) (lf 25473609)) (node (lf 32303731) (lf 9020142172272688) (lf 32303731) (lf 32303731))) (node (node (lf 23532490375) (lf 63014512) (lf 23532490375) (lf 23532490375)) (node (lf 8809037429298330) (lf 14311926571016) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 58981) (lf 8316176089247764) (lf 58981) (lf 58981)) (node (lf 17346917949) (lf 9020693538703420) (lf 17346917949) (lf 17346917949)))) (node (node (node (lf 9703941) (lf 197931) (lf 9703941) (lf 9703941)) (node (lf 14645746213) (lf 41482270) (lf 14645746213) (lf 14645746213)) (node (lf 31325523593) (lf 16243057796668) (lf 31325523593) (lf 31325523593)) (node (lf 29153899) (lf 8316590553594916) (lf 29153899) (lf 29153899))) (node (node (lf 54878857) (lf 217429) (lf 54878857) (lf 54878857)) (node (lf 46489257) (lf 62971948) (lf 46489257) (lf 46489257)) (node (lf 63283913) (lf 7330599735944200) (lf 63283913) (lf 63283913)) (node (lf 15195757105) (lf 8315629286219818) (lf 15195757105) (lf 15195757105))) (node (node (lf 96923) (lf 42807320) (lf 96923) (lf 96923)) (node (lf 33201943223) (lf 52467784) (lf 33201943223) (lf 33201943223)) (node (lf 63059) (lf 6909212706765838) (lf 63059) (lf 63059)) (node (lf 64349909) (lf 8601365677923376) (lf 64349909) (lf 64349909))) (node (node (lf 6587436553) (lf 21246262296) (lf 6587436553) (lf 6587436553)) (node (lf 8471207455) (lf 15347303339044) (lf 8471207455) (lf 8471207455)) (node (lf 120483) (lf 8601224480872468) (lf 120483) (lf 120483)) (node (lf 6886012574026480702) (lf 7331843934292030) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 52240007) (lf 202035) (lf 52240007) (lf 52240007)) (node (lf 6319525391) (lf 11979770059816) (lf 6319525391) (lf 6319525391)) (node (lf 31461054146) (lf 17623383081064) (lf 31461054146) (lf 31461054146)) (node (lf 16806894125) (lf 9023164218658852) (lf 16806894125) (lf 16806894125))) (node (node (lf 28628560531) (lf 220075) (lf 28628560531) (lf 28628560531)) (node (lf 32662972051) (lf 28499814446) (lf 32662972051) (lf 32662972051)) (node (lf 32941386437) (lf 7331424369671176) (lf 32941386437) (lf 32941386437)) (node (lf 17343750705) (lf 8597928898754602) (lf 17343750705) (lf 17343750705))) (node (node (lf 75512856) (lf 32263430188) (lf 75512856) (lf 75512856)) (node (lf 21448141334568) (lf 54065230) (lf 21448141334568) (lf 21448141334568)) (node (lf 104091) (lf 8314801699702804) (lf 104091) (lf 104091)) (node (lf 67497717) (lf 8599304362041394) (lf 67497717) (lf 67497717))) (node (node (lf 24874667685) (lf 14588952209432) (lf 24874667685) (lf 24874667685)) (node (lf 25683648159) (lf 16795915315236) (lf 25683648159) (lf 25683648159)) (node (lf 64344805) (lf 6485628801799204) (lf 64344805) (lf 64344805)) (node (lf 17346912865) (lf 9023993147353156) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 27022135943) (lf 197951) (lf 27022135943) (lf 27022135943)) (node (lf 23802498703) (lf 44103720) (lf 23802498703) (lf 23802498703)) (node (lf 32132931271) (lf 6485212726839304) (lf 32132931271) (lf 32132931271)) (node (lf 15195741743) (lf 9019316196368422) (lf 15195741743) (lf 15195741743))) (node (node (lf 48049799) (lf 205711) (lf 48049799) (lf 48049799)) (node (lf 15717393941) (lf 54041652) (lf 15717393941) (lf 15717393941)) (node (lf 111303) (lf 9023435338471432) (lf 111303) (lf 111303)) (node (lf 32408720081) (lf 8315767530480688) (lf 32408720081) (lf 32408720081))) (node (node (lf 5263725831013024772) (lf 14592999467062) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25685227179) (lf 8458432386473032) (lf 25685227179) (lf 25685227179)) (node (lf 48671) (lf 6626776460582932) (lf 48671) (lf 48671)) (node (lf 17625267687640) (lf 8599305167347768) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 31321318057) (lf 20433639448) (lf 31321318057) (lf 31321318057)) (node (lf 5840189336398889988) (lf 14526160865322) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62771943) (lf 8174890991509540) (lf 62771943) (lf 62771943)) (lf 200969)))) (node (node (node (node (lf 5639) (lf 198949) (lf 5639) (lf 5639)) (node (lf 31452649122) (lf 21226350622) (lf 31452649122) (lf 31452649122)) (node (lf 14116229701) (lf 17622163324978) (lf 14116229701) (lf 14116229701)) (node (lf 61197993) (lf 8386546981433380) (lf 61197993) (lf 61197993))) (node (node (lf 27829018247) (lf 218445) (lf 27829018247) (lf 27829018247)) (node (lf 8386960790473870) (lf 26668) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 15192072781) (lf 7330049980126216) (lf 15192072781) (lf 15192072781)) (node (lf 34288291503) (lf 8177090283216934) (lf 34288291503) (lf 34288291503))) (node (node (lf 14868143220872) (lf 219517) (lf 14868143220872) (lf 14868143220872)) (node (lf 8470160935) (lf 48797754) (lf 8470160935) (lf 8470160935)) (node (lf 56994505) (lf 8315213211259918) (lf 56994505) (lf 56994505)) (node (lf 64874163) (lf 7331842055243824) (lf 64874163) (lf 64874163))) (node (node (lf 31052357287) (lf 66684542) (lf 31052357287) (lf 31052357287)) (node (lf 16793237045) (lf 15972884860936) (lf 16793237045) (lf 16793237045)) (node (lf 6381115388755739682) (lf 8316450967156756) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17346902589) (lf 8599305704218684) (lf 17346902589) (lf 17346902589)))) (node (node (node (lf 18106885) (lf 207147) (lf 18106885) (lf 18106885)) (node (lf 89647) (lf 8458426749328414) (lf 89647) (lf 89647)) (node (lf 29178038921) (lf 16797532219452) (lf 29178038921) (lf 29178038921)) (node (lf 65919723) (lf 8176265381054500) (lf 65919723) (lf 65919723))) (node (node (lf 4938833749578622995) (lf 213335) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32258743464) (lf 16519547359276) (lf 32258743464) (lf 32258743464)) (node (lf 42515) (lf 7331012052807688) (lf 42515) (lf 42515)) (node (lf 17343766097) (lf 8315766725174314) (lf 17343766097) (lf 17343766097))) (node (node (lf 113341) (lf 16518886776856) (lf 113341) (lf 113341)) (node (lf 25683644055) (lf 32264740936) (lf 25683644055) (lf 25683644055)) (node (lf 6237280849675981850) (lf 8389842563551246) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33353319) (lf 8316180115779634) (lf 33353319) (lf 33353319))) (node (node (lf 14103629321) (lf 7048439709847576) (lf 14103629321) (lf 14103629321)) (node (lf 17062194735) (lf 15348377084964) (lf 17062194735) (lf 17062194735)) (node (lf 8530729332999330) (lf 5992772710976548) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34560931519) (lf 8390123883911230) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 70153) (lf 220469) (lf 70153) (lf 70153)) (node (lf 14910510607) (lf 13766462826536) (lf 14910510607) (lf 14910510607)) (node (lf 11688643994620996) (lf 17624993693812) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 6561189211801688108) (lf 8601364067310628) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 77335) (lf 207203) (lf 77335) (lf 77335)) (node (lf 16654588003474) (lf 34136980526) (lf 16654588003474) (lf 16654588003474)) (node (lf 7755433910044820) (lf 8316999112361992) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6633810030940430384) (lf 9020278805920810) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 20003) (lf 45647406) (lf 20003) (lf 20003)) (node (lf 48590489) (lf 55638100) (lf 48590489) (lf 48590489)) (node (lf 25475669) (lf 6626089265810452) (lf 25475669) (lf 25475669)) (node (lf 67497657) (lf 6697974670850104) (lf 67497657) (lf 67497657))) (node (node (lf 23800925833) (lf 26883428376) (lf 23800925833) (lf 23800925833)) (node (lf 13150432353438) (lf 14522670142502) (lf 13150432353438) (lf 13150432353438)) (node (lf 62245573) (lf 7330053738222628) (lf 62245573) (lf 62245573)) (node (lf 67494625) (lf 9023170124238928) (lf 67494625) (lf 67494625)))) (node (node (node (lf 27022144137) (lf 209815) (lf 27022144137) (lf 27022144137)) (node (lf 32124526223) (lf 7895065817026600) (lf 32124526223) (lf 32124526223)) (node (lf 32132404879) (lf 8174062599686152) (lf 32132404879) (lf 32132404879)) (node (lf 17074789935) (lf 6627328632320038) (lf 17074789935) (lf 17074789935))) (node (node (lf 6564361) (lf 213361) (lf 6564361) (lf 6564361)) (node (lf 7664323093) (lf 63540) (lf 7664323093) (lf 7664323093)) (node (lf 126675) (lf 8313701382760462) (lf 126675) (lf 126675)) (node (lf 32408707761) (lf 8175442357940272) (lf 32408707761) (lf 32408707761))) (node (node (lf 30645766818) (lf 52512328) (lf 30645766818) (lf 30645766818)) (node (lf 33738290867) (lf 15420836846668) (lf 33738290867) (lf 33738290867)) (node (lf 114335) (lf 9019313780449300) (lf 114335) (lf 114335)) (node (lf 17625264533688) (lf 9023441780922424) (lf 17625264533688) (lf 17625264533688))) (node (node (lf 8175442375036068) (lf 6133646834028574) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 15696547384002) (lf 16383600024618) (lf 15696547384002) (lf 15696547384002)) (node (lf 64872167) (lf 9019315927932964) (lf 64872167) (lf 64872167)) (lf 208137)))) (node (node (node (node (lf 4650039322884967428) (lf 207141) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8200149547) (lf 25005945886) (lf 8200149547) (lf 8200149547)) (node (lf 14116229641) (lf 16247775352888) (lf 14116229641) (lf 14116229641)) (node (lf 61197001) (lf 6909078220601380) (lf 61197001) (lf 61197001))) (node (node (lf 90767) (lf 216399) (lf 90767) (lf 90767)) (node (lf 15179472425) (lf 32532524) (lf 15179472425) (lf 15179472425)) (node (lf 30253883081) (lf 6697143594672136) (lf 30253883081) (lf 30253883081)) (node (lf 8460704723606702) (lf 8601226896791590) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 81563) (lf 213375) (lf 81563) (lf 81563)) (node (lf 5588619561984091158) (lf 32261070906) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 115417) (lf 8316175283941390) (lf 115417) (lf 115417)) (node (lf 16807945813) (lf 8317829114798128) (lf 16807945813) (lf 16807945813))) (node (node (lf 8104935117636742) (lf 27700010060) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 11126790997698604) (lf 14521860114452) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 117443) (lf 8598063384919060) (lf 117443) (lf 117443)) (node (lf 6849983639570135100) (lf 8600954971672636) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 10231303) (lf 215343) (lf 10231303) (lf 10231303)) (node (lf 14911036971) (lf 44062760) (lf 14911036971) (lf 14911036971)) (node (lf 8177645701663940) (lf 17620555857982) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772939) (lf 8177090014781476) (lf 62772939) (lf 62772939))) (node (node (lf 47003283) (lf 210267) (lf 47003283) (lf 47003283)) (node (lf 7933290003) (lf 16522768597036) (lf 7933290003) (lf 7933290003)) (node (lf 108179) (lf 6909074462504968) (lf 108179) (lf 108179)) (node (lf 15195230801) (lf 8597654020845610) (lf 15195230801) (lf 15195230801))) (node (node (lf 5155429569463331854) (lf 44123688) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8668024526163094) (lf 55617612) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 128733) (lf 5851895635134484) (lf 128733) (lf 128733)) (node (lf 130807) (lf 8316454993688626) (lf 130807) (lf 130807))) (node (node (lf 7661177353) (lf 8948395816800280) (lf 7661177353) (lf 7661177353)) (node (lf 11197297449266222) (lf 15349719267364) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 27576901) (lf 6626091413294116) (lf 27576901) (lf 27576901)) (node (lf 9024756340341950) (lf 9023580025183294) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 9293627404848132) (lf 198969) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 14914706959) (lf 8949360036965416) (lf 14914706959) (lf 14914706959)) (node (lf 10892381711) (lf 6624850704607240) (lf 10892381711) (lf 10892381711)) (node (lf 63036138) (lf 6626366559638566) (lf 63036138) (lf 63036138))) (node (node (lf 40185491) (lf 204137) (lf 40185491) (lf 40185491)) (node (lf 7664330277) (lf 7895478939196462) (lf 7664330277) (lf 7664330277)) (node (lf 45639) (lf 8317823746088968) (lf 45639) (lf 45639)) (node (lf 32409246385) (lf 8319477576945706) (lf 32409246385) (lf 32409246385))) (node (node (lf 85667) (lf 16518892544046) (lf 85667) (lf 85667)) (node (lf 8471737907) (lf 34150087776) (lf 8471737907) (lf 8471737907)) (node (lf 32815701) (lf 6274520420209684) (lf 32815701) (lf 32815701)) (node (lf 67496633) (lf 8316455798995000) (lf 67496633) (lf 67496633))) (node (node (lf 31317118601) (lf 30104666136) (lf 31317118601) (lf 31317118601)) (node (lf 17480430476446) (lf 14523476500522) (lf 17480430476446) (lf 17480430476446)) (node (lf 60132005) (lf 8596691142857764) (lf 60132005) (lf 60132005)) (node (lf 201607) (lf 9023994757965904) (lf 201607) (lf 201607)))) (node (node (node (lf 10615537167) (lf 202053) (lf 10615537167) (lf 10615537167)) (node (lf 25681548943) (lf 15415736571944) (lf 25681548943) (lf 25681548943)) (node (lf 8389164252632206) (lf 6203875186985992) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6597710796859939886) (lf 9019865952186406) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 5047131659050690568) (lf 199029) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 15719492133) (lf 7894105623393334) (lf 15719492133) (lf 15719492133)) (node (lf 114327) (lf 6485213532145678) (lf 114327) (lf 114327)) (node (lf 34557239985) (lf 9019867294363696) (lf 34557239985) (lf 34557239985))) (node (node (lf 85543) (lf 54085198) (lf 85543) (lf 85543)) (node (lf 25684694683) (lf 8459670142369870) (lf 25684694683) (lf 25684694683)) (node (lf 6345578553394901072) (lf 7330601346556948) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 32831035) (lf 8175856285416508) (lf 32831035) (lf 32831035))) (node (node (lf 8175442375035016) (lf 7259546749259806) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 54366919) (lf 14525088692272) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 6908391025828900) (lf 60657319) (lf 60657319)) (lf 206095)))) (node (node (node (node (lf 83603) (lf 202023) (lf 83603) (lf 83603)) (node (lf 14645746219) (lf 27690310686) (lf 14645746219) (lf 14645746219)) (node (lf 5912387943877871624) (lf 14527776202812) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407655081) (lf 8386821859342372) (lf 32407655081) (lf 32407655081))) (node (node (lf 54878863) (lf 209233) (lf 54878863) (lf 54878863)) (node (lf 10703752285149224) (lf 38956) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 59089615) (lf 8315624722817032) (lf 59089615) (lf 59089615)) (node (lf 123505) (lf 6626779413372970) (lf 123505) (lf 123505))) (node (node (lf 49102491) (lf 221567) (lf 49102491) (lf 49102491)) (node (lf 24878343831) (lf 16517668313146) (lf 24878343831) (lf 24878343831)) (node (lf 111257) (lf 8316450161850382) (lf 111257) (lf 111257)) (node (lf 16807930421) (lf 8389847126954032) (lf 16807930421) (lf 16807930421))) (node (node (lf 7661178405) (lf 34142485580) (lf 7661178405) (lf 7661178405)) (node (lf 97855) (lf 17620544847892) (lf 97855) (lf 97855)) (node (lf 118467) (lf 9021512803721236) (lf 118467) (lf 118467)) (node (lf 130687) (lf 9023442317793340) (lf 130687) (lf 130687)))) (node (node (node (lf 43848327) (lf 203057) (lf 43848327) (lf 43848327)) (node (lf 8468585999) (lf 7048854174194728) (lf 8468585999) (lf 8468585999)) (node (lf 8177645701663880) (lf 16246171031632) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8812479994762410) (lf 9021514951204900) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9714463336047620) (lf 213345) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 5516420680164066322) (lf 7894104549651502) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128138514200037396) (lf 8386818101245960) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 15195218481) (lf 7331291494119466) (lf 15195218481) (lf 15195218481))) (node (node (lf 15281266963598) (lf 83500) (lf 15281266963598) (lf 15281266963598)) (node (lf 7664855593) (lf 66649164) (lf 7664855593) (lf 7664855593)) (node (lf 108235) (lf 6485214337452052) (lf 108235) (lf 108235)) (node (lf 64874167) (lf 8598067411450930) (lf 64874167) (lf 64874167))) (node (node (lf 14107828777) (lf 23393754136) (lf 14107828777) (lf 14107828777)) (node (lf 34275686071) (lf 15972892200996) (lf 34275686071) (lf 34275686071)) (node (lf 30722629) (lf 8596416264948772) (lf 30722629) (lf 30722629)) (node (lf 131713) (lf 9021519246172228) (lf 131713) (lf 131713)))) (node (node (node (lf 40178311) (lf 212283) (lf 40178311) (lf 40178311)) (node (lf 25682075307) (lf 27692932136) (lf 25682075307) (lf 25682075307)) (node (lf 6020685853485732878) (lf 5851894024521736) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195756111) (lf 6626778876502054) (lf 15195756111) (lf 15195756111))) (node (node (lf 41758355) (lf 207213) (lf 41758355) (lf 41758355)) (node (lf 8201201173) (lf 47737908) (lf 8201201173) (lf 8201201173)) (node (lf 60951) (lf 8319473013542920) (lf 60951) (lf 60951)) (node (lf 34557255377) (lf 8601364872617002) (lf 34557255377) (lf 34557255377))) (node (node (lf 7125357093) (lf 99892) (lf 7125357093) (lf 7125357093)) (node (lf 5658706694147429402) (lf 14183076239432) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113365) (lf 8596688995374100) (lf 113365) (lf 113365)) (node (lf 67490521) (lf 8316593237949496) (lf 67490521) (lf 67490521))) (node (node (lf 24874666633) (lf 13764316401688) (lf 24874666633) (lf 24874666633)) (node (lf 104131) (lf 15349183967274) (lf 104131) (lf 104131)) (node (lf 27577895) (lf 6626778608066596) (lf 27577895) (lf 27577895)) (node (lf 207763) (lf 9023997979191400) (lf 207763) (lf 207763)))) (node (node (node (lf 9505146765057542) (lf 211273) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 32128196263) (lf 14178793331752) (lf 32128196263) (lf 32128196263)) (node (lf 10892384841) (lf 7329775102217224) (lf 10892384841) (lf 10892384841)) (node (lf 34288819943) (lf 8175715893671974) (lf 34288819943) (lf 34288819943))) (node (node (lf 24870464137) (lf 215971) (lf 24870464137) (lf 24870464137)) (node (lf 5552520258781471780) (lf 28501911606) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 8670640303869078) (lf 8314800894396430) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 9023792654426288) (lf 8175717235849264) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 5299825134215644166) (lf 55674452) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 6697975103968410) (lf 15346759126024) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 17622443342032) (lf 9019451219403796) (lf 17622443342032) (lf 17622443342032)) (node (lf 66975419) (lf 8176268602279996) (lf 66975419) (lf 66975419))) (node (node (lf 5370334616419582986) (lf 8948396622106654) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 54365831) (lf 16247773255728) (lf 54365831) (lf 54365831)) (node (lf 12674084653025320) (lf 8597240898675748) (lf 12674084653025320) (lf 12674084653025320)) (lf 205077))))) (node (node (node (node (node (lf 5637) (lf 213279) (lf 5637) (lf 5637)) (node (lf 31590276779) (lf 23395327006) (lf 31590276779) (lf 31590276779)) (node (lf 14112034313) (lf 16795918985266) (lf 14112034313) (lf 14112034313)) (node (lf 63296231) (lf 7331015810904100) (lf 63296231) (lf 63296231))) (node (node (lf 54345359) (lf 212301) (lf 54345359) (lf 54345359)) (node (lf 8385998717799566) (lf 23367539756) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 15192072783) (lf 6626362533106696) (lf 15192072783) (lf 15192072783)) (node (lf 32409231023) (lf 6909215927991334) (lf 32409231023) (lf 32409231023))) (node (node (lf 14868143221908) (lf 213919) (lf 14868143221908) (lf 14868143221908)) (node (lf 8470687271) (lf 24460171318) (lf 8470687271) (lf 8470687271)) (node (lf 25473561) (lf 8314938333350926) (lf 25473561) (lf 25473561)) (node (lf 30729779) (lf 8316592164207664) (lf 30729779) (lf 30729779))) (node (node (lf 31050257063) (lf 83580) (lf 31050257063) (lf 31050257063)) (node (lf 8809174868251802) (lf 14527762571272) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 54887) (lf 8597651068055572) (lf 54887) (lf 54887)) (node (lf 17346914925) (lf 8177093236006972) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 18092549) (lf 199979) (lf 18092549) (lf 18092549)) (node (lf 5408123594653062180) (lf 34132786206) (lf 5408123594653062180) (lf 5408123594653062180)) (node (lf 31327621829) (lf 16246165788732) (lf 31327621829) (lf 31327621829)) (node (lf 28628523) (lf 8598065532402724) (lf 28628523) (lf 28628523))) (node (node (lf 27963497608) (lf 218453) (lf 27963497608) (lf 27963497608)) (node (lf 32392961705) (lf 63532) (lf 32392961705) (lf 32392961705)) (node (lf 63292113) (lf 8175024672367624) (lf 63292113) (lf 63292113)) (node (lf 17343766121) (lf 8597104265027626) (lf 17343766121) (lf 17343766121))) (node (node (lf 96917) (lf 51195928) (lf 96917) (lf 96917)) (node (lf 24878337687) (lf 27701320776) (lf 24878337687) (lf 24878337687)) (node (lf 63051) (lf 7331837491841038) (lf 63051) (lf 63051)) (node (lf 64342741) (lf 9023990462998576) (lf 64342741) (lf 64342741))) (node (node (lf 14105727527) (lf 7469964983286808) (lf 14105727527) (lf 14105727527)) (node (lf 17062196783) (lf 14523474927652) (lf 17062196783) (lf 17062196783)) (node (lf 124611) (lf 9023436949084180) (lf 124611) (lf 124611)) (node (lf 6886012573489609790) (lf 8176268870715454) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 43855495) (lf 205107) (lf 43855495) (lf 43855495)) (node (lf 14910510631) (lf 8948810281147432) (lf 14910510631) (lf 14910510631)) (node (lf 14651005509) (lf 17623916806252) (lf 14651005509) (lf 14651005509)) (node (lf 15195216429) (lf 8390120394250276) (lf 15195216429) (lf 15195216429))) (node (node (lf 55913107) (lf 197987) (lf 55913107) (lf 55913107)) (node (lf 32664020627) (lf 30110433326) (lf 32664020627) (lf 32664020627)) (node (lf 29718055573) (lf 8175849306094600) (lf 29718055573) (lf 29718055573)) (node (lf 6633810031209926736) (lf 9020141366966314) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 75546654) (lf 51181612) (lf 75546654) (lf 75546654)) (node (lf 10981448363298840) (lf 34145369166) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 128667) (lf 8596276678510612) (lf 128667) (lf 128667)) (node (lf 64875241) (lf 8601228507404338) (lf 64875241) (lf 64875241))) (node (node (lf 22726658697) (lf 15413589075992) (lf 22726658697) (lf 22726658697)) (node (lf 34275684015) (lf 16797525927972) (lf 34275684015) (lf 34275684015)) (node (lf 61196997) (lf 6626366291203108) (lf 61196997) (lf 61196997)) (node (lf 67501809) (lf 8319482677219408) (lf 67501809) (lf 67501809)))) (node (node (node (lf 44380809) (lf 201023) (lf 44380809) (lf 44380809)) (node (lf 32124526247) (lf 34135407656) (lf 32124526247) (lf 32124526247)) (node (lf 28105870991) (lf 6625950216243208) (lf 28105870991) (lf 28105870991)) (node (lf 17074804303) (lf 6626916315456550) (lf 17074804303) (lf 17074804303))) (node (node (lf 6414433838244998) (lf 207215) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8202250789) (lf 55617588) (lf 8202250789) (lf 8202250789)) (node (lf 126681) (lf 9023985094289416) (lf 126681) (lf 126681)) (node (lf 32408720049) (lf 8597242509288496) (lf 32408720049) (lf 32408720049))) (node (node (lf 5263726380768838660) (lf 48842298) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33738816187) (lf 8458844703336520) (lf 33738816187) (lf 33738816187)) (node (lf 115423) (lf 7330463907602452) (lf 115423) (lf 115423)) (node (lf 17625267687608) (lf 9021517635559480) (lf 17625267687608) (lf 17625267687608))) (node (node (lf 31319216777) (lf 7895475986406424) (lf 31319216777) (lf 31319216777)) (node (lf 5840189336935760900) (lf 14527771484202) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64869095) (lf 8315628480913444) (lf 64869095) (lf 64869095)) (lf 201993)))) (node (node (node (node (lf 9735) (lf 199973) (lf 9735) (lf 9735)) (node (lf 31455794850) (lf 15414394382366) (lf 31455794850) (lf 31455794850)) (node (lf 11964549641) (lf 14318369022008) (lf 11964549641) (lf 11964549641)) (node (lf 63296229) (lf 8597653215539236) (lf 63296229) (lf 63296229))) (node (node (lf 27829026447) (lf 210255) (lf 27829026447) (lf 27829026447)) (node (lf 90673) (lf 26862446636) (lf 90673) (lf 90673)) (node (lf 15192072777) (lf 8315212405953544) (lf 15192072777) (lf 15192072777)) (node (lf 34288279215) (lf 9021515219640358) (lf 34288279215) (lf 34288279215))) (node (node (lf 8140307) (lf 221565) (lf 8140307) (lf 8140307)) (node (lf 15986353703) (lf 27697650746) (lf 15986353703) (lf 15986353703)) (node (lf 111317) (lf 9018900658279438) (lf 111317) (lf 111317)) (node (lf 65922739) (lf 8176266991667248) (lf 65922739) (lf 65922739))) (node (node (lf 6415535501558918) (lf 26894702664) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 16793237037) (lf 17620541702152) (lf 16793237037) (lf 16793237037)) (node (lf 118501) (lf 8597925945964564) (lf 118501) (lf 118501)) (node (lf 16807942717) (lf 9021518172430396) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 69127) (lf 212269) (lf 69127) (lf 69127)) (node (lf 6589011495) (lf 8952244912832542) (lf 6589011495) (lf 6589011495)) (node (lf 31325522569) (lf 17617452574268) (lf 31325522569) (lf 31325522569)) (node (lf 62248651) (lf 8317002870458404) (lf 62248651) (lf 62248651))) (node (node (lf 39660179) (lf 214359) (lf 39660179) (lf 39660179)) (node (lf 91699) (lf 30089975852) (lf 91699) (lf 91699)) (node (lf 109267) (lf 8316174478635016) (lf 109267) (lf 109267)) (node (lf 17343766065) (lf 6627329169190954) (lf 17343766065) (lf 17343766065))) (node (node (lf 29577262228) (lf 42810398) (lf 29577262228) (lf 29577262228)) (node (lf 6697699689188502) (lf 52492360) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 114397) (lf 8390117441460238) (lf 114397) (lf 114397)) (node (lf 33353271) (lf 8597655094587442) (lf 33353271) (lf 33353271))) (node (node (lf 7663276581) (lf 11565293129752) (lf 7663276581) (lf 7663276581)) (node (lf 17062194719) (lf 14524548673572) (lf 17062194719) (lf 17062194719)) (node (lf 117349) (lf 6203878945082404) (lf 117349) (lf 117349)) (node (lf 34560925375) (lf 8601230118017086) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 9808654857) (lf 210231) (lf 9808654857) (lf 9808654857)) (node (lf 8468057615) (lf 14178781259816) (lf 8468057615) (lf 8468057615)) (node (lf 11688645606021706) (lf 6624438387743752) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32274502884) (lf 9023576535522340) (lf 32274502884) (lf 32274502884))) (node (node (lf 8139287) (lf 199017) (lf 8139287) (lf 8139287)) (node (lf 16655124874386) (lf 7261747920015406) (lf 16655124874386) (lf 16655124874386)) (node (lf 8600134121530516) (lf 8387367857063944) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409246441) (lf 7331841249937450) (lf 32409246441) (lf 32409246441))) (node (node (lf 22051) (lf 51207214) (lf 22051) (lf 22051)) (node (lf 48583321) (lf 34146942036) (lf 48583321) (lf 48583321)) (node (lf 25475661) (lf 8314939138657300) (lf 25475661) (lf 25475661)) (node (lf 64869049) (lf 6909080904955960) (lf 64869049) (lf 64869049))) (node (node (lf 31319216807) (lf 39884824) (lf 31319216807) (lf 31319216807)) (node (lf 17480431529134) (lf 15348109172774) (lf 17480431529134) (lf 17480431529134)) (node (lf 62245541) (lf 8174478674646052) (lf 62245541) (lf 62245541)) (node (lf 34560663776) (lf 8390126299830352) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 13766483841670) (lf 222127) (lf 13766483841670) (lf 13766483841670)) (node (lf 25681548967) (lf 8458015774642216) (lf 25681548967) (lf 25681548967)) (node (lf 32132402831) (lf 8314800089090056) (lf 32132402831) (lf 32132402831)) (node (lf 6597710796861000750) (lf 7331016079339558) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 14955029) (lf 216433) (lf 14955029) (lf 14955029)) (node (lf 15718443557) (lf 66649140) (lf 15718443557) (lf 15718443557)) (node (lf 108183) (lf 5851894829828110) (lf 108183) (lf 108183)) (node (lf 34557252305) (lf 8316179847344176) (lf 34557252305) (lf 34557252305))) (node (node (lf 30645766818) (lf 52528712) (lf 30645766818) (lf 30645766818)) (node (lf 25416259227) (lf 16520352668748) (lf 25416259227) (lf 25416259227)) (node (lf 115297) (lf 6486176410133524) (lf 115297) (lf 115297)) (node (lf 17624996098232) (lf 9023991536740408) (lf 17624996098232) (lf 17624996098232))) (node (node (lf 8174891678910600) (lf 11566092144670) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 30657317570) (lf 16795916888106) (lf 30657317570) (lf 30657317570)) (node (lf 62770887) (lf 6486178557617188) (lf 62770887) (lf 62770887)) (lf 197903)))) (node (node (node (node (lf 75399) (lf 208165) (lf 75399) (lf 75399)) (node (lf 14642600491) (lf 7894102402167838) (lf 14642600491) (lf 14642600491)) (node (lf 5912387943877872708) (lf 16795920558136) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61196969) (lf 7331290688813092) (lf 61196969) (lf 61196969))) (node (node (lf 107151) (lf 218447) (lf 107151) (lf 107151)) (node (lf 15179471401) (lf 47737900) (lf 15179471401) (lf 15179471401)) (node (lf 32401366729) (lf 6908249828777992) (lf 32401366729) (lf 32401366729)) (node (lf 8953355324464302) (lf 9023439365003302) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 79507) (lf 215423) (lf 79507) (lf 79507)) (node (lf 5588619561984085014) (lf 48822330) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59093657) (lf 6909075267811342) (lf 59093657) (lf 59093657)) (node (lf 16807945781) (lf 8388197859500080) (lf 16807945781) (lf 16807945781))) (node (node (lf 8104935922943110) (lf 30107549772) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 21732013667372) (lf 15346493835284) (lf 21732013667372) (lf 21732013667372)) (node (lf 117411) (lf 9020275853130772) (lf 117411) (lf 117411)) (node (lf 6849983639568037948) (lf 9023167439884348) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 18632199) (lf 219439) (lf 18632199) (lf 18632199)) (node (lf 8468586023) (lf 11979751185448) (lf 8468586023) (lf 8468586023)) (node (lf 7614145052117128) (lf 17622166470718) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772907) (lf 8317827504185380) (lf 62772907) (lf 62772907))) (node (node (lf 7400970914441363) (lf 212315) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15450533427) (lf 45639726) (lf 15450533427) (lf 15450533427)) (node (lf 109141) (lf 7331286930716680) (lf 109141) (lf 109141)) (node (lf 15195230769) (lf 9019866489057322) (lf 15195230769) (lf 15195230769))) (node (node (lf 25677346447) (lf 51204136) (lf 25677346447) (lf 25677346447)) (node (lf 8668436978551958) (lf 58769484) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 113307) (lf 5992633124538388) (lf 113307) (lf 113307)) (node (lf 126695) (lf 8597929972496434) (lf 126695) (lf 126695))) (node (node (lf 14107824677) (lf 20414748696) (lf 14107824677) (lf 14107824677)) (node (lf 11197297449262110) (lf 15349987703844) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 27576869) (lf 7329778860313636) (lf 27576869) (lf 27576869)) (node (lf 9024756338244798) (lf 9023992342046782) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 4758337233296296964) (lf 201017) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5444222897855681574) (lf 25008567336) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 14919441935) (lf 7328538151626760) (lf 14919441935) (lf 14919441935)) (node (lf 62248164) (lf 6907841538446374) (lf 62248164) (lf 62248164))) (node (node (lf 41759383) (lf 207209) (lf 41759383) (lf 41759383)) (node (lf 7664330261) (lf 8459665847402542) (lf 7664330261) (lf 7664330261)) (node (lf 61017) (lf 8388192490790920) (lf 61017) (lf 61017)) (node (lf 34557255401) (lf 8390121199556650) (lf 34557255401) (lf 34557255401))) (node (node (lf 87715) (lf 26659) (lf 87715) (lf 87715)) (node (lf 8471737899) (lf 62978160) (lf 8471737899) (lf 8471737899)) (node (lf 32815693) (lf 6485626654315540) (lf 32815693) (lf 32815693)) (node (lf 64344793) (lf 8386824543696952) (lf 64344793) (lf 64344793))) (node (node (lf 24876765861) (lf 32252157976) (lf 24876765861) (lf 24876765861)) (node (lf 35395) (lf 15348110221354) (lf 35395) (lf 35395)) (node (lf 8601235784829092) (lf 9018903611069476) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 203659) (lf 8390129521055848) (lf 203659) (lf 203659)))) (node (node (node (lf 9502945590383622) (lf 204101) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 32128196267) (lf 16515252394024) (lf 32128196267) (lf 32128196267)) (node (lf 8389164252630158) (lf 6274243931687944) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6597710727469374510) (lf 6697972254930982) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 20574972553) (lf 200053) (lf 20574972553) (lf 20574972553)) (node (lf 15719492117) (lf 26891292726) (lf 15719492117) (lf 15719492117)) (node (lf 126663) (lf 6625951021549582) (lf 126663) (lf 126663)) (node (lf 9023792654438608) (lf 6697973597108272) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 7394316839) (lf 54041667) (lf 7394316839) (lf 7394316839)) (node (lf 33738815147) (lf 15420844195918) (lf 33738815147) (lf 33738815147)) (node (lf 9022690991124688) (lf 8175026282980372) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 33355323) (lf 8316593774820412) (lf 33355323) (lf 33355323))) (node (node (lf 87595) (lf 7892865451577374) (lf 87595) (lf 87595)) (node (lf 60658375) (lf 15349722413104) (lf 60658375) (lf 60658375)) (node (lf 8671741968485542) (lf 7330603494040612) (lf 8671741968485542) (lf 8671741968485542)) (lf 208143)))) (node (node (node (node (lf 99987) (lf 204071) (lf 99987) (lf 99987)) (node (lf 8200149541) (lf 28495620126) (lf 8200149541) (lf 8200149541)) (node (lf 28104298181) (lf 15352409923644) (lf 28104298181) (lf 28104298181)) (node (lf 61182633) (lf 8597928093448228) (lf 61182633) (lf 61182633))) (node (node (lf 90761) (lf 211285) (lf 90761) (lf 90761)) (node (lf 20905766181932) (lf 54041644) (lf 20905766181932) (lf 20905766181932)) (node (lf 63283919) (lf 8385993467518984) (lf 63283919) (lf 63283919)) (node (lf 15195757161) (lf 6697148158074922) (lf 15195757161) (lf 15195757161))) (node (node (lf 49100435) (lf 83523) (lf 49100435) (lf 49100435)) (node (lf 33200369331) (lf 24997042234) (lf 33200369331) (lf 33200369331)) (node (lf 47691) (lf 8386818906552334) (lf 47691) (lf 47691)) (node (lf 13097123365570612) (lf 8390122004863024) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 5513169417) (lf 30115952736) (lf 5513169417) (lf 5513169417)) (node (lf 8471211567) (lf 17622155460628) (lf 8471211567) (lf 8471211567)) (node (lf 118435) (lf 8319474624155668) (lf 118435) (lf 118435)) (node (lf 17347436095) (lf 8601367288536124) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 52236935) (lf 208177) (lf 52236935) (lf 52236935)) (node (lf 14914708015) (lf 11979757476904) (lf 14914708015) (lf 14914708015)) (node (lf 8177645701662856) (lf 16247781644368) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 121453) (lf 8319476771639332) (lf 121453) (lf 121453))) (node (node (lf 4974933052512019460) (lf 215393) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420955041973266) (lf 26889195566) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6128983214411523092) (lf 8597924335351816) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17343763025) (lf 8175716430542890) (lf 17343763025) (lf 17343763025))) (node (node (lf 15281266961550) (lf 99884) (lf 15281266961550) (lf 15281266961550)) (node (lf 7664855577) (lf 28508203086) (lf 7664855577) (lf 7664855577)) (node (lf 128723) (lf 6625951826855956) (lf 128723) (lf 128723)) (node (lf 66973415) (lf 9020279879662642) (lf 66973415) (lf 66973415))) (node (node (lf 14105727497) (lf 39872536) (lf 14105727497) (lf 14105727497)) (node (lf 25684696735) (lf 16246159497252) (lf 25684696735) (lf 25684696735)) (node (lf 30722597) (lf 9018628733160484) (lf 30722597) (lf 30722597)) (node (lf 17347443313) (lf 8319481066606660) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 44372615) (lf 220475) (lf 44372615) (lf 44372615)) (node (lf 23802500751) (lf 28498241576) (lf 23802500751) (lf 23802500751)) (node (lf 6020685853485730830) (lf 5992631513925640) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195756079) (lf 7330466323521574) (lf 15195756079) (lf 15195756079))) (node (node (lf 48049811) (lf 197999) (lf 48049811) (lf 48049811)) (node (lf 15719492147) (lf 48788532) (lf 15719492147) (lf 15719492147)) (node (lf 6165082517612825622) (lf 9023160460562440) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557255345) (lf 9023989657692202) (lf 34557255345) (lf 34557255345))) (node (node (lf 13569905189) (lf 47793718) (lf 13569905189) (lf 13569905189)) (node (lf 5660817894048293930) (lf 15420031539272) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 49759) (lf 9018901463585812) (lf 49759) (lf 49759)) (node (lf 67490489) (lf 8598068216757304) (lf 67490489) (lf 67490489))) (node (node (lf 31321313957) (lf 7895063669542936) (lf 31321313957) (lf 31321313957)) (node (lf 100933) (lf 14525087119402) (lf 100933) (lf 100933)) (node (lf 29150759) (lf 6697147352768548) (lf 29150759) (lf 29150759)) (node (lf 215971) (lf 9023586199198828) (lf 215971) (lf 215971)))) (node (node (node (lf 41754247) (lf 213321) (lf 41754247) (lf 41754247)) (node (lf 32123997839) (lf 8951009304419368) (lf 32123997839) (lf 32123997839)) (node (lf 13040393805) (lf 8174200038640648) (lf 13040393805) (lf 13040393805)) (node (lf 32409243343) (lf 8316453383075878) (lf 32409243343) (lf 32409243343))) (node (node (lf 29173822101) (lf 199555) (lf 29173822101) (lf 29173822101)) (node (lf 5552520258781471764) (lf 30112530486) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 25473621) (lf 8596275873204238) (lf 25473621) (lf 25473621)) (node (lf 9023792653377712) (lf 8316454725253168) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 5299825683971458054) (lf 58803808) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8809175004832938) (lf 14522662278152) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 17622443339984) (lf 6627326216400916) (lf 17622443339984) (lf 17622443339984)) (node (lf 65922747) (lf 8317006091683900) (lf 65922747) (lf 65922747))) (node (node (lf 5372024291182269986) (lf 21220055070) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 60657287) (lf 17622162800688) (lf 60657287) (lf 60657287)) (node (lf 6489131342348980264) (lf 9019453366887460) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 206101))))) (node (node (node (node (node (lf 9733) (lf 218399) (lf 9733) (lf 9733)) (node (lf 25010198178) (lf 7893277768440862) (lf 25010198178) (lf 25010198178)) (node (lf 14114132549) (lf 16797529598002) (lf 14114132549) (lf 14114132549)) (node (lf 32407670473) (lf 8175440747327524) (lf 32407670473) (lf 32407670473))) (node (node (lf 54353551) (lf 215373) (lf 54353551) (lf 54353551)) (node (lf 8386960926004366) (lf 45636652) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 13040392777) (lf 6696731277808648) (lf 13040392777) (lf 13040392777)) (node (lf 34288293551) (lf 9020278269049894) (lf 34288293551) (lf 34288293551))) (node (node (lf 7612489329617032) (lf 215421) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 7664848407) (lf 8952248134058038) (lf 7664848407) (lf 7664848407)) (node (lf 23368217) (lf 9018625780370446) (lf 23368217) (lf 23368217)) (node (lf 65923827) (lf 8598067143015472) (lf 65923827) (lf 65923827))) (node (node (lf 24606232199) (lf 99964) (lf 24606232199) (lf 24606232199)) (node (lf 96829) (lf 14311929716744) (lf 96829) (lf 96829)) (node (lf 58983) (lf 9019863536267284) (lf 58983) (lf 58983)) (node (lf 17346914877) (lf 8317830725410876) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 9710085) (lf 203051) (lf 9710085) (lf 9710085)) (node (lf 10562741395018788) (lf 16513910216734) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 28104297097) (lf 16243057802812) (lf 28104297097) (lf 28104297097)) (node (lf 29152811) (lf 9020278000614436) (lf 29152811) (lf 29152811))) (node (node (lf 75283) (lf 221525) (lf 75283) (lf 75283)) (node (lf 63267503) (lf 66649132) (lf 63267503) (lf 63267503)) (node (lf 16522794081480) (lf 8597237140579336) (lf 16522794081480) (lf 16522794081480)) (node (lf 15195755089) (lf 9019316733239338) (lf 15195755089) (lf 15195755089))) (node (node (lf 113301) (lf 13770107686936) (lf 113301) (lf 113301)) (node (lf 33200369319) (lf 28506630216) (lf 33200369319) (lf 33200369319)) (node (lf 38427) (lf 8387368662370318) (lf 38427) (lf 38427)) (node (lf 32946899156) (lf 6627330242932786) (lf 32946899156) (lf 32946899156))) (node (node (lf 7661178377) (lf 11565286838296) (lf 7661178377) (lf 7661178377)) (node (lf 17062196767) (lf 15348108648484) (lf 17062196767) (lf 17062196767)) (node (lf 124579) (lf 9023574388038676) (lf 124579) (lf 124579)) (node (lf 6885977045520137278) (lf 8177093504442430) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 52252295) (lf 211253) (lf 52252295) (lf 52252295)) (node (lf 8468059663) (lf 12804386482216) (lf 8468059663) (lf 8468059663)) (node (lf 5984586550283113540) (lf 17623919951980) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16805829165) (lf 8601226628356132) (lf 16805829165) (lf 16805829165))) (node (node (lf 55915157) (lf 200035) (lf 55915157) (lf 55915157)) (node (lf 12806297306258) (lf 32257925166) (lf 12806297306258) (lf 12806297306258)) (node (lf 32939281045) (lf 8386955540200456) (lf 32939281045) (lf 32939281045)) (node (lf 6633810031209926704) (lf 8316591358901290) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 83491) (lf 13424771230766) (lf 83491) (lf 83491)) (node (lf 24878338713) (lf 30120394836) (lf 24878338713) (lf 24878338713)) (node (lf 8811378329097370) (lf 9018489146722324) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 64875193) (lf 9023440975616050) (lf 64875193) (lf 64875193))) (node (node (lf 31317118629) (lf 24467500056) (lf 31317118629) (lf 31317118629)) (node (lf 34275683999) (lf 17620549042212) (lf 34275683999) (lf 34275683999)) (node (lf 61196965) (lf 6696735035905060) (lf 61196965) (lf 61196965)) (node (lf 67501793) (lf 8389851421921360) (lf 67501793) (lf 67501793)))) (node (node (node (lf 52769417) (lf 203071) (lf 52769417) (lf 52769417)) (node (lf 25682075279) (lf 13766463885352) (lf 25682075279) (lf 25682075279)) (node (lf 32132404935) (lf 6907425195051016) (lf 32132404935) (lf 32132404935)) (node (lf 17074804271) (lf 8175028698899494) (lf 17074804271) (lf 17074804271))) (node (node (lf 78361) (lf 209263) (lf 78361) (lf 78361)) (node (lf 8202250773) (lf 58769460) (lf 8202250773) (lf 8202250773)) (node (lf 111255) (lf 5850795318192142) (lf 111255) (lf 111255)) (node (lf 34557254353) (lf 6627329974497328) (lf 34557254353) (lf 34557254353))) (node (node (lf 5263726381305709572) (lf 51213370) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25416263339) (lf 8459669337063496) (lf 25416263339) (lf 25416263339)) (node (lf 114383) (lf 8315626333429780) (lf 114383) (lf 114383)) (node (lf 17625267679416) (lf 8390123078604856) (lf 17625267679416) (lf 17625267679416))) (node (node (lf 31321313929) (lf 7895888303269912) (lf 31321313929) (lf 31321313929)) (node (lf 28506688194) (lf 15971283161130) (lf 28506688194) (lf 28506688194)) (node (lf 61198023) (lf 8385997225615396) (lf 61198023) (lf 61198023)) (lf 204041)))) (node (node (node (node (lf 34315) (lf 202021) (lf 34315) (lf 34315)) (node (lf 16105367754402) (lf 24469072926) (lf 16105367754402) (lf 16105367754402)) (node (lf 14112033289) (lf 15972897443896) (lf 14112033289) (lf 14112033289)) (node (lf 32407669449) (lf 9019865683750948) (lf 32407669449) (lf 32407669449))) (node (node (lf 14179607584390) (lf 213327) (lf 14179607584390) (lf 14179607584390)) (node (lf 6589012521) (lf 19949612) (lf 6589012521) (lf 6589012521)) (node (lf 11829656495364168) (lf 8385581150655496) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 8953355324476622) (lf 9023164487094310) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 15482395) (lf 210303) (lf 15482395) (lf 15482395)) (node (lf 5586648824694721558) (lf 28502960186) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 56994457) (lf 6626775655276558) (lf 56994457) (lf 56994457)) (node (lf 8813030826419378) (lf 8317004481071152) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 8104935923207842) (lf 14183106911304) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 16793233965) (lf 17622152314888) (lf 16793233965) (lf 16793233965)) (node (lf 120549) (lf 9020138414176276) (lf 120549) (lf 120549)) (node (lf 6849983639570143324) (lf 8319479992864828) (lf 6849983639570143324) (lf 6849983639570143324)))) (node (node (node (lf 3936775) (lf 216365) (lf 3936775) (lf 3936775)) (node (lf 8468586027) (lf 16513913380894) (lf 8468586027) (lf 8468586027)) (node (lf 31327621769) (lf 17620555333692) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 8598477849266212) (lf 62248619) (lf 62248619))) (node (node (lf 47000211) (lf 217431) (lf 47000211) (lf 47000211)) (node (lf 7933291059) (lf 32241653804) (lf 7933291059) (lf 7933291059)) (node (lf 108227) (lf 9019861925654536) (lf 108227) (lf 108227)) (node (lf 15195742769) (lf 6697697913892906) (lf 15195742769) (lf 15195742769))) (node (node (lf 81439) (lf 51199006) (lf 81439) (lf 81439)) (node (lf 8668436978558118) (lf 34143796296) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 113363) (lf 8601223675566094) (lf 113363) (lf 113363)) (node (lf 31247927) (lf 9019867562799154) (lf 31247927) (lf 31247927))) (node (node (lf 6587435529) (lf 7470652178059288) (lf 6587435529) (lf 6587435529)) (node (lf 17062190623) (lf 15349182394404) (lf 17062190623) (lf 17062190623)) (node (lf 28627557) (lf 6274247689784356) (lf 28627557) (lf 28627557)) (node (lf 34290392767) (lf 9023442586228798) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 9291426234108932) (lf 214327) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 14914706983) (lf 17477328726056) (lf 14914706983) (lf 14914706983)) (node (lf 11688645606021700) (lf 7328125834763272) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32274502884) (lf 9023988852385828) (lf 32274502884) (lf 32274502884))) (node (node (lf 14430743) (lf 201065) (lf 14430743) (lf 14430743)) (node (lf 8527424342803602) (lf 7895066622332974) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8599858840176788) (lf 8598474091169800) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557255405) (lf 8317828309491754) (lf 34557255405) (lf 34557255405))) (node (node (lf 26147) (lf 13770113454126) (lf 26147) (lf 26147)) (node (lf 24878076056) (lf 32271032416) (lf 24878076056) (lf 24878076056)) (node (lf 32817757) (lf 8596414117465108) (lf 32817757) (lf 32817757)) (node (lf 67496681) (lf 7331293373167672) (lf 67496681) (lf 67496681))) (node (node (lf 24874667657) (lf 27688737816) (lf 24874667657) (lf 24874667657)) (node (lf 17480431529118) (lf 15349182918694) (lf 17480431529118) (lf 17480431529118)) (node (lf 64342725) (lf 8315216164049956) (lf 64342725) (lf 64342725)) (node (lf 197891) (lf 9023445002147920) (lf 197891) (lf 197891)))) (node (node (node (lf 11279883) (lf 198981) (lf 11279883) (lf 11279883)) (node (lf 23533014671) (lf 13766476468264) (lf 23533014671) (lf 23533014671)) (node (lf 8389164252632262) (lf 8596275067897864) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597218146260130862) (lf 8175441015762982) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 7656974857) (lf 218023) (lf 7656974857) (lf 7656974857)) (node (lf 15718443541) (lf 28486707252) (lf 15718443541) (lf 15718443541)) (node (lf 114375) (lf 5992632319232014) (lf 114375) (lf 114375)) (node (lf 34557252273) (lf 8386548592046128) (lf 34557252273) (lf 34557252273))) (node (node (lf 30645766818) (lf 83532) (lf 30645766818) (lf 30645766818)) (node (lf 33738290859) (lf 16522768597068) (lf 33738290859) (lf 33738290859)) (node (lf 33866333) (lf 6626913899537428) (lf 33866333) (lf 33866333)) (node (lf 128635) (lf 6909218880781372) (lf 128635) (lf 128635))) (node (node (lf 8175441434724488) (lf 6415121812836382) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 101959) (lf 17620550615082) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 6626916047021092) (lf 62770855) (lf 62770855)) (lf 203023)))) (node (node (node (node (lf 83591) (lf 197927) (lf 83591) (lf 83591)) (node (lf 8199099941) (lf 26885001246) (lf 8199099941) (lf 8199099941)) (node (lf 5911824443228325896) (lf 16797531170872) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 63296201) (lf 8175715625236516) (lf 63296201) (lf 63296201))) (node (node (lf 46472841) (lf 203089) (lf 46472841) (lf 46472841)) (node (lf 20897309677608) (lf 48788524) (lf 20897309677608) (lf 20897309677608)) (node (lf 54894281) (lf 7330462296989704) (lf 54894281) (lf 54894281)) (node (lf 8953355323415726) (lf 6274935689863210) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 95899) (lf 217471) (lf 95899) (lf 95899)) (node (lf 25684176563) (lf 34140126266) (lf 25684176563) (lf 25684176563)) (node (lf 111305) (lf 7331287736023054) (lf 111305) (lf 111305)) (node (lf 16807938645) (lf 8599304093605936) (lf 16807938645) (lf 16807938645))) (node (node (lf 86569) (lf 32263430220) (lf 86569) (lf 86569)) (node (lf 11126790997698604) (lf 14522665423892) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 120551) (lf 8317825356701716) (lf 120551) (lf 120551)) (node (lf 6849877879488034876) (lf 8390123615475772) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 37556871) (lf 198961) (lf 37556871) (lf 37556871)) (node (lf 6589009423) (lf 6415535471877160) (lf 6589009423) (lf 6589009423)) (node (lf 8177095005538440) (lf 17620557430852) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65918635) (lf 8388196248887332) (lf 65918635) (lf 65918635))) (node (node (lf 76309) (lf 207763) (lf 76309) (lf 76309)) (node (lf 5514450355327091730) (lf 24473267246) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15725791765) (lf 8175711867140104) (lf 15725791765) (lf 15725791765)) (node (lf 17343765073) (lf 6697972791801898) (lf 17343765073) (lf 17343765073))) (node (node (lf 15277104901262) (lf 14178803555368) (lf 15277104901262) (lf 15277104901262)) (node (lf 8668436843023510) (lf 62971980) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114379) (lf 6203739358644244) (lf 114379) (lf 114379)) (node (lf 126647) (lf 9020142440708146) (lf 126647) (lf 126647))) (node (node (lf 14103628297) (lf 12802238994456) (lf 14103628297) (lf 14103628297)) (node (lf 25684700847) (lf 14527769911332) (lf 25684700847) (lf 25684700847)) (node (lf 28625477) (lf 8174203796737060) (lf 28625477) (lf 28625477)) (node (lf 9024755801373886) (lf 8317831799152708) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 9293627408781830) (lf 205113) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 5444222897855679502) (lf 26887622696) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 6020685853485732934) (lf 8313700577454088) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 63036132) (lf 9018903879504934) (lf 63036132) (lf 63036132))) (node (node (lf 40185479) (lf 209257) (lf 40185479) (lf 40185479)) (node (lf 15718443571) (lf 8952247060316206) (lf 15718443571) (lf 15718443571)) (node (lf 45591) (lf 8599298724896776) (lf 45591) (lf 45591)) (node (lf 32409244369) (lf 8601227433662506) (lf 32409244369) (lf 32409244369))) (node (node (lf 91811) (lf 83508) (lf 91811) (lf 91811)) (node (lf 8202774059) (lf 34154282096) (lf 8202774059) (lf 8202774059)) (node (lf 59095765) (lf 7330051590738964) (lf 59095765) (lf 59095765)) (node (lf 64344761) (lf 8597930777802808) (lf 64344761) (lf 64344761))) (node (node (lf 23800924809) (lf 39909400) (lf 23800924809) (lf 23800924809)) (node (lf 101059) (lf 14523744937002) (lf 101059) (lf 101059)) (node (lf 118375) (lf 6274934884556836) (lf 118375) (lf 118375)) (node (lf 205711) (lf 8601235755161704) (lf 205711) (lf 205711)))) (node (node (node (lf 9505146761122822) (lf 206149) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 32123999887) (lf 7895478133890088) (lf 32123999887) (lf 32123999887)) (node (lf 8389164117101710) (lf 6485350165793800) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819947) (lf 6909078489036838) (lf 34288819947) (lf 34288819947))) (node (node (lf 24870465173) (lf 205173) (lf 24870465173) (lf 24870465173)) (node (lf 15717386773) (lf 47749174) (lf 15717386773) (lf 15717386773)) (node (lf 102039) (lf 7329638468569102) (lf 102039) (lf 102039)) (node (lf 9023792654438576) (lf 6909079831214128) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 5298136284355380230) (lf 54101582) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25145726619) (lf 16522771751008) (lf 25145726619) (lf 25145726619)) (node (lf 15491736383696) (lf 8315763772384276) (lf 15491736383696) (lf 15491736383696)) (node (lf 66975475) (lf 9020281221839932) (lf 66975475) (lf 66975475))) (node (node (lf 7931189803) (lf 8455815409192990) (lf 7931189803) (lf 7931189803)) (node (lf 52792967) (lf 15972895346736) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 8175028430464036) (lf 119401) (lf 119401)) (lf 214291)))) (node (node (node (node (lf 26080781446) (lf 207143) (lf 26080781446) (lf 26080781446)) (node (lf 14642600485) (lf 30106239006) (lf 14642600485) (lf 14642600485)) (node (lf 31325523653) (lf 15968178841148) (lf 31325523653) (lf 31325523653)) (node (lf 8460291869348008) (lf 9020140561659940) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 107145) (lf 212309) (lf 107145) (lf 107145)) (node (lf 20905766181928) (lf 55617580) (lf 20905766181928) (lf 20905766181928)) (node (lf 32405562057) (lf 9019312169836552) (lf 32405562057) (lf 32405562057)) (node (lf 17343766125) (lf 7330466860392490) (lf 17343766125) (lf 17343766125))) (node (node (lf 79509) (lf 13423691717656) (lf 79509) (lf 79509)) (node (lf 25684176551) (lf 8952248670928954) (lf 25684176551) (lf 25684176551)) (node (lf 63069) (lf 8597925140658190) (lf 63069) (lf 63069)) (node (lf 13096641922902068) (lf 8601228238968880) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14103629349) (lf 32263436400) (lf 14103629349) (lf 14103629349)) (node (lf 8471211551) (lf 15346766466084) (lf 8471211551) (lf 8471211551)) (node (lf 124651) (lf 9023162071175188) (lf 124651) (lf 124651)) (node (lf 6886012574028586078) (lf 9023579756747836) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 39657095) (lf 197939) (lf 39657095) (lf 39657095)) (node (lf 14911036943) (lf 7259960408300584) (lf 14911036943) (lf 14911036943)) (node (lf 104011) (lf 17620560576592) (lf 104011) (lf 104011)) (node (lf 16806894187) (lf 8389845516341284) (lf 16806894187) (lf 16806894187))) (node (node (lf 9716666117399556) (lf 217441) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 25146779283) (lf 45652014) (lf 25146779283) (lf 25146779283)) (node (lf 6128983214008076308) (lf 9020136803563528) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 17343762993) (lf 8316453919946794) (lf 17343762993) (lf 17343762993))) (node (node (lf 7824008685366414) (lf 51157036) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 7664849433) (lf 30118821966) (lf 7664849433) (lf 7664849433)) (node (lf 108187) (lf 6696320571557908) (lf 108187) (lf 108187)) (node (lf 66973367) (lf 8387373494208562) (lf 66973367) (lf 66973367))) (node (node (lf 14107824649) (lf 13764315342872) (lf 14107824649) (lf 14107824649)) (node (lf 34275686063) (lf 16247770109988) (lf 34275686063) (lf 34275686063)) (node (lf 26511909) (lf 6204153822991396) (lf 26511909) (lf 26511909)) (node (lf 17347443297) (lf 8601230923323460) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 52761223) (lf 199997) (lf 52761223) (lf 52761223)) (node (lf 32124526251) (lf 30108860456) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853350202382) (lf 6203737748031496) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17075330639) (lf 8174891259944998) (lf 17075330639) (lf 17075330639))) (node (node (lf 41758343) (lf 201071) (lf 41758343) (lf 41758343)) (node (lf 7126927893) (lf 52465716) (lf 7126927893) (lf 7126927893)) (node (lf 111315) (lf 8390116636153864) (lf 111315) (lf 111315)) (node (lf 32409232049) (lf 6486180168229936) (lf 32409232049) (lf 32409232049))) (node (node (lf 5262036981152760836) (lf 51211318) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 5660817894048293914) (lf 16519547361352) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 48719) (lf 6274932737073172) (lf 48719) (lf 48719)) (node (lf 67482297) (lf 8317005554812984) (lf 67482297) (lf 67482297))) (node (node (lf 31317117577) (lf 15413589088280) (lf 31317117577) (lf 31317117577)) (node (lf 11428729413) (lf 15349720840234) (lf 11428729413) (lf 11428729413)) (node (lf 31247911) (lf 6908253586874404) (lf 31247911) (lf 31247911)) (node (lf 220075) (lf 9023998516062316) (lf 220075) (lf 220075)))) (node (node (node (lf 45948551) (lf 214345) (lf 45948551) (lf 45948551)) (node (lf 32128196239) (lf 15415743922216) (lf 32128196239) (lf 32128196239)) (node (lf 15187877453) (lf 8314937528044552) (lf 15187877453) (lf 15187877453)) (node (lf 32409243311) (lf 8386822127777830) (lf 32409243311) (lf 32409243311))) (node (node (lf 29173822089) (lf 201607) (lf 29173822089) (lf 29173822089)) (node (lf 93751) (lf 32260022326) (lf 93751) (lf 93751)) (node (lf 23374409) (lf 9018488341415950) (lf 23374409) (lf 23374409)) (node (lf 9023792384942256) (lf 8386823469955120) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 5299825684776764422) (lf 58820192) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8809175004832922) (lf 15348101308424) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 52837) (lf 6697694961102868) (lf 52837) (lf 52837)) (node (lf 65918651) (lf 8387374836385852) (lf 65918651) (lf 65918651))) (node (node (lf 5372023466279846922) (lf 41441310) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8106588688450694) (lf 14524552343602) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12673603213496360) (lf 6627328363884580) (lf 12673603213496360) (lf 12673603213496360)) (lf 213273))))) (node (node (node (node (node (lf 34309) (lf 205089) (lf 34309) (lf 34309)) (node (lf 16105367754402) (lf 41445406) (lf 16105367754402) (lf 16105367754402)) (node (lf 10890807817) (lf 17620552712242) (lf 10890807817) (lf 10890807817)) (node (lf 61198025) (lf 8316178236731428) (lf 61198025) (lf 61198025))) (node (node (lf 23529856647) (lf 216397) (lf 23529856647) (lf 23529856647)) (node (lf 8386960926002318) (lf 24441808940) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 15187876425) (lf 6907837511914504) (lf 15187876425) (lf 15187876425)) (node (lf 34288291535) (lf 7331840713066534) (lf 34288291535) (lf 34288291535))) (node (node (lf 14868143221896) (lf 217469) (lf 14868143221896) (lf 14868143221896)) (node (lf 15986880039) (lf 26892341306) (lf 15986880039) (lf 15986880039)) (node (lf 59093717) (lf 6626363338413070) (lf 59093717) (lf 59093717)) (node (lf 64349875) (lf 9020279611227184) (lf 64349875) (lf 64349875))) (node (node (lf 24607805063) (lf 66668158) (lf 24607805063) (lf 24607805063)) (node (lf 8202775085) (lf 15352396292104) (lf 8202775085) (lf 8202775085)) (node (lf 58987) (lf 8175713477752852) (lf 58987) (lf 58987)) (node (lf 17346910781) (lf 8388199470112828) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 18098693) (lf 204075) (lf 18098693) (lf 18098693)) (node (lf 10562741395806756) (lf 21238945822) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 31329718981) (lf 16247776401468) (lf 31329718981) (lf 31329718981)) (node (lf 62773995) (lf 7331840444631076) (lf 62773995) (lf 62773995))) (node (node (lf 13380115) (lf 210263) (lf 13380115) (lf 13380115)) (node (lf 63267497) (lf 26863505452) (lf 63267497) (lf 63267497)) (node (lf 43603) (lf 6627324605788168) (lf 43603) (lf 43603)) (node (lf 15195755057) (lf 6486179362923562) (lf 15195755057) (lf 15195755057))) (node (node (lf 58030741) (lf 26212341784) (lf 58030741) (lf 58030741)) (node (lf 25683650215) (lf 30117249096) (lf 25683650215) (lf 25683650215)) (node (lf 63003) (lf 8177087061991438) (lf 63003) (lf 63003)) (node (lf 126583) (lf 7331017689952306) (lf 126583) (lf 126583))) (node (node (lf 14107824679) (lf 22588444696) (lf 14107824679) (lf 14107824679)) (node (lf 8470158879) (lf 14523743364132) (lf 8470158879) (lf 8470158879)) (node (lf 100003) (lf 9023986704902164) (lf 100003) (lf 100003)) (node (lf 34560931567) (lf 9021518440865854) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 6977933276680327) (lf 214325) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14914706987) (lf 44066856) (lf 14914706987) (lf 14914706987)) (node (lf 11687544482993220) (lf 17624990548084) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 6561611630829422636) (lf 9023439096567844) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 28494080658) (lf 202083) (lf 28494080658) (lf 28494080658)) (node (lf 16655125669538) (lf 45676590) (lf 16655125669538) (lf 16655125669538)) (node (lf 8600134121530564) (lf 7331836686534664) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 6633810031209914416) (lf 8598066337709098) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 18979) (lf 45696558) (lf 18979) (lf 18979)) (node (lf 48590505) (lf 32267886676) (lf 48590505) (lf 48590505)) (node (lf 113245) (lf 6274245542300692) (lf 113245) (lf 113245)) (node (lf 67497705) (lf 9023990731434034) (lf 67497705) (lf 67497705))) (node (node (lf 24876765863) (lf 25004373016) (lf 24876765863) (lf 24876765863)) (node (lf 34275679903) (lf 17622159654948) (lf 34275679903) (lf 34275679903)) (node (lf 64346853) (lf 6907841270010916) (lf 64346853) (lf 64346853)) (node (lf 34560926433) (lf 8600957656027216) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 52777609) (lf 205119) (lf 52777609) (lf 52777609)) (node (lf 32128197295) (lf 7472853348814888) (lf 32128197295) (lf 32128197295)) (node (lf 27836386959) (lf 7329637663262728) (lf 27836386959) (lf 27836386959)) (node (lf 14925209135) (lf 8597241167111206) (lf 14925209135) (lf 14925209135))) (node (node (lf 6565385) (lf 211313) (lf 6565385) (lf 6565385)) (node (lf 15719494197) (lf 62971956) (lf 15719494197) (lf 15719494197)) (node (lf 108231) (lf 6273007786403854) (lf 108231) (lf 108231)) (node (lf 34557254321) (lf 7331017421516848) (lf 34557254321) (lf 34557254321))) (node (node (lf 44124834) (lf 26221254714) (lf 44124834) (lf 44124834)) (node (lf 25416263323) (lf 16519550525512) (lf 25416263323) (lf 25416263323)) (node (lf 130783) (lf 8597101312237588) (lf 130783) (lf 130783)) (node (lf 16937801330872) (lf 8601229312710712) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 6486041818646664) (lf 16513108074520) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 30654171842) (lf 16246161070122) (lf 30654171842) (lf 30654171842)) (node (lf 61197991) (lf 8597103459721252) (lf 61197991) (lf 61197991)) (lf 206089)))) (node (node (node (node (lf 34323) (lf 204069) (lf 34323) (lf 34323)) (node (lf 6588487205) (lf 7893827524258846) (lf 6588487205) (lf 6588487205)) (node (lf 14114132489) (lf 16246164740152) (lf 14114132489) (lf 14114132489)) (node (lf 32407669417) (lf 6697971986495524) (lf 32407669417) (lf 32407669417))) (node (node (lf 73353) (lf 215375) (lf 73353) (lf 73353)) (node (lf 15179472429) (lf 28476205100) (lf 15179472429) (lf 15179472429)) (node (lf 11829658509417544) (lf 6626774849970184) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 8953355324476590) (lf 8390120662685734) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 15480339) (lf 211867) (lf 15480339) (lf 15480339)) (node (lf 5588619561984091174) (lf 30113579066) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 59093705) (lf 6627325411094542) (lf 59093705) (lf 59093705)) (node (lf 125557) (lf 8177091625394224) (lf 125557) (lf 125557))) (node (node (lf 8104385361822854) (lf 26894727240) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 21723557161004) (lf 14522663851022) (lf 21723557161004) (lf 21723557161004)) (node (lf 124645) (lf 8316588406111252) (lf 124645) (lf 124645)) (node (lf 6849983639570143292) (lf 8389848737566780) (lf 6849983639570143292) (lf 6849983639570143292)))) (node (node (node (lf 10228231) (lf 213295) (lf 10228231) (lf 10228231)) (node (lf 6589011471) (lf 12804386478120) (lf 6589011471) (lf 6589011471)) (node (lf 31329718921) (lf 17622165946428) (lf 31329718921) (lf 31329718921)) (node (lf 65920747) (lf 9020690317477924) (lf 65920747) (lf 65920747))) (node (node (lf 47001235) (lf 218455) (lf 47001235) (lf 47001235)) (node (lf 15450532403) (lf 16520352668716) (lf 15450532403) (lf 15450532403)) (node (lf 124627) (lf 6697968228399112) (lf 124627) (lf 124627)) (node (lf 17343765097) (lf 8316179042037802) (lf 17343765097) (lf 17343765097))) (node (node (lf 16530959) (lf 22566168616) (lf 16530959) (lf 16530959)) (node (lf 8668436978558102) (lf 54041676) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 113355) (lf 9023436143777806) (lf 113355) (lf 113355)) (node (lf 126707) (lf 8175717504284722) (lf 126707) (lf 126707))) (node (node (lf 14105727525) (lf 11565305712664) (lf 14105727525) (lf 14105727525)) (node (lf 11192967450090526) (lf 14525085546532) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 30724709) (lf 6485353923890212) (lf 30724709) (lf 30724709)) (node (lf 9024756340350174) (lf 8601367556971582) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 9293625257364484) (lf 220471) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14910508559) (lf 24471694376) (lf 14910508559) (lf 14910508559)) (node (lf 106063) (lf 8383657005292552) (lf 106063) (lf 106063)) (node (lf 32274502884) (lf 6204154091426854) (lf 32274502884) (lf 32274502884))) (node (node (lf 14433815) (lf 202089) (lf 14433815) (lf 14433815)) (node (lf 8202250803) (lf 15416541878318) (lf 8202250803) (lf 8202250803)) (node (lf 8600133718083732) (lf 8177086256685064) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409246417) (lf 8599303288299562) (lf 32409246417) (lf 32409246417))) (node (node (lf 84643) (lf 26218108974) (lf 84643) (lf 84643)) (node (lf 95803) (lf 58783840) (lf 95803) (lf 95803)) (node (lf 24422989) (lf 6204151675507732) (lf 24422989) (lf 24422989)) (node (lf 67496665) (lf 8175718309591096) (lf 67496665) (lf 67496665))) (node (node (lf 31321313959) (lf 28494047256) (lf 31321313959) (lf 31321313959)) (node (lf 17480431525022) (lf 15972892725286) (lf 17480431525022) (lf 17480431525022)) (node (lf 64342693) (lf 8385584908751908) (lf 64342693) (lf 64342693)) (node (lf 199555) (lf 9023582441102416) (lf 199555) (lf 199555)))) (node (node (node (lf 73231) (lf 200005) (lf 73231) (lf 73231)) (node (lf 32123999911) (lf 8950596987555880) (lf 32123999911) (lf 32123999911)) (node (lf 7825252091006094) (lf 9018487536109576) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6597710796860988462) (lf 8316178505166886) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 14955017) (lf 219505) (lf 14955017) (lf 14955017)) (node (lf 8201194005) (lf 25012237366) (lf 8201194005) (lf 8201194005)) (node (lf 126687) (lf 6203738553337870) (lf 126687) (lf 126687)) (node (lf 32407659185) (lf 8597654826151984) (lf 32407659185) (lf 32407659185))) (node (node (lf 59853474) (lf 99916) (lf 59853474) (lf 59853474)) (node (lf 25684698795) (lf 30097326156) (lf 25684698795) (lf 25684698795)) (node (lf 33866321) (lf 6697282644239380) (lf 33866321) (lf 33866321)) (node (lf 33356411) (lf 7331431348993084) (lf 33356411) (lf 33356411))) (node (node (lf 8175442375036040) (lf 22590017566) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 20746823) (lf 15349185540144) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 6697284791723044) (lf 64868007) (lf 64868007)) (lf 204047)))) (node (node (node (node (lf 99975) (lf 200999) (lf 99975) (lf 99975)) (node (lf 14641550885) (lf 41457694) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877872648) (lf 14526165583932) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 63296169) (lf 8316453114640420) (lf 63296169) (lf 63296169))) (node (node (lf 54861449) (lf 206161) (lf 54861449) (lf 54861449)) (node (lf 10703752285149224) (lf 52465708) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 32405562063) (lf 8174887233413128) (lf 32405562063) (lf 32405562063)) (node (lf 8953285932850350) (lf 6486041923969066) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41760403) (lf 219519) (lf 41760403) (lf 41760403)) (node (lf 24878343847) (lf 7895068232945722) (lf 24878343847) (lf 24878343847)) (node (lf 56988313) (lf 8175712672446478) (lf 56988313) (lf 56988313)) (node (lf 16807938613) (lf 8319478382252080) (lf 16807938613) (lf 16807938613))) (node (node (lf 6587436581) (lf 51181644) (lf 6587436581) (lf 6587436581)) (node (lf 96954) (lf 14523739169812) (lf 96954) (lf 96954)) (node (lf 124647) (lf 8599300335509524) (lf 124647) (lf 124647)) (node (lf 6849983638762731580) (lf 8601229849581628) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 39654023) (lf 201009) (lf 39654023) (lf 39654023)) (node (lf 14911036967) (lf 23397948456) (lf 14911036967) (lf 14911036967)) (node (lf 8177644761352328) (lf 17622168043588) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61707947) (lf 8599302482993188) (lf 61707947) (lf 61707947))) (node (node (lf 11422413333) (lf 211297) (lf 11422413333) (lf 11422413333)) (node (lf 5516420955310679586) (lf 25010140206) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6128983214411523140) (lf 8316449356544008) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17343765041) (lf 6909079025907754) (lf 17343765041) (lf 17343765041))) (node (node (lf 15281266963606) (lf 26216560680) (lf 15281266963606) (lf 15281266963606)) (node (lf 94777) (lf 63564) (lf 94777) (lf 94777)) (node (lf 128735) (lf 6274108103346196) (lf 128735) (lf 128735)) (node (lf 66973427) (lf 8316592432643122) (lf 66973427) (lf 66973427))) (node (node (lf 7663276553) (lf 39868440) (lf 7663276553) (lf 7663276553)) (node (lf 25684700831) (lf 15352403632164) (lf 25684700831) (lf 25684700831)) (node (lf 28625445) (lf 8314941286140964) (lf 28625445) (lf 28625445)) (node (lf 8989227831901374) (lf 8599306777960516) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 9293627408781828) (lf 210235) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 23802500775) (lf 44079144) (lf 23802500775) (lf 23802500775)) (node (lf 6020121941324106766) (lf 9017388024473608) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122479) (lf 6486041387098150) (lf 122479) (lf 122479))) (node (node (lf 48050839) (lf 200045) (lf 48050839) (lf 48050839)) (node (lf 8201201189) (lf 12806265531444) (lf 8201201189) (lf 8201201189)) (node (lf 60999) (lf 9021511193108488) (lf 60999) (lf 60999)) (node (lf 32409244337) (lf 9023439901874218) (lf 32409244337) (lf 32409244337))) (node (node (lf 84517) (lf 34356) (lf 84517) (lf 84517)) (node (lf 8471209515) (lf 66649212) (lf 8471209515) (lf 8471209515)) (node (lf 115421) (lf 8315214016566292) (lf 115421) (lf 115421)) (node (lf 64336569) (lf 9020143246014520) (lf 64336569) (lf 64336569))) (node (node (lf 31319216805) (lf 34131213336) (lf 31319216805) (lf 31319216805)) (node (lf 102083) (lf 14524550246442) (lf 102083) (lf 102083)) (node (lf 29151847) (lf 6486041118662692) (lf 29151847) (lf 29151847)) (node (lf 206083) (lf 9023448223373416) (lf 206083) (lf 206083)))) (node (node (node (lf 9505146765057546) (lf 209221) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 25681546895) (lf 8458428091505704) (lf 25681546895) (lf 25681546895)) (node (lf 107089) (lf 6626087655197704) (lf 107089) (lf 107089)) (node (lf 32409245359) (lf 7331290957248550) (lf 32409245359) (lf 32409245359))) (node (node (lf 24870465161) (lf 203659) (lf 24870465161) (lf 24870465161)) (node (lf 5550549658663143444) (lf 27696602166) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 126615) (lf 8174063404992526) (lf 126615) (lf 126615)) (node (lf 8495820645179568) (lf 7331292299425840) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 5299825684777029154) (lf 55658068) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 33737762475) (lf 15346490689544) (lf 33737762475) (lf 33737762475)) (node (lf 17622443342040) (lf 8597238751192084) (lf 17622443342040) (lf 17622443342040)) (node (lf 66975467) (lf 7331843665856572) (lf 66975467) (lf 66975467))) (node (node (lf 7931188747) (lf 11566111019038) (lf 7931188747) (lf 7931188747)) (node (lf 60661447) (lf 16246162642992) (lf 60661447) (lf 60661447)) (node (lf 15194165801) (lf 8315765919867940) (lf 15194165801) (lf 15194165801)) (lf 199957)))) (node (node (node (node (lf 5509637) (lf 208167) (lf 5509637) (lf 5509637)) (node (lf 14645748269) (lf 32253730846) (lf 14645748269) (lf 14645748269)) (node (lf 27030030985) (lf 15968178847292) (lf 27030030985) (lf 27030030985)) (node (lf 120427) (lf 6909215659555876) (lf 120427) (lf 120427))) (node (node (lf 107185) (lf 214357) (lf 107185) (lf 107185)) (node (lf 20905766180904) (lf 58769452) (lf 20905766180904) (lf 20905766180904)) (node (lf 59089609) (lf 6626912288924680) (lf 59089609) (lf 59089609)) (node (lf 15195757137) (lf 8174891796815914) (lf 15195757137) (lf 15195757137))) (node (node (lf 49624725) (lf 13424765463576) (lf 49624725) (lf 49624725)) (node (lf 25684176535) (lf 16517671477306) (lf 25684176535) (lf 25684176535)) (node (lf 42571) (lf 9020137608869902) (lf 42571) (lf 42571)) (node (lf 13097123361892404) (lf 9023440707180592) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 7663276583) (lf 34142485628) (lf 7663276583) (lf 7663276583)) (node (lf 17062196791) (lf 14522669618212) (lf 17062196791) (lf 17062196791)) (node (lf 120515) (lf 8390118246766612) (lf 120515) (lf 120515)) (node (lf 6886012574028577854) (lf 9023992073611324) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 43851399) (lf 199987) (lf 43851399) (lf 43851399)) (node (lf 8468059687) (lf 8456229068233768) (lf 8468059687) (lf 8468059687)) (node (lf 20748875) (lf 17623379935336) (lf 20748875) (lf 20748875)) (node (lf 16806894157) (lf 8600951750447140) (lf 16806894157) (lf 16806894157))) (node (node (lf 40184467) (lf 218465) (lf 40184467) (lf 40184467)) (node (lf 32664022707) (lf 27694505006) (lf 32664022707) (lf 32664022707)) (node (lf 29181184661) (lf 6909211901459464) (lf 29181184661) (lf 29181184661)) (node (lf 15194169905) (lf 8386822664648746) (lf 15194169905) (lf 15194169905))) (node (node (lf 25443865) (lf 30107549740) (lf 25443865) (lf 25443865)) (node (lf 7664325145) (lf 32266313806) (lf 7664325145) (lf 7664325145)) (node (lf 128715) (lf 7329639273875476) (lf 128715) (lf 128715)) (node (lf 64868023) (lf 8317829383233586) (lf 64868023) (lf 64868023))) (node (node (lf 23800925861) (lf 20421044248) (lf 23800925861) (lf 23800925861)) (node (lf 34275686047) (lf 16385209064484) (lf 34275686047) (lf 34275686047)) (node (lf 62247653) (lf 6274522567693348) (lf 62247653) (lf 62247653)) (node (lf 17347437153) (lf 9023443391535172) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 27017941639) (lf 203069) (lf 27017941639) (lf 27017941639)) (node (lf 25682075303) (lf 32256352296) (lf 25682075303) (lf 25682075303)) (node (lf 32132931275) (lf 6274106492733448) (lf 32132931275) (lf 32132931275)) (node (lf 17075330607) (lf 8385997494050854) (lf 17075330607) (lf 17075330607))) (node (node (lf 48053911) (lf 203119) (lf 48053911) (lf 48053911)) (node (lf 15717393957) (lf 38964) (lf 15717393957) (lf 15717393957)) (node (lf 114393) (lf 8601222870259720) (lf 114393) (lf 114393)) (node (lf 34557254377) (lf 6626917657633840) (lf 34557254377) (lf 34557254377))) (node (node (lf 5263726381306497570) (lf 26220206134) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25685227187) (lf 7895482428857416) (lf 25685227187) (lf 25685227187)) (node (lf 65119) (lf 6486038971179028) (lf 65119) (lf 65119)) (node (lf 61190841) (lf 8317830188539960) (lf 61190841) (lf 61190841))) (node (node (lf 24876765833) (lf 16513104910360) (lf 24876765833) (lf 24876765833)) (node (lf 5840188786643076100) (lf 14525355555882) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27037223) (lf 7330466055086116) (lf 27037223) (lf 27037223)) (lf 198921))) (node (node (node (lf 54337159) (lf 216393) (lf 54337159) (lf 54337159)) (node (lf 6697148857535630) (lf 16515255558184) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 13040393801) (lf 9018624975064072) (lf 13040393801) (lf 13040393801)) (node (lf 34288819919) (lf 8597928361883686) (lf 34288819919) (lf 34288819919))) (node (node (lf 12664958429320) (lf 211325) (lf 12664958429320) (lf 12664958429320)) (node (lf 8470687283) (lf 47773750) (lf 8470687283) (lf 8470687283)) (node (lf 23374361) (lf 6274244736994318) (lf 23374361) (lf 23374361)) (node (lf 124531) (lf 8597929704060976) (lf 124531) (lf 124531))) (node (node (lf 24607806119) (lf 62998128) (lf 24607806119) (lf 24607806119)) (node (lf 8809175004828826) (lf 15349175054344) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 54885) (lf 7331013663420436) (lf 54885) (lf 54885)) (node (lf 17488499299514) (lf 8598481070491708) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5372024290913567754) (lf 15414394378270) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102985) (lf 15349186064434) (lf 102985) (lf 102985)) (node (lf 12674084653010984) (lf 6697697108586532) (lf 12674084653010984) (lf 12674084653010984)) (lf 214297))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x629815a0b78b1e165601b3ea87261a7872d643c29e815570b1a786a6660862a163858a383815a66a85e66295703056a091547d1f640a4fab0a498f28218382654829a6508296644829e3ea98a605682de2c78b9e16599aa1b285ce65951e73aa999d1c9c72682151e30a78b9e0b651a30bc806262642cf0b390291c9c726650829e0b78b9e66a85b617090e765990bb09198a53e9cfa640c500f0a785aa81c4e3b470900d1c9c17664a829e38e98a60569fca0b78b1e2e28b962e79fc2165999e66899aa3598fa21c9845210490a13e8c42610f8f9f81e99111c9c32a14b906a41b8f9e3e8904242e90da64486ca6598f161c950db31183f542acc523158a89428d91264aa052116864e6604ff70938a893fbd02a47d90693edc1c21994e3b38e99123eac29e1828b1a2e799aa17999661b2841538fc6ca1a14e3b05d992a0a78e3a109a0a538ec60e66a85da65483b666783e605d8382814832a64a860a2e599a23118d660fd8ce74108f9e2dcd06a14c42cf3e791962fc41770a7a08a65482ce629a07605d481347e904505dc1760dfa08515ac14e15a47c711f87c6644480308a86f91f1c452126a06105dc17666a860f2e7860b0a782dd0b4c68241e91f6428417763c829e05d860a66783ae0b4460b38e994217ea08a6548606660860e65982922ec834e1828f163c299a266b8b963738c9a30f8c4e31699a66448486048989a036998a40b8fa241184021c583f9182e08a654834e2ec8b5e0b398a62dc8bfa1ff8fee38f91e23e7902a182460f0a7a059182e08a6548b5e0b398a60d38bb22dc8bfa1ff8fee38f91ea3ea90e62fc860e1828606387970a5c09706380998e1e9804e20488021f189b64558fb6447922682b8ce65478c866684e031ea8ba21f34ce746d918634c8bb22d782925c28b963278c3e3138c5a2c499a6644990e3808d466628f3e339887e22b4fef259896a66387aa2e887d12dccb5e0b398a60a7919a3e891e638f896a3fb4687316841505dd8f20b398a682281760ca83ae6678b5e2ec8b72259896a66387aa2e887d21ff8bfa4688faa42a86852dcd8f20a78b723fbe01a6634b7305d83ae6678bb22d7832a0a482ce629804e2dc8d322fc91964668f9e3e8902a3fb887600581792dcc2ce629804e1ed87a605d83ae6678bb28228b5e0ca82922dc8f9e40a82ee1a190a642a8fa23ea90de47991a21f08e3e3fd8bf11a1c6866544ff738782ce5c18ff66688c8282b951d3fdcb963268c4e316990d2dcc7a62d790da46591e21f18bf23fd8e3d05dc2ce629a08a65482d666387a62dc804e25aa0b26678bb20d3a0ba38f817640a8f9e43691961f18bf234c8ff731f8ca26684177654834e2ec829262982ee21d8452005855234c8bf24668fa23fb9fd205d4fb33ec8ff582ec34e2ec829247891e63e78fa240a919a0bb8bf2114a0b734c855182cc29e0b4cb8a0b460af2ac899d82ad1f64104e3b0a482ce629a08a654814e381860215c907a3e791e282a82d66638b7225a8e3982ae08a65486020a48e060b398a6053857241e8f9e428832a1a1dfd21a142cf0a782ce829d9a22e582dd828c2ee15ba06f40b91fa41f42cf82299520a782de2e799aa0b3991281b85ce151606f66a82466598f1610c9521151c24665942cf0a782de2e2999e7f282ce81b841212e85466698d36573609f00987ea0638a2e21c609b284a0972ac8995438d1ee43860933838595823c4b2102608b0e9a0870a782cd0b5c29e2e882d5820cb6e01282c981fcc6e105606f81b98a681d99520e982cd81ec6ca6596077176a07366a8b9e0b7606f0b382de0e98b1e2e7995266a85ce16a996665086ca056859581ad8a6633993616e99421b2872d819cc5a3296063669a05f3198411816c6be815c58e2c782dd32acaaa2838ae9328cca22c68ca9662c29601884820bc5003487900164dd8ce65985de62959230aa822608a8595646c05e2ec82f1642d90a64699221239935646c4621169989642d902646847664250ff47690fd814d8f264a8456644604f2b18a1e24f8ae9665c0f6810590f6438486669880a665590f644880a643604b0d1832e63460472b18a223e48aed810c22209a60072b2a00580fdbc62219bbd80ec4de80c6037213883a27c60333198d2180bcc6a104602b3178d19809cefa3bd8b5121dcbb20bd486b21d89c221a60231ea898a2e687d5807c29e806cba20b74c5f3188c5e2a260170898039804ca2e083600f45c8c0348191392ffcc022be8bfd802d20645c512721f888d3eecfba44960071f888e5800cef23d95fff64798ee119995d34acc661064d2734a8b2a3495ffb1a49ff728c820d7fcd00a460922d1bdc40a104822a31a821331b8a8907fc21227281fd1bcc6f62a186f17fbcbae3128cd97fac4f60c95fe708c826d7f8c19a05b81e17f7c7a624589121ef5fdb3528d3e7c65fd7088826d7f4d8a607599517f3d9a66688d4264a5fcb2d08b1a0b75fc70a5848e1a983f57f0c15a1645fbf0a382c1) (ReplayFast.packedGroup 6 0x85798a6669804a13d82c2626901203691f641083f1856c1766338b2e2f68bce669999e2d9a15d262c69e01fa15a6268e0e26299a984cd92a1d8a13a1ba845218b82aa05d98ce5c1970e13786ca669996610da1323538d5666799ae0e797091bac69e18b82aa05d98ce1baa15a0c583260e78bda66799a62d98d4e85799121b286de659998210d847684c615f0aa8176633828e107846231283f641291ee40682c20129fc2629615b18ba1570aa8026164615303694891bac69e18b82aa5c38b2e383832666a808601f989a26299121b286de1ba8ed6660827a11ca14f0979401262c1766338b760a3845e10780da0fc904a47b901a26282be852d966851c5ea42e61138448325850c2aa2ca8b3a0c98026166613b64a876218ba10e0aa8176633828e84e9912107858e1628e0e05699aa629804a17a82ba84fd01647e906e14a401b3128bae006601b05d98ce107862e0aa898a40491f6410a01a036989a7fa84ee66999827f1cc4a7f1613b1d8862e84dc2aa1638b3a1056133262a12f405872614b601b05d98ce10d828e0fe948a31286a680699a5843c4520aaa10e0c9802601f859a6268b3a117a121843c4522ca8bda10699a611899111d8d92a0aa98f21d88452814846e11999a66608c661b784191d8d92a05d98ce0a3876247d9012262996638fa12684382c1849c1766338b7684999a938fc2aa05d98ce107843a6448e3e668612705d98ce847cb66479611705d98ce843c04a42e498b0aa8176633828e1c284364f599aa383a10e84599a22db82be0b099360149fc2056998e2629ffa06361170aa8e0e8438176633828e5c1970e2e393f60ae82c264d8b7a2d99fc2663999e18d87aa262a0361f453f72e381766338052012998e62987aa26287d54f5c28e2dd85e20af476363c992a4f590c2410902a0aa8176633828e17ea11618a82ea2ea8afa2c18bb666080020048062669989a4fd82c20fe901664491fa31984ea41b841a1a7852e1d88d323cc8d1d4fdc2aa05d98ce10d841e65999121b284ea10253d763c992a0aa817663393d616285922c78b3a38399aa84781766338b761a790420a3a11a64486ca65985e20af901640691fa47b906e42f852e4fd8d3232699a1846d04240a83f60fc8b0600482f14fdc69e05d98ce0a390da1cad9121b2872a65953d741098f264a82aa058815e05698a64f5a11a1638b3a38399aa849841605d98ce0a385ea410902a644a0d20fd83fa2ed801203699a60ba93f6626612b3ad99ad4fdd70e54184fa660873a09b93f5849c176633841e1059911846c176633a11a847c4361078f9d846c69e05d98ce629804a0a383f664486ca65999361c782b94f5c176633815a629804a410902a63c992a0a38afe2c182ee0bc8012018989a4f5869e52299121b2996664d84360b1871f40691ee42f871d522c28e10783f14f5cc3e05d98ce05698a6057816264a82aa5c3858e2cb8e1238399aa17aa11a668a11e0f5946652284166448c4a66984fa660873a09b93d5846cc3e311a11a848c41a644611f05d98ce17a8c3e5c1970e847841a6448c4a6698d9634888d683f611f05d98ce0a38c3e5c384166448c4a10799a60fc84fa660873a7f5940d846cc46310991213a99a5845c176633828e17e862e63c832e0bb61130098589843c6320578591842c33283d610728489f1840ce1283fcebe27c60fb2e08c3983dceaa65460f33aa99a983bc08a0c860eb18b82a23838e8a16480260578322839cbe227c4ed70a88176633996664d85ae178994266a862e3839fc13b1cec62718ed5838cb96182401b0fe801a2c460df41c919f47b919d836cc4e326423708d8039835cb8a18260d30a5902a41082f2833c0120fe60cb1af872d831d9a613e9899830d04a3e9998982fcc4a6694f9b3e6802182ec4da01f84122ca83250b7cc5a326417705d82de54460af0a4860215b60a7114a08a018998282982f1828ce0e66a60732e58c993e8d9aa1cacf161ca42d30a484520bb82f2184806266084e26264177821832a0b7817664a829e1828b1a2e28b962e7999e66899aa109843e64499661048416114869e3e886c265099820a68e060b499520e098f22ec861282842d305d992a1828b96668843e65984266448b1a0a784161b099823e899421a784122e799aa821832a0b7a07217f82d1829cbb613999a5822c4520a486060bb82ea2ed806266984ea626607b2eba0773538bf181cc29a381856e17f860266084d663c606331a8a89816cfee14e605747d9079806c4f2660570b2f38322021808a3ac8e8e27c51af1ea87d5403c08a27c4c8f323852e1c991ad3eac07e0c7472747e906d157cd2a66942db0a782d90b7e0863ea87261a7829e0b79952403994218399aa176a0550b7c60e3ea87260a799aa0b7994280699665c2a05a64442df0ed999e2d7838263c8bb20ca8faa1c981760a7855e15682de2e58ba2668998e1e9a05a644a05231182ee2c4902e47e9189816dfca3ea87261a7829e1056057)) (q (ReplayFast.packedGroup 6 0x262cc4a2625523669989a4f5cc4a12480da0fe51a31308bce0e58fa9429c176633828e4294f9f01884820a391a20bc8afa2c182be80d8f9d468c28e40a902e47d91fa40490460af8afe3e750a70af93d60ae8b6e66a93f6668501f0aa85891a0c68240591fa4294f9f03684820fe498b1218bb6834496730f8176633828e0ff83fa1a98452660864e85047c72aa89951caca2a30d8ecd106ce9a667414b022831d006c17663384ae12c98f266083328224007259872a65981766339522663a102644842a006841a1ca8966548998e84099120aa814a18b98f218a99821f1996617e869e05d98ce0a391a247d9012001901e2628b763e7400705d98ce0a380060fc904647e90c61f561032e4a065407c72a40755231ca9966052862e63c862a66085fa05d98ce0a38b7a0149522644842a407901247d91a340a9042468501f659817640798cd7f1c176633842a0a39fc60fc99a603684d262655230aa814a18b98f218a99821f1896610685fa1a7801a05d98ce0a38c5a1f58412432812212e91ee62699a640ca101259c96666851eb2c182f9407c28e40749671ca814a106862a18c8966006501f0b2898a1788f9f83c999d259d96605d98ce11099825c381227f9989a09793f91f5c122626875f097875d1cac14a18b98f218a9982106857e1a7801a05d98ce0a3a1261b286d21b3991211f872a1f599a2436904a47b901a0918176633828e629804a82085ea0b099aa0ce91e51f5c24605d98ce5c1970e62991ea01299aa17a89651cac14a18a998218b98f210686ca644847e00686ce1b4857e18c817663397065c3842e668824662991ea66a85ea660970e0488ca27f9989a152a14d052c41a05d98ce1f599a2052844210b8f9d052c7d6668814a64d99aa05d98ce1ca804a6298246659901e3c595211cac14a64d99aa05d98ce1ca901e852472b1f599a205d98ce052993666a8b76106869e0a382ca40691ee42f872a40491f641087d66688176633841a1a7801a0a3a12331183fe83ac0da828c122626603782a901164dc2aa383859143ad16a43a540312d8411407c2aa05d98ce178a0a216447633258b162e38d1e66a8f561d84ff32df8c953e8d51e4044ed70e384be154498b05d98ce2d9828e0b282c23b595051f5c14a0aa859205ecb1e2ce8ca5052c41a00682aa05d98ce5c1970e0098162057815a16198a6052817a65986ca1af86d2644998210b898a66891ea66a81223289fe6626854a09785ea500417b00682aa05d98ce10a844264499a231684121528ca1052c17605698a61068586052803680d99363e899a205e99aa2e38176633804a0a3a16905ec176633804a0a38b760b2901e4708ff21f581793e8c15a05da03664d9966629841a1a798ce0a3a08240691ee42f8fa2056817680d9936633828e629a08240691ee42f9966106869e3a899ae3c3872180dc176633815a629804a106858605880261a7801a0aa828e5c1970e84986ca1af86d26449982262896617a99aa47a99a2436904a47b901a0b0832a3aa8eae667a0ea541c33a63c51eb2e38e4a2ac8a8a3158ca5259c176633828e0b2901247d90420fd83f231280da669989a13495051f5c96625a998e2e487d5262c45211f98f20e38315157c38e0c8441b85782aa05d98ce0a3a16217e862a18b998263c841a26291ea6678b662ec833a0b0901247d902a0bb845211f849a157991147ae0f2106817663385e2852498b0aa8176633804a629815a091a09265985e266a441b858862e63c862a660863618c85fa85782aa05d98ce0a397065c3841a165a0922c78b4666a8b7626282ca0af80520ce998e667a0361f3498b2ce8176633828e40491f640a898a6678bb20ce82ee114847e848498b40791c247a898a851441b858862e63c862a66085fa857801a05d98ce0a38036052815a16098a6012a16666a841a85ace4a259817a3fc91c2407a1260b2441b05d98ce0a38b1a2d58b820b2999e4048bb20ce91f640a8419859c176633804a0a38b760b2901240791f6470902a3fc817a259896a66387d62c68b866678bb20ce841b10682ee11f9911858e15e00682aa05d98ce0a3858e1628b1e2d18e0e052815a66a98a62dd804a17a82ca405901e47e91c24668ff205e8172259896a072998e1a687d20ca83c20e387fe66798f22ec8bf9857c2aa856c176633a132644842a851613384ca1471cb996584cc176633844284c613b10a8442644a1331a199a1840cbb6806c0620be51a311f86a60fd83f22c180120be441b0aa841a05d98ce0a3845212d91a138dc7ea00e498b37f81766338b763ad8e361d8cf0a66b46eb1e9896a1f0401b64a8176633801a0cb98f20ca862e0aa835e6678bce0c8808602280265c1970e8408591006d92a0aa8176633828e1d8862e84e869e1ba845284c9912107898a856a01a0c899660e7a126667a15e37f8e0e66aa14640491f64109186522801a03699a613d9899851c176633828e85182bd857c176633841e11482aa0a39fc2) (ReplayFast.packedGroup 6 0x6338b7637f99a9006c0066508176633828e00698f212f84d613c84ee64a9912669989a10793d641291ee40682ba16f85a266a99528478006650817663382ba16f99aa16e98a60a382c20148cc5006c0066508176633801a644868265982d2668842e162471f0a3901a40c82c200082e90b4c682659801a644845205d98ce0a3872e1a782d2107992a13284ce62699a60368c4a2eda0c210042d31a099661cb869e006991211480066508176633828e0b4a11a16e85be47d98a666a90121d793f60b046830069912001994205d98ce16b842a0b4458b0b483ff16e90b90b4c01a644817663382ba3e7901262691f613e898a669400f0038b11006c006650817663382a612c84e664a99a62ed82d240a91f6404801a10d843a65999a21b08685006c006650817663382ba16b99661b0872d001c176633828e0019952006992a0d583fe834871e1c8901247d902a1a098f216287266608e3e64484e2829989938fc726660858a1a098f20ffa0d21c7872240491f6001995205d98ce006992a0d5898a3e7a0c51c9c58a114868263c83fe834871e1c8901247d904240a80066548176633801a64a83560a3860682282ee0ba99122c1a0cd162c0066548176633801a64a83561a083ce162a0520ffa0d25194683001995205d98ce006992a0d583fe1a085fa843871e834a13e1c8471f006992a05d98ce10d8e3e65946830019952006992a0ffa0d205d98ce0d582aa0a3871e114868264484de1a199a27f38b6e10e852e12282bd1a0c006654801a64a83fe834817663383561a0471f0019952006992a0ffa0d205d98ce0d5858a644868310786821c8458b0ff8589122c72640543ff001995205d98ce006992a1a783fe64486ca65985c610d871e12243ff0019952006992a0ff998205d98ce0d5841e11690a2659a13e12250a30ff9982006992a1168176633841e00199521a783560a390a21c8901240591f647e904241b90da14b99a2429cd3232850a3006992a05d98ce107800665483560a385d217598a666aa1161d782c240491f641090da0fd99a230f87632e38ca51d7c17637f98cd1c8c0066548176633801a64a83560ae448b001995205d98ce006992a0d585c642943ff1a780066548176633801a64a83560a386de1af9912659841e17190a640491f641083fe669846231283f50ffc0066548176633801a64a835665985c6644841e429901247d828e0ff845213ca11a63c43ff001995205d98ce65985c6006992a644841e0d590a640691ee42f872240591fa466901247d90420ff8c3e2bf8b0631199a21d880066548176633801a64a835634c8d962fc999d0ffc01a64a8176633991210782aa0a383fe0fd80da81490a285243f33518bf1006c2aa0fca15a00682aa0fca08e644a1461d783f283490a640491f6410801a1228967133a0be432448b048848a668875e0fca0d2429901247d904200682aa05d98ce0a3989a0368f9e63c864e25993d66698bda3688326009859a2c78c9d122c75e0fca0d2429901247d90420068c4612290cb05d98ce0a3845213283fa0369899122e0a2311875e0fca0d2429901247d904200682aa05d98ce0a380da3e783fa63c849219399a62f6a1110fcc75e00680066548176633828e1a786de1af991265985c610a90a640491f641083f284899a10fcc01a1b7991205d98ce1af996610a869e0019952171875e429901247d90420a3848a83a83f11d7c01a001995205d98ce0cc836663ca036667448b00686de644812262684926698da2328401b0aa8176633875e00684521229966110842a66899121f5cc5a104448b0019369006c48a1d7869e660800665482aa05d98ce4da9966110842a6689912316841212b801a63c903218191ee43287d54dad95205d98ce0919fd207f98a61749375439c45212b9fc664450c728a89f137fcb7a331e02266342bb05d98ce0a390a60aea116659475f05d98ce001995254485d217190e5122d98200199520aaa0d2122832a1cb996684e90a640491f640a952a1a98dfe644458b0aa8409122c58a660800665482aa05d98ce0a38cc60cc836684098f26679912468989a12280da525996684e86a64da83f219e904647e90c61d75497001995205d98ce0d9999e820945f668925f3718ca1331c58a834998200182aa331991249799664d282467f4525f84e86a65174cc700199520aa8cc637fc01a1024cc70aaa07e162a0d20018176633902e47e918a4d29fd2056970216599aa2ce8dfe3858e122dd840e4978176633828e5c384ae12d84ba63c99a62388bb65258f6e2c48cc6526610300199520aa8176633833284098f1852cbda626807e0c9613b05da13a633458b00182aa07f815a1629ffb06b9ff9849ca323988ecd820c176633a0d200199520aa828e0cc98f2468989a849a1026448c46036848a0fe904a47b901a82090b9849c176633842e644a10312b8409834c006654817663385d217598a65c099a980dc2aa1938bce0e584be0c657030aa9701))) (q (q (ReplayFast.packedGroup 6 0x1d7d13a4818ff91c9c1a6081472380292011c7ce622b38c062d48eee33a8f5d1a0c1ae08145772558e463178b5115bd182402455f3b78f21151c1a67f945372b18ca9106ca163b242c301482c1105c4de81743ff02883f740a91f63ef42fb3bc82bb39e8f610adcb5e2fc414f0a88be283b414b0a8814e19289f22f88149053c2a20c6801b399a0e5002c0066508176633828e006992a0be800a107843a10d991266899663168246629804a16e814e0ad82ba0b1901247d907a15d8e061d899a90aec01a64a8176633800a10e99a210799123168b5632942b7006992a05d98ce002843a668835e667841e644800f3168b7e329400b0be801a64a800e6608452001994205d98ce0a383fe654800a62682b663c84f613699a66448c4a0fd904647e906e14a85360d78d5684a999d0adc6120cb852a41c91ee0ad871d002c01a64a800e6608452001994205d98ce0a3800a63c86120cb806214a8fee0ba400b0ff9952001994205d98ce00299ae10591ee0ae85be3a899a9105c3fe654800a66b801a64a845205d98ce41c841614a42bb006992a05d98ce40682ba105c35e3ad999d0ffc01a64a8452001994205d98ce168835614a848a0ae400b0be801a64a800e6608452001994205d98ce00285be66a83fe41a91f641090c2854991213799a63cd825e1d9400b0be801a64a800e6608452001994205d98ce0a3841666984de64480da522904a41191ee47e901a420906e0ff99aa2dd8e060b2800a15d44170a38d563cd853641c906a47b91f6406908246d84160b2800a15d8b0e2c28cd5105cafa2bf8cd50ffc01a64a845205d98ce14a835e47942fb0039982001872265042d3319801f0a98415006c00e6608452001994205d98ce0a382d266a85be2dd8e06006869e1ab99120a984b612b84ba62698f266980621848bb60be902a40b91f647e901241f8572002a1320b2401b00199420b499aa38181766338b7616f800e66084520a397065c3841a644801a63c82a213184c20ff99a662680da100904a47b9082463856e15d85fa17f801e6548b122ea8bae157999e02280863a5a0fd006c41a644800665082d266a8e0605d98ce16f800e66084520a3861215b90864709036413854662684d26698c4a2ed8019151c0da01891ea100441b00199420b499aa381817663385be0039982114828e12d84ae12e989a63c99a618480622ed856e81b82f90b4c176633841a0b48b666678b6e51742b72c08afa0a3903242082ee0ad856d106cc3e2c1841a66985466688b8e15acda2326441b001994200399821c8845205d98ce0a383fe63c8b06001994200399821848c4a64484b662680620be902e47e907e2c3856e16b872665943ff12b84c682f99110b4c00e660800665083fe0b4861217f98f265484c66698bae47942d3003998211480066508176633828e0b499a612e84c6134991263c989a1ab8bb201880da667840241291ee40ca10a0ba42d32c2800e6608452001994205d98ce0a38bb62eb98f266784ae130991262686ae036840241291ee42082d215b43ff0ff99a2151841a6694547003998211480066508176633828e12e84c6134991263c989a1a08612018904a3e982f9106c3fe668800e6608452001994205d98ce0a3841a47e9016411907e1a0991212d84ae62698f201886120be903247b91be15199ae15a87231a786a2851456b0019942003998212b98f21848176633828e1c88442659872615a90b91c9c176091a0691c8c4ae63c875e001994205d98ce16883320ae46830a386ae10b90d9106c3fe668800e660845246e841a66b85473cd8d3a335441b106919a0ff99a234d81766338ea22fc836665443ff003998211480066508176633828e4fd8b8e497999e15199661a099121ab872263c84c613099a662680da100904a41191ee47e901a46e872666b83fe0d9875f3a899511c9cf363518cd50ffc0066508176633828e0ff472300399820019942497999e4fd8546659845205d98ce0a386120ce82ee40a91f640483ff0ff82c51a0c00e6608452001994205d98ce0a384b612b84ba316989a63c99a63268062184833a34c8dce21d99ae162d0323cd91ee46f8cd5151c00e66080066508176633828e16b854610a991212d84ae62698f201886120ce88763e882c5151c006650817663385ae00399821a884520a382ca40491f640a90420fd90e664498f212d861280698990b4c5a283d401b0be8012100400f05d98ce00682d2644800e107842e64a99a212f98f20ce925e66742d3006817663384b2135992a0cb98f1003c01a05d98ce0a3800e47b904a259992a0cb98f213c84ee548400f00680066508176633901a46382d215184be13398f266983320ce8c4a2ed9952667a0f20a385be381800e0b245470b49082406801a05d98ce64a83560d7995266780066508176633828e3aa99aa16f8e060b2800a012857662986aa15142d3420801a001994205d98ce0a38b020ad82d2629814e15d869e1aaa1450b4c176) (ReplayFast.packedGroup 6 0xc582e6735812e63a475f5518f722818f7a83c954a54e8e622538eca5448e1e7f8816e1d7427303d936e54f827e4fe946209c8ad2413936e518909644e904254b8096216513b2b4904e518927227b8e6a399a04254983220409ce20b99509425cad254f8a062ad8f86551954a2a68ede44e952606f9fd681087321e0810654295363348f42486921e45b90962b8513b3e1954a5518ede54f8a9a0888a062ad913a487916e2b8917e7c4952d45fd27249d8c2a84e8a2a846953d425c8f654c40f754f954203d8f8255140f74db946203d827319f951103dd53e4db827e4fe8ad2413946203d952e0258272216c0d665640f754f827e4fe9dda549819a5508fae2b4904e0888a062ad946249c8a2a03d9ec654c8a962b8916e45f921e460909648691de5c2954a3988ed22fa8c0e2168322656a15e55140f751880f609c5ddb5508ad2518a11606f9fd68108782041950a1548d2654d85223309dd909cd53e09f93fa551953e5508fae0888ad23e595323288c7e7af9956050812e7758272148878e54240f754f827e4fe95423eb8a062ad95322a58ae245c917e481918244191de03d95455c2cad2395a0a2806952a54281021dd827103dd53e02495322a58a2a5508fae0888ad2518927231f8f96328981e84580f627aa1462fa970a857d54254c8ca231f8d920d09cdd09ecad209e615b3dc8a2a30a8ed239890fb5528f7a551509f2b49fd50bed53e4db95460be8f7a552827e4fea1161a642fb54f936e49c927609f93fa427953a0be952e43e9f13242953143ed4624db95462a6927649c909e54ea15a55080962818ab62b8917647c90fa7c4893654d95321f787ba20a615b0258a062ad89162fb945e45d91f243e8832854c7ba54c509f2b4904e0888956843824600e81b2059869a18a9fd50bed53e4db827e4fe82fa49c92764278c2a2509f1284ea11b54ca14a846613b2b4904e047803a06ca0417c4c2225518a9a4db8a062ad94622b8916e4879f121a6876e544952a1cb87127c55f13551866e3a88f865528ede44e95261db951254a872e38c87127c4513b48690962b4819a3958f3e806873284e9509427c94e4db953e5518a9a2818ab65508fae2b89172481913a5448e32427614f2448c7e7e66147852953621b87b68519531852c7e224a8871851cc7e21f888984ec10209c42fb551936e51889be2858a2a3ae8eae54e952e025a13a3de954a544869a38c816e0be952a1cb87126c59976035a13f009818d84ed36e5188a2a54b8096285953a3ab8eba26f95465448e32671827e4fe904e035613309f93f984acc2a3b0612304082321dda11f2b48271845cace845611b23d9535845c1be1e29fd5844c16e544610f2ac8256842c18600e610327b820583fcaca1f889f183dc5da17a9bf983cca1649c92763de8f8255295423988eca3b48e421c760971f7887e32e882e82588a9060c206083818265460ef21089f1444d18244460eb4519211259c7de449882a2599105839c2e674060d338c9511833c98a20960c725080ca080a0c327a8871151cac615160bf47c90f9829d21e2af921a3cf60a33b98abe1cf8e563cf609b39a86923b45cbf25889f1522cac652240f75508ad249c946209b826a1e2878e3d580f6041952654285520c595361488cc20b99cbd0aecad21e282b9825d11643c49732538971822cac62bb60831f7882d81bce623b2606b1ee88253ebc91254c4023008916a3eb60532b382f980dc9ea08051474609145445d21e44547d70a987d5806c752196518f40691cd26acec2463871d189c9aa2698625475d1da475600b3998c063b05fe727c8ec230a87f97f4cad21515fcf2b49fe57f1d52245b465b0b98625195c65627b86593c8c7123c859ab2988a661be476f2b4876d669c0fa05142fb1dc82f9665c0ca804595302c803964acad2088826a413812e331820163cc95682650b348190b15c3c94e1ee896d5c1cede3e7552348790953fecab23fe4d0b3428e6d453d21e45389b539bce6e39d8b51526c956825549748a91234769121522c9462bc54672b4877e7f94e3f8098e3d41fcabe1d6907d517ca022458ae14fdc95e2a24e3f1da86fa1bf857e38f536b02c8cc532acac62888ca9480c93623947c725587c547ac5e26fd509b47c90993ffd1f23ff51e73998e5e2d451bf3bb8eea2d4518f2578eea386513f1249df9439cace3bc877e3db49972558995263c95626350db460917d432cc4e3658ff142fcace1e38d023da471f305871d42ec55a79a50a33428d122d4509f05b8975421c11e080508328c820541fccbe3d0507b19d86211a0ca321a0504f06e9995412caae095475f1d78975411d0d6427504328a8c2a3b4503306881aa00e502b45b901b4879219402c1b200e4ffb06282553e7cabe39587563cf4e3f1018b51381c69a3b44dff30a8df5331c17e00e4cab2ab8aed2f8c7e221c4b0f48192012c0d13e3c891f24824aff15685f5262d13a259d20643d487747c913d1dbc76e06f9fe5)) (q (ReplayFast.packedGroup 6 0x21aa09e27a89e627389da1f887e680895367f988f63dc8ae1864c9420018a2e08089ea30a887109cd53a09c953d863ca46225614706a8ad964ac1a664a427309c95425518f8200180ca28b8a9227d8ae245c9106300a02e08081fe54c8ca227a8c7e85195123aa8eb638c9fb980bc16a80b618b1e2826d861d12248a8f45078c19a19d81e1860c7ce264617f385909585ee0ea3c661772af819a395915248b8f39525c8aa5258f3920be0be20b61732258a463c6616f2a8816e38c897585ace6a3b4616739e878a3db5ec730d9ec5858c77e857cef23d8615b2798ed143fca463ce49b726d90fe20b51f328391f184cc23209e498b262896d234cc5e2348881457cbf2457919983dcb8e3b340f72e38c99001c0f600188ee83da11b2888f922bd60f703d800654c9542243952e826caae813536f3138ca506dc1c206d40f700188ee03d936e54fa0f6153953224288f654b9536033a09a0516113803896d83dd53e09c8005826c10684c60970338a2a30da149001c006825953224c953624f952e2519542826954583cd49622a60cf1ee8972831c88a82ed10e450609b31f8aa6288887e1f78aae8228f723e2954a3b78cba22a911a4418b0e2228f1a1ed87ba387898e54e60938248971825d36e54f827e4fe800649c9276817609330091722b8605f413a05d81fca9e1eea0ce25c605f049900a4865fe33b78f3d738c9ca486400780e9fe24db927249d953e738953a077827e4fe904e8428005812cab2810c9922659fd72e687cd738e04254f936e28180f609f93fa738927249da139738ca927389fd62b860437f881d64db5fe37f8a03b288a0032ab8ae9122dfbe122853d7f8d53e4db827e4fe904e088a00249c92767f8953a8438246001c222413a13a00e8006806c1b20595fe354f936e09f93fa28180f649c9276806a13a7f8602f8348975806e1124db6003024936e54f8a0603d81d209f9fe24fe5feb2f683257f8d04e088953e49c92765518a9a7f58ae2738953a2ac8a1684382466bf9b323a889957f5d5464138f723e08f7a550954a30b854e845814637e8df633c8cea15c8ca62e583d5738d17230089727389531008c0224585fc32e187cd3edc30a3ed5f1321f88a97b1cc261f35ddb32f87523d15ce31ed87ba646952d656ccba22a591b30d8869487cede41f52072e187d1480ce6a3b351fb1f8886101dc07627c51f72e38b923b089e621851f32aa8ae506dc1b600e51ef23e8c7e476c88a22a91cb445910115dce4215d418328681811bdc2a61bd51c328ba0c546dce56806471f3e1871d46ac5e683d51932b292010b0cb7a0b0518b0a9a0b9461c2a681751830d0a049435c35264642eb0a482e915cc2a27fa429b0a685710bcc2920bc42ef0a482ed0fec2960fe44030a584011efc7a61ef47c31e987c10afc28e0af42cb0a382c922bcaba22b4977253897525bc94e25b497b25389792b8cab62b84f3f2af8f3d098cac20984f432af8f413cecabe3ce4f4b2af8f4922ecaba22e48b72ae88b522acaba22a48b32ae88b10b1c28e0b150b743590b5424d0d6424515346091513f1d1ee3f1515f47e915d437d1fa437501747e9015443d1da443505b4769059455d1f2455415347c8151423d1f2423515b4819159441d20644150574819055294d21e29450af48790ad434d0d2472516b43491a944cd0d244c50ef43490ed44bd16a44b4fe345a8fe13f3d16a3f350cf47090cd2c4d1f62c44f9b47d8f99459d1f646d50c347d90c13f5d1f63f54b134618b11458d1922c4515f4628b11294d162294515b4598a5126dd15a26d515745589b5454d15e26d4feb45489b5054cfea05459432ec82f70a482f5517cab651758eb383815e18c8591633c2225c2c1a609b4f472af8f45522ca3282646831a486814f5c2964f554030a994013eac2a23ea44170a98415413cad2413521b2b4a041477c2aa82451a32f6a03945fc2a680b513b2b3a00134ac2a634a47d31ea87d1386c95e386416725881650c8c2a20c843270a88325102c2a61024af32b18af12bacac62ba4ae72b18ae50c7c2a20c7431b0a883190c5c2a20c5499f255899d264c956264499b2558999220c7b222047cb1ea87c91f3c7aa1f348df2b288dd2bdcac62bd47fb1eb87f9103c2a610344130a98411238caca23848db2b288d9239caca23948eb2b288e93dbcace3db4f5f2b38f5d3d9cace3d9417705d98cd43ec00665045970aa8595166c2aa16645930aa8591163c2aa16350970aa9fc109dcad209d426b2b4826909bcad209b4f632b38f613dacace3da46870a986853ebc2a24684aef0a9a07d2b6c03a33181a208042733eb954103dc27203d485b2ab94891d7cf7232a42fb2b18a222bb42732aba0465508a222ab8ac64db94622bb8f8a5528abe2b18aea23ba04e24c953254b953628280962fba09503dd36e518953e0be827e4fe80f609c8ade2b6885a549867a1d7485b84590f91d7d462856952e0258ad24139272549875e272a042040950a) (ReplayFast.packedGroup 6 0x1f380ca8346317280891682963133098ecd8c3cb8621587cd8c2c4ba1045d2b0628991732d1d645e58e320296b962cd8e20d783460dd98b1638dcca0da833a6385ccb74a98b9651d94675d9c2a1079df1651d94610884366e559476f0842a74f58e7651836a0ce98e5651dcca0cd99458c1c33a0d19bb18c0e3028c19c4210f9c1d8c1c43610e9ee58c0dbb678184427795f5b6e89c8a1099bcd783c5be6d35dc37649e0e1078426712a0e27d65d2b0d49b550eac3aa8215b7f6df9d2a770841e6fb5d2b109842e6ea5b7f7549d2a10e9b7d8bfe2fe8c09bf21769a6d8c0c5d61749aed8bfde566b585ea6f562fb2e582d915ccbda15c62f73d98f6a39d91bd8bcca962b862ef2a589122b862eb2a5890a2b862e70a8829e0f562e32cc8b3e34862df2c68d218b6cab226362d733f893637d629b8a682618b4ca4622a62cf2988a661bf62cb2508c3221c62c70c18be58b0cc5622062bf28488718aec4123198c5a37c62b71d4a0f333487de21fa0f23d2617f1bfa17e1bc62b32df83d5843e01684341bb89b81ba09d62af39b8f698aac0fa00e41bb06e80398a9c2268a8c0b600e629f413a26e00e4d0b3d88d0a3d9629b29288b18a5e01e0f5613b84e81458a4c0ce051628f45a90258a2c90682962873b9a0a58a0c14625087c989fc232847627b27289ea21b62771fc80fe237627310e9b8988cc0ce88c626f08b81b209b626b16d862109cc2721ef601b08ba019899c22209562632fda25f028a25b3f391a5895c87e22c500b06e9009656c90e21f87de6566253040a11d2bcc9322bc624f3408de9892ca1e24f8af526dcaba1f789b5891cee231f8f2524eca1e24e8af5890c22688fc8822a260bb2a787ba82e623b102801e13a8eee3db62373228f2588ccc32250886988bc41e10e843675e622b10a842e77d41c705581c5889c0ce21a62230428145833ca9e21fa07e357a0cd887cf4640a8ae12f2ca9e25d4bc72f28bc627c621b3468505885ca9225d62130a5841e0b0523310a843675251eb48ca21247a9e69884c5b616f9c3948cdc9a48c9f3d883ce56829e0a62b849731ee897183ae0ea1574e133849095614ce0e425580388398525d885be600620f883980a1789751883c5b616b9785882d78e61785ae604523316b9e8d411d04648c6207204906d880c7e2249887154cc22a54c61ff3408f69829e0a645b61fb28a8c2a21861f715f8e4987cc9fa8334ae73748ae53cfcee61d18f3d87bc8ee37e61eb1ec8a89879cd0244e61e333f88d9877ce323c861db1ee9eed860cbc246f4fb70bf8fb6195857a00e592b0c38039551cbc22e08b51550d1be3d7553b0bf83d154dcb8e3138b513c8cee23c855333bc86f954bcc363b4511310186fd09cd0ee409400709c91123dc8006549ca26450551330b8ec54fecb921f351130019112062800609c91122aa8a2626489962e6a08a14da18221292773a881fd49cc7fa27c511300182722899112450caae8225113001827228991124fe8aae49c927664a8ae9444d54654c953a444816a2a7800609c8a262ab95122ba8e3223b914254d892224b952e55089fa31f89768338876291920a3c6514309c8aae38c8a9e450897a1ee9525450c87e00182722898aae2ba914231f89465505143450910e00182722898aae2ba88ee225511354e82722ab911227e9527549952d444c00609c8a262ab8aea23b954654e951238c95322a7911254d892224b952e55087ba31fa0bb25ba0ba226511309c8aae551953a54c8a9e21f9111552ca9e449a0ba25b55278138271472d1ca225511300182722898aea23ba0461a08f8a55095265528c7e5c18896444922d875cee229461ab0679706395915648961532e687d142dc6ba42d921509ce15209c8006812c18a286a049854c00603282720018a1a062927249da0d3851820180ccef23db553f1f888d954ac4ea80c550b03281fd09cc272551514b21f8a512bfce5e3864273875816a86a8f72854827254b953e54e8a9227d8f7a5528e62834897644d914a44590922bf8f5e33f950a23f95352bfc00649d92725448a323bc8eea54a871e1c4948a86f952619b8afd542c00649c927632b8cfe340953654287de22d80e286c93f9875e1aa3dca15209c952e54f953a2a489f65518f7a5528e62834953224287ba25b9136445a1d63d78a622a18ef21cb8255875ccae33f9536874c7de7c461cf28c8c2e1a58ed1824ca9227d890a1eea091872cc2e1a58ec5871c10e00e457301f857186ac27254b953e54e8a9227d954654c890a1ee8ae245c8c0286a61c327b8ed186fcf863988ed186ec69686dc0c607f61b34138cc586bce623d7615354f827254b95425518f8254e8a92517917230089f6854a1ab834896d869c57e38661a33959fe1867cc262d4619b1ee9f69865cba246b5fe7069921909cc00654f82720329fe5864c9ee083609f448917980bc1a60835fe754e8a9227d9546864a02e300917225095320018a2e54e8a9227d927630a8872)))) (q (q (q (ReplayFast.packedGroup 6 0x875c21a875649b06b80c61a2820d925c1aa02f8201924ca262ab813a2ba648f0629499922c7767f364870428d16239648306f87824276293250a29191fc9322ba89c227288de91eca8209a49732a789718d7c3468d7631f3dfa31d891caa689148d329788d181fc9fa81f51f72df91f55f7c75a5f763a38f2a3a15b0d6b25b0633b241a339776ce56776636706c826988ac35a8d95db31769db1487c41e88a49533dd921d054c952054646b2b3a4692bccaae2bc619f2a4a19d071c06e071630b319a309862c1be862616f27fa16d0b0c28e0b0608f0a9a08d5e9ca0e5e962d332ea2d23d0647723987f200e6473517891645e91d63646107255a10522ac8fe1f788a9476c87e47651ef21f8aa647b646f08c82698d2c87e8d2646b25687ae28c8e6227c6253088a2518b6c8ea252533b7669e221089f094a1e2da4a185ce1789c0d4a1dea27cb85d670b527b49e92864cb8c864ce62db7b39c8a1719f2d2c0ce322c0897585ccaa685c5283285a2d949ed27a31f8c8a4a0527b4ca8c8249e5d2b2ac9d292aaca0e2aa898d347c7b22cf87ae2cc893234788dd919cefe2a264631ee9f757e2df867878d427e24d1f0428d1e236644b8bf9b061689a8563dcd1e23a58b3250a451460d8b291291826da835a63d645f16b98e5916c7aa1eb8a2e21b645789ea0111b8c6e22a253234c69d5e10e9d2d4c6c41e10b9dd54c5d31623d890a4c653174c888fe4c55d2b2869d29914c7aa1eb80ca28b8865913c93691361db23ca1d98cbca2e8cb644f1ec87ae878644b62c992e6f0833672e61fb1ea87ae87e64470eba0b190ce4323e0930a2d464432858ab2264643f285899190eca3225687ae39a81ae27c643709f925990cd2fa2d4642f39a8f6990ac51e75064074b787ba4bc63633e1a1ad743e0da3258c523d7598f7849d0e0d0832e663a3f6713619f27d8ae185ecaa285e897547ec92647e57bb32b8bea37a57a72aa8991293c2fe1da86651adc77a85746b31ad8a4e1ac4f2f304a19d3c7cf1e28e8f2d5d8cc668d8574b5d297625ee84365d0576310897615d2d7e65d2842a5e957f3901a42a10d84425fc642b5d2843e5de642753193de1d5949d908cb9246b641f5e3985e10d97f5906ccfa33b8b51905c79e0bf86618f1c25e511635b5a7944209f93a9622c27e4d3579f0d89773077934d5c4d88a61784425e356f30aa82a61c04e1b3868b5131ccc722d450d7018a3590a4c29243556ef5bc973a5dc83525bb56f35e796f20ce97115e7c3360da979d5bee3c65be64132ca8411903e28e2fc640b0a9801e2cf80395d8c41e5d8640761397e610e9761900cb1a0b663ff18ea3fb2f383198fdcb8a0ee82d98f3c3a28f363f345991958fbcfce40863eb2ca8c9d8f1e3c65c4835a5dc63c70d7a3c58f9cbda0c857eb09f92455bed74a5be836a5fa63e32f383218f7c07201a85058f6d4361ee94298f5e39a51163d31d295dd4f5d01282a93d58f3cbce311c0720c843fb31183f98f2cad28f2875a1d194218f2cace2b494461d096298f1c3765bb63c35ab8cd25a063bf2f683198ecc07e0c54c933108c915f7c75655a579b2299fed5e5d5863de95915bfd81a5e696fe5f783320d897955e6d81a0ca974a5d6833e0db973a8ec96ed5bfc32a0cb83560d6979a8ec96fd5e5c32a60697968ec96f98eec0720c763b701c83158ecc072528cbce0c7547f51f94a25ce835e5e754a30d1832e5dc547f5d297ea0ce97954f9d3e603894e951eccbe32e94794fcd47e33494ed4f6d3da4fc874e52853db1d687524f663af1ff89493e8cfa28e163ab28096498e9c7561cf94218e8cace2b4956e501874a564639f017a37d8e6c73a58a63972f6831d8e4c05e0bd638f353a38b2eb8bf58e1c062127a37d8e0c1de026637f2ed82f1881c0da881637b36c8d258ddd4ba52c88f652b63733f190718dbc2f27d7cbf6790d16a40f5d8f2f68fa9606dd8e60697de0d79759782ca323b45db317285d270d5d8f76397ea0d99749763c3560dc977111dc4767829d461239e41187c6be193858d11dc4767d784627634477116847676c461b18789b218641e728a8a3203541c707981c58dac4da10463671079fbf0109fbd500cc5a5006207312846214ca2060fe635f018a35d8d8c4ea104635f2eca35b11a85323fb82f18d5c0a28d4d0ee3f45ad78d49ad61779bd58d4c5b216b9a718d3ccd23d0634b1f788fe22b634309f939d5b5e3426bf9c0616e9e4d5b0d6c25ae88fe5b5634717485a66ea63438d09ae21749be58d0c5a21699a7d8cfe33e17485a66fb633f70385ba79456b324496b18cec8fa24096b55acc90624596b15b0c8f624296c1853cf8285363376ca9c661749ebd8ccc06e07980d5215c856481632f03291c20808c1a27a91ae21960bb27ea0b98cacb7e2e38ec18c9ca0223f8ae18c8ca022a68ae18c7c90632ea31a3ce89a626b8ae282788a98c6d22a48b912243688aa2688ae1861ccba6568e5686160d30628ab228689922658b9a) (ReplayFast.packedGroup 6 0x13b83820c55b0701e808227c81f6285a13d6bddaf66c185e269c66eb251a1199b9ca223e2a0899b8ce623e1a1cd9b7cc6e10465472888f8a4504e731958b2e39ca5459b6d6963df968d9b5d58e3e095899b4d5fa3e095fd9b3d2b692ac1ae39a869292a4c233088c0e46f66cb58a8cba58866c75a48f7a5a566c35958f7a59665e32a68f8297848d32a088d147dca2a47d621727da215997c9f699761a739ca1a525cc9fa25c649728ba4958d9c22e8d966bf31b840d850c64e13586de850840d3edc76a3ed60cf240a0cd8c5cf7e8c560f323ca0f18adce568ad61ab2afa1a9259c8f225966bb3838e49856c9c285666b75f796021d395919acc77a80c66af340a3619aacb9e39264732fba47199ec71a99e66a738c8f1d9a8ca9a27d8b019a7c6be199669b2e38e499a5cf1a1738f259a4cede3c9668f258895e16462d33d189ae8b4668b30b86999a1e6865ab8f825aa66873df8f7a5a966833de93a999fd46e03894b199ecc823c9667730a8869458ce2238a9161966c8f6966665b1daa65a38f648724aa485306c91279b4c0b3068c0999cc9ca19a666f1d095dd302cc0a2d461eb256a1e999aca9a3c95d837cb9d821099dfd999c70e58966632a6855d997ca9225b65e33b88c82978665b0c4850d995d0de46653f72d4a0264fd61e324da1e1893c54a89366531fb9191993c7e297d664b15e8165667d99e718833674459a715099a5991c78692e86657fcdff2098650f2a5a50d990c18a07f64eb244a4e9864c9c6864663f447a0be97c663b1d6958598dc90e6568cba21f87de4479496290915598cc27e572662f2458912590662b2429575989c27e4e4662308a96f18e6e3d28e69601987d34e0ac9375986c0422db82c54f2c7ba4f2430b0c2808d985d0d240f66131b28509983e23230c854e9088df9982c2aa0a88669981c3428e7660384298f18a4c54e8a465ff0c2a49d921c7e292165fb0aa82a61bc65f70428d0646465f31f788f220a65ef142a5eb01f8321196c19e1d38659979c27e4e54f1f1c68f1d978c7163c9658b2a8a589977c8f64e664cb38da4c9976cdce32865d701a8039974c49210065cf01082c5900e4021046417905865d972cb2200e61734418b0e85c65c713185513c7cc823c7658f222a58e3c661d323ca1d1970cc8278e65bf0eca085230c8c227c65bb2a98f26291888996dc94237e63d31d5a3d1969e5a62a255a75698cfe34095a1569d6e234595a596cce7a1dca03196bcb921f460d374a87aa83465ab1f8892a42c5e7779d9b2616e9c49456c87a45665a73bca5a31bfa59f31b8881879c77a87947c728387c5966c9ae7c44e371eb8e35965cb922df886187fce7a1e1a1fd964cc8622550074569005963c7b63878aa9962c16e2c065871079c39960cede3b896293e3cf8e216657f21f882588dcaa688d657395c803995ec3020f5657724aa005886c8fa038a21995cc1b60c280b603f87f2023656f587874a5a8656b7269b4e16e9e8d959deaa1779c156b5dad66fe9e4a16e9af542dd0b63c8656300683218facb168fa46ab0a886a9919cb462cf87b2919655f1ec8cc563dcb321eb8b3e1ec98f5956c6661958e7216565575e3973616e981190ac3ea321a429954c7f227c654f0c5831a0218019952df2e78e843672257a728387c67f597a5951c31e021865d212c84a1f35dd708e8a8928dc436723489b7a89dd610d9c0d224c89228d889994cc2b21499bc5944e53294448472119fc1950c22a3bc86fd94fcb923158c95936ca8a317a4d994ec93222065376d081d266f653307581de62a652f2e691ad94ae33e6c09a82949c5a26ba652326f8a89947c306143651b2b38aee2a28eee00765172e38b9226765136c081d265561d72b0a1d5943c87e23d8cd2942e31a3d1592b1fa8871520c8f68bc526f0a9948249b9929941cc8a1c68f1d55ce5061d2875a55c650758e874256a64d72ac98f293565037619d4a10d9ba593fcab22a264fb341810a2384113044803993dd1fe406970593cc3ea76162373b8871688d64ef322889593ac8f659f64e70419219938cede82962872a5890a8a1611324287ba8448ae1937c6f218b8501936cd1622064d7380899d934c0ca28ba4962b6648f286a48d933c7ea42c64cb02e88718a1c81a22662571d2a285886ccc2895618f4068f9d79bca3a863563f3218c8a58f5d530638255750dbc64879d41684ddaa7cb842a72246af68c99f210a9a111aacb360a98b4288646a71a99d8a79b86aa7b946a71a99d7a1a89d511a9c6ae1a99e61931dfca00764c31eb895a27c6243258a24192fcc8636364bb13184be3db6147272a1457d6df5a92e843a1079da992ede3a10b9d4592dc1a20595e1b77a9bba1109e19081c9ba2758205840c9c684064b383883e192bc54a24da22192ac2aa0a88661929c9d2257859619864a37b99eda2219edd80dc9c280d649f1fa808d42cc8722198b8646b498b48890b21ae48272538a9e45640af262882502ac0aa00080ad)) (q (ReplayFast.packedGroup 6 0x52668d39f291fda33c1021e5648b069a4899cfd10222567131e3a25183cce561d4a0f1401c21a401a73d403d00e9c440af27e87ba23c87de02b51f347c88462aa68cb39a89f1a31ce5e9ca42130848705a2dcaa2a2d68c33998c063b45dcfa309dce735832e70168c3a309bbe0cf9b65a30c3320d59cb5a2fcdfa54d8df5665cb2e39f859619740bf66580be0688039a2ecb828605a530119a5187bcc7687b5cdb2858ed1308ce6228a8c223b45caf736835e72b68b727e8975a2ccc028856183398a7868608f61782ce629ea9e09a2bdcb2686848274c49671ee8965a2acace8efa54ea29ca7686b68a3258895629e9d51a27c63a8ef689b1e18699a10c1a6a10689707d81ea27c68938ca8ca5a23c05a20680a28968bfda22c6be1636887120806266280e63f8903915acc4e15a6883358881e0de8bfd414c0da12488a64148401790c4c68e54fe72ec83522fd9e426624f9b34f8bb622980ea33690d23f9409f01680462da880e027a77d0a5c296036805a3e646eb0d486e99cdd16a2fe46eb2ec881a0118b6a9cd82923219f5d013c04e1ba687f0178bb20d482f58dbc33a2ec80628db687b131831da1dcbb20b368732ce8b8e1cb8e4a2ac822a42a686f2798ec1a1acec239a8e5e16468670e98ec5a18e6562ff6853031a851a17d04e00e685b81287c954bca2a39a868e54b683fa0f897183ece6a28c948a83e8ec9a14ca32a14620f3b9a20da15d2aa8c992b286c68531a5820d26ace6226a684f574a84b3de95d5a11ca323988f869ea8ec1a10c20204792199cccc029976327069921a28c908543fc2222b4895a9cc86c691945471dd854522ae326334916e445901a43f88a9a0fd136445a1d1a0ece6285768373b08eca3cb8699a0cce62858682f30da80da0ace623e2a1612c0caa227e8b01318cc6222068271a5a819a08cb162f08e4a3b0681f28aa0fd9edca9623da7b5a06ca32a0480b26548cc6a05c1a24206813851820da03ca2a21c66f73c38f0a76a5d970aa82a21955a532d8a6f5693c2323bc877e1bf5a4b75d9cf21209a2d691da466d983526675a470ab836a66742cf0b382f1626d89a693589f6949a4a206989d626d89a2069a45644dd962069911a02c36aa01c81a71368039ea8de59ffce6a1a48a325228eca2e0a6b991ae46a4c450b71ce90b593bcaa693b409f43b8fd202767fb088925a495a0159fdc1aa01d67f30c881ee00665cf2dda5cd9fbc2a20a985059fad56e501873a55a64db06b81a61e44f4f2b38f4e93667e731788be22067e32fa8ec19f7e0529c38d2a3d750c730e8e6a4315fdb9f79fda7c18d367c267df7c39f1e3589f29959c12209a521f959a22e4879d31959dbb270b84266e15af736ba7a946adaf646aa5656f5c5e26f567db16d9e55792de4a16a85d66f65e4b6fe85be79267d702c80ca07b92719f4cdaa9ea67cf0e7a3e1052e54e191814991bc1a691b67cb445901a7c489ae3ce67c706b865d9f0cb162f38e4a3b3465b19c86599efc39652867bb1c8a2f1262c55a262a0a1618d8629539d099edccd221fa31a8d367b30ae8a8686267af022831d9eac71e3baa36142dcee2156871242d67a73e295259e8ca26800679f06f909d02fc1aa02fa0119e6df3270e842e76167972df8ec59e4c1be09b670b23da2f29c2916d9e3cef21cb678b35782b59e1ce623da4997945899e2658a121f367831368bce3ea4c73256895e29c8a7631c66879a1969a5a88f765a7677f221880e1ef491b34f88a6246677b27286467996777217a0ed799c14e0c8808627c4fa33e882c56fccd563608d6e7e55aef6fc9e669dd85e216b9aed6fce77a6fc9c361709bd96fcc5b21799bf19deda6e69d85b66a167777999ada16f9b15799c5ea17785ba7994c9334f8c919dcc64a8f3676f2dd85ea01282c58fbc0468fb80a1414c0ea3f890519dacb660b167670cc82c59d8ca8609e61871d5a1858b4d01a4458cba22c825e8b4675f3418df1223d106223422f08b8269299c932299675b9d685d216e9e599d6db0a1689af19d5c3360d69cc16c6db1a9d59a8a16c9bf59d5c5de16b9af16c6dc3a6c685ba79a675365e881a7c063ef8fb82c19d3c2d60b68b8a21b674b01c83259d1d212436a19d972c29e97282d99d0ce0e163488f1ee888d9cfc21a067873a098673b2d68bb22078d622fd67372d882921ef90de40b65a73bc8ace9695eab31a801d795deaa6fc9e661719e557aae73670d85a27aa673716785ae70567332b4822287a470f1c3855a0ac9bd9603e68e6034a4f39a868e29348b3445901a22c672f0b984a9966d01a4458cd29668f392bdca222bd672b28c8ec990fe43e3926727018846a0bc672301c8386035671f6eb9c0a0d19b5d9c6da721709c159c5c222847671300692719c3cc6a103670b2ae8a9645267076d39ed61749c9991fc9562578e4922cc8b622c89ae43f4a67041a47e2978a66237a70327a82699bfcef23d766ef18ea6ed9becb3a16566f720687bd9bcc6de34a66ef) (ReplayFast.packedGroup 5 0x398a1128b890e5844ce623e1a1614cfd17252053374cd932e9ed933d79fdd7274e84366e450bf7619e021099f31424c73263342bb1e282ba06fa7613cacf8687f482727da1111cfe44a8bf85aa16fa71917dc73e4c488264bea46a491a4364c288264be92de2a592ea8a292d6398a46a491869e2cf8b3200ba1164ae9e7e3e190be4a5840e0c985f622bcc8a00145f74b787aa17d88ae4bc45f73b887aa28592822ac89924ac8e1e05a8712156867617d90923ca5e7f4ae869e00d8b46166930a4b792ea20992fa4b588fe2cf8b224c08c962528c7e79f855a4ac628b91a924620992fa28192ea2cf8b462d38b322c8a1fa4c0a432241930a2a68ae245c8b0e97880051cfe46a20992ea3b992fa4918a06a33925a93092ba395873e4be92ea2cf8b462d38b322c892de2a5a28a4c0a1fa4c58a96829a9273de9309729dca642764c32b481bea44a4c228a92f24b5a4824a58cd298f92dda33e46a491882609f92f98a2e4328a25bd72a993353fdde563fd9bd67924ff779585ce792423f08f8ff5916c0d230da45991ac8264ba930a4b7887e4be88f61ea8b3e2d18b4e2cc8b2274a92f2a338f7a90ca46a4c081a662c925a91992d5a33c7aa74a92f227d894e23d8ee29c2a1de086a8564964827209869e4859259209d2ea20992dd9b9ccba47b482721f821a2ae930a209911a9ba93022aba09a9b992d66569311209caa63b88a221ea8b0e20992f22aa91424ac8e1e3dc8f21919caa625387ba27ea1d644091362228f0625b52172888ad22568aae08891423e2a465424d0924855ca7a33921922bc87e1f788f21eea63e223911a22b84921279ca598fc7ba27fa83e87481d298f61fb250a1f9a48cee632e8f41a47ce623e190bda46cef2a45cac62ab822a87a64c32858e6a930644b8bfa44a16985ba705691339a8ad206fa4c1a43ca7629b89f1338cc5a8da4cdf5a18cc25644b073378b06338690b0ac9bada41c4c23ea65cf2e090c53e6cc423e660c3175a5cd013cb5e206804d804e01228ba0c1442c9fe31f8aa621f88fa1f787ba87c888a442a0be074882947bc7de1ee91eda40cb9e9ae67470ec91e1877ca9a9d1a1dd294caba21f8a529cf68ff4788ec1449ce328854feb23c87de2538a9e1ee8fea4419125a3ec8f256768f763183426d868f38cf9b01a3bccba9f268eb1538c2e37e68e71d4a50da38d22a448a1d1774c33277468df9888039546db1a54668db39a8c2e1a38ed141ec19a1569079a35ca16))) (q (q (ReplayFast.packedGroup 4 0x22ca34a32e89a38bf929922ac8f62a58cd23ce8ede268a50e22a87321d4a27e03788b245b931e5208a2a281a9127f4923d268c8f62a589a626b8ae28279f1122dc5f64ba92ce446876e84892be858929e4cc8cd21d48e564c58a3a3d1922a48b91224368ae22688a0622d924e037a46d4c5cf7a4cb511b4ba89064c5a1fa4ca4a3b2b58a3a2a693353fad2de17d92ca2c88b3e3fa93024468e624ba925a325a1d29ac8cae4c297ea31f8b462d38b222b58b3e2cca43223d87aa0019d2a4bca19e47b917a4b591d69168d8e1499265874d2ea00b811a8b8930a31f92960388cc2695511b4c08b3e2cc92ea23d925a2b587aa2d18b4e2c8a43209f92464c49d2a8b492f243dd16e8674feb49692ea17da1fa4c5911a1ea827e4b7887e2a592d628092ca3fa924674a9ffa4bca406024888e43da5f13fae31a4c4a1fa4b592de280827e2ae87aa49192ba74a819e3958fea4bc511b49692de87e8a964ba887e32b93161ea827e4b59246280a1d274a911a44592f29019106300916e222a65e2b88f064c2631b3988f869bf4f3b2a5887e8c6a7ca3ce916e2698ae191aca2a21b631f2a5887e3b7a31d912ce623e186b58bfe1fa4a860832fba0818a2ce621ad6163) (ReplayFast.packedGroup 3 0x82692d644292dd0bec2fa064c1924be45f706492fa17d88b24c4a82a4b248b34ba92de288a912485a916826a0024aea1223b692d623ba2b64a541933fa819222a9312848a161064c19222ac5f64b241933fa88b64baa92623d8a9621f88b228e8e569428e5622c88aa23d8a962ae8cba0648a060668ae2829916e290914e1f7a122268419322c88aa3ce8a021f788f62a58aba2b8a0a645b917629091168d29156037819291ba1321dd92393cecf3a922925287e92493ced23a4a898b24a64a3b22a876e848928922cc73222a88f62a5a12289f9fd248e80de2818ae245b9116)) (q (ReplayFast.packedGroup 1 0x3e4930a4c08a222b188b622ca43a81392ba4b5a1864b748b723b8ae922cccba3b787aa22c92f22aa8e1e4ac92de001a7ca47fa50522cd246) (ReplayFast.packedGroup 0 0x19317d925a06488aa0bea91a4c442fb0648aae06492ea0be8f72)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,44),(2,14317174956040),(3,62247595),(6,8142874722520726),(7,61437099),(8,276136600307031751799606276),(19,11407790846519817),(29,4439367835568378503),(39,3840672102620681),(42,18151616032777),(43,2093335735418264137),(47,13838701380761),(61,32946379498),(68,7296520131519631),(82,4006810749442281639),(83,26757124263),(84,14816060118673427),(89,12252775786643),(93,14311925762056),(94,124653),(96,7507627572015766),(100,105667),(109,26086294679),(110,13357122403982),(113,12528190827145),(120,5047131594090096648),(121,29169357446),(127,24736245896),(129,28368253588),(132,1182763120097559780877466),(139,21380015758),(141,13356719748742),(143,8811376984816277),(152,10066995192540174),(154,21381065870),(155,25543128214),(156,10315903189158404),(157,25543126158),(158,13078081645710),(164,20217631100425),(165,7009926146103710212),(166,10774259140945426),(173,12674429190720552),(174,17626459618958),(175,10280715588489253),(176,20075359784997),(177,10280715587439108),(178,10280715588487684),(179,1034912775655315754502),(180,62747819),(181,51728549),(182,59855013),(183,32274499755),(186,10347922430381574),(187,10351222040580135),(188,10351220965264902),(189,10351222039006726),(194,3573301278731210887),(197,12530342776454),(198,15829952975015),(199,15828877659782),(200,15829951401606),(201,15829952974470),(234,46484105),(252,6489729889394542632),(253,151305),(254,10492439491008010),(255,10384342939601924),(256,10492234943714826),(258,48848043),(259,31455796395),(260,61430955),(261,62740135),(262,17625267677880),(285,4403900197238269999),(290,2021134443441310212),(333,59091664),(337,15487026937497),(343,6849983777411741756),(346,32140282033),(347,219935),(348,32125832847),(349,1159188325357606077547674),(354,2723222556571671756334),(355,32529542323),(356,32528492178),(357,32529540754),(358,16655125669522),(386,116901),(387,125605),(390,10911423485731878),(391,16655798593191),(393,10913279717174822),(405,13081444705446),(406,5588619080542999071),(416,48050836),(417,62223531),(425,4258096022131628091),(426,4584115650590230158),(427,2180108500249846241806),(428,11052161512006698),(429,17626476148399),(440,2309849960702910756523),(442,1967268544432590345),(444,13081982624938),(445,15285306875051),(451,1737206280162253232681),(455,8988677403673762),(456,195425),(457,14868144796308),(458,16937793188009),(463,8597655107217461),(471,115329),(472,64346858),(475,49114783),(495,11406618723912196),(496,11406619797654020),(497,32808217236),(498,55677125),(499,59871429),(500,30657319109),(501,62217387),(510,15833181032070),(512,17205419931314),(516,201515),(521,2309931074535594569),(523,7587727005259697160),(529,61186757),(530,30656531081),(533,31328406153),(534,67232481),(538,15970888681608),(541,215893),(544,61447371),(547,7515246992599323721),(548,22829382801988),(550,2180108993658642001965),(555,32823885),(558,11759150042745870),(560,2273262788112292355734),(564,16453806429839),(566,16383207118022),(567,14321487285390),(568,16383207117966),(569,16383207115918),(570,16383071587470),(582,6056750865802366991),(590,34423030473),(596,13449174318341663),(601,1660426739395105288),(603,11970670340647492),(604,23376050819604),(605,11970670340647444),(606,11970670339852308),(610,605636477998175472085530),(611,16797136956100),(612,15147331848340),(613,16799419706004),(614,16796599290004),(615,16797136160916),(618,2365785514631966057634),(621,558200063828146558086152),(653,2365440418530687476269),(659,12875149955734),(660,1127200186143294134810),(665,59088543),(694,7613177733124230),(696,12393708111573072),(697,4620181768873554097),(698,30256771280),(699,53310635),(700,67224271),(701,67224272),(703,33618519730),(704,1182847718875460561428),(705,12886153900104750),(707,213885),(708,7011619336587609122),(732,13659239540611112),(753,8213862748890262),(754,11970669802986004),(760,8177645703238280),(767,24754071572520),(768,213845),(770,4367979984651125922),(774,11689679224095309),(776,4620675308927414434),(785,15829951401609),(791,8425243860378778),(792,62758091),(796,4295746193206367394),(803,586608428849823252764712),(804,6561154026619312172),(808,123117),(810,131297),(817,13353361943174),(823,8951010109743727),(824,31854513807),(825,10527830424705064),(834,2365785724841891552930),(839,17487018434243),(841,17487022103726),(842,32126885035),(895,9023792647082672),(896,52529829),(897,4620357345918668952),(900,33199580821),(902,1182864974000693092902050),(909,27030013074),(910,204577),(911,1088250721305269230191770),(923,8989020060222626),(924,4384196537493314728),(945,34423820472),(949,16518358590119),(967,6849983638764022317),(968,6849983638758520373),(970,34288791215),(971,8530729726726818),(975,13449243307570735),(976,13449243308645438),(978,13449173917031486),(979,4638688885357502106),(983,17626477227246),(984,17626477227198),(985,17626477223102),(986,17626476174526),(987,17557085609150),(995,66970337),(998,1025760718628887204870),(999,13449243308617247),(1000,1025597568283200200196),(1001,203559),(1002,15828877659791),(1003,31319215759),(1004,207637),(1005,2272450906523686490786),(1006,219983),(1009,203529),(1011,207625),(1013,199439),(1016,207631),(1017,1034912703362023300617),(1019,156455),(1020,32274502889),(1021,4402140566583798322),(1022,28637738137),(1023,215833),(1024,211743),(1025,576997368096435623181838),(1026,26080788119),(1027,2272956331818542517910),(1029,201509),(1030,211839),(1031,25012299410),(1034,196449),(1036,26080785047),(1040,17625266885304),(1041,196407),(1042,30248350868),(1043,81543),(1044,2003333352067440134),(1045,213805),(1046,217901),(1054,5588619562386745881),(1055,6886012574027243039),(1056,24736246932),(1057,14863981684879),(1059,215861),(1060,41759295),(1061,32528492181),(1062,215863),(1063,49888918),(1064,4602202692570930850),(1065,121457),(1066,8354875116201114),(1067,211771),(1068,7614420870335624),(1069,605617924223172611423770),(1070,2364576219976998612533),(1071,2365441266262491559981),(1072,199487),(1073,581386830296207356271087766),(1074,62773993),(1075,204607),(1076,208751),(1077,2021204812185488911),(1078,220001),(1079,201541),(1080,203589),(1081,17556546614943),(1082,207685),(1083,208709),(1085,28329629755984),(1086,14311925769224),(1087,8951975018068639),(1089,213837),(1091,217933),(1092,4511881036793994906),(1093,211791),(1096,217935),(1097,11971289486223892),(1099,207697),(1100,208721),(1102,17626474052795),(1103,2198555448270330287631),(1104,67224280),(1105,219989),(1106,3811453721503374023194),(1107,7444104811786046486),(1108,7732335187937758230),(1109,7588219999861902358),(1110,7519155002404807706),(1111,539384709942891189391394),(1112,3728498226572526126114),(1113,199535),(1114,208745),(1119,65887403),(1120,8174891275718697),(1121,62741675),(1122,24472538767),(1123,196465),(1124,16593392077966),(1127,203625),(1128,16524806543015),(1130,4402140564700557365),(1131,59877573),(1133,5588935808879710742),(1135,8989294401258658),(1136,16592585175700),(1138,11794198722288202),(1141,217969),(1142,1016519721563463126084),(1143,32932193938),(1144,64311461),(1145,17005177570466),(1146,4620283948412502069),(1147,2255783218302982729),(1148,17624996365013),(1149,17624055783625),(1150,8495405637407428),(1152,16798747553975),(1153,31328407749),(1158,41757838),(1159,4258024827678390317),(1164,4617890167421950501),(1175,62247601),(1179,1690963467359837248552),(1180,1163827537165161588665478),(1181,17693829048456),(1182,63014509),(1184,64072388),(1185,4403829692127303733),(1222,4257884074858010149),(1224,4257884090161715749),(1230,2180469422367125315629),(1231,14645507924205133),(1242,13353361943177),(1243,62773988),(1266,2069859743371461167640),(1269,20149716407823),(1270,4582072343223623208),(1273,2069752224193508560911),(1276,2217326388580790099496),(1277,566865534806481813436712090),(1278,62230725),(1280,31856088719),(1303,12393710260369481),(1305,34274623126),(1310,3717099735644167720),(1311,8178122433841193),(1312,12393708110519885),(1314,34420649625),(1317,605636479971939107771462),(1318,32805857940),(1320,16035036089990),(1345,1921456566119264700936),(1346,27026076308),(1348,17624998441129),(1350,2364576222462729033772),(1351,199463),(1352,211767),(1353,67224217),(1354,8460704180426383),(1355,34412523177),(1356,17549017314994),(1357,4422058708693517474),(1358,4185826977996690084),(1359,16383207118025),(1360,2365785584796439774370),(1361,4422058708291650722),(1362,2092772303757417028),(1372,4583551325958077983),(1385,4602096093067516974),(1423,8457045773939757),(1452,14183085425233),(1456,16520375747153),(1461,3753481068554002485),(1467,8178121091125289),(1468,17205151221402),(1470,8178122433302569),(1471,7858783027546153),(1472,32932193941),(1473,13449243309403679),(1474,25543128217),(1475,6128983214411520585),(1476,4620004879959654445),(1490,7859057904404525),(1496,62740111),(1500,11565288149001),(1509,8952247061117486),(1510,3377775690813640562191),(1511,11565288147465),(1513,30254928020),(1518,9023792370212457),(1527,12530331975199),(1532,8318861535430701),(1536,8600336512665653),(1539,17620553760818),(1542,8178123510204457),(1556,32931145365),(1560,620020380679398411611438118),(1570,11565298634783),(1574,2143576213353649967630),(1575,2199348791139014054414),(1587,49888921),(1592,4330500227388971077),(1593,4185614698131509797),(1594,32931931799),(1596,32805065364),(1597,8953351019256974),(1602,4294123993434185224),(1603,25012299429),(1604,1921998196476869644842),(1606,14320680391304),(1608,63530651),(1610,8177645701632135),(1613,32931145362),(1616,10351428197436934),(1617,4185967233640484909),(1620,13353361941641),(1622,11760322838567497),(1634,10351220562611727),(1635,2152799587730993481769),(1637,4168023892954000530),(1639,2143575159334322085929),(1641,14317183635591),(1642,15212555105970),(1668,2254760801407108962349),(1681,2143575159334315774473),(1682,2143215012239865051183),(1683,17548748608671),(1684,22279223282185),(1717,3393193098364350517),(1723,8597929985124405),(1725,8988607600222882),(1729,4439367419895815815),(1734,4618312934497517621),(1759,4257672983957496877),(1781,15419360459341),(1788,8390126304813617),(1833,17479759380118),(1835,2143143165740500405285),(1839,8670640300698771),(1842,189281),(1846,17625264532152),(1848,56966798),(1859,9024755801905892),(1866,55937177),(1872,2180108711771348426797),(1876,7755155661992082),(1888,2254760801820231104557),(1891,16447352950415),(1893,25549696675),(1900,8597928077978133),(1904,4618383166602771501),(1907,3753480931387678761),(1908,2143143161478819106341),(1909,8811378329097365),(1910,13449243306257967),(1922,2365785408869735941273),(1923,2365583970761425308180),(1926,2180253249584195723309),(1936,16447755603590),(1938,3393193098356226101),(1941,4402140566583830581),(1945,2273100658525699920039),(1947,22831403409485),(1949,2364612251259747990581),(1951,1921854294739407362602),(1962,65893547),(1969,61180585),(1988,11759150178277958),(2006,4403828865614538797),(2007,5318195439232651304),(2018,2199422119911302156368),(2031,10280714513697289),(2032,61182149),(2033,181047),(2034,120485),(2035,25550470806),(2037,64327877),(2038,4295746327954907708),(2039,5840647836106263044),(2040,13449243309435966),(2041,41759374),(2042,16448428265094),(2043,6597218146119605291),(2044,13479879285156878),(2045,24736246920),(2046,48050824),(2047,1755833597797380152840),(2048,59093200),(2049,16383207117454),(2050,17624998465240),(2051,181077),(2052,8177095001846408),(2053,26080786054),(2054,23932512403),(2055,101029),(2056,64326293),(2057,8847113526539938),(2058,1201699009486669683989658),(2059,14868144796296),(2060,17556546616507),(2061,26749511816),(2062,115408),(2063,2180468999317534040100),(2064,15147331850388),(2065,63292124),(2066,55939225),(2067,59095241),(2068,34426681015),(2069,199475),(2070,20287290891304),(2071,28102444191),(2072,4241209726855632538),(2073,62245035),(2074,3027142627610009571910),(2075,17626475638968),(2076,32274502821),(2077,6489096157976879656),(2078,12674015932998184),(2079,1876493624525753364),(2080,3027304756852862243336),(2081,86181),(2082,34418833624),(2083,25684435627),(2084,4510276845343252),(2085,54366889),(2086,115401),(2088,26268053304887),(2089,605636479971047367548990),(2090,199467),(2091,5516420955713332775),(2092,61165733),(2093,23802237041),(2094,4088820295309897),(2095,215881),(2096,10281884489632265),(2097,6146716136868451396),(2098,50166451),(2099,610229105593528476797972),(2100,55919769),(2101,119461),(2102,32275028708),(2103,185137),(2104,121509),(2105,2364575797764532493865),(2106,6147422235541944380),(2107,2273154701721233337481),(2108,2292126543291641391),(2109,8671673248493752),(2110,2365514803251318182041),(2111,8670227180917398),(2112,33200091796),(2113,8670639898856598),(2114,14663329327750),(2115,14663336150150),(2116,34288793247),(2117,66940575),(2118,63292112),(2119,25543128206),(2120,49110687),(2121,17556276605081),(2122,9024137058431177),(2123,10316724192172072),(2125,25012299435),(2126,7331704637832846),(2127,28494080647),(2128,25682597543),(2129,13353361944200),(2130,15971963998856),(2131,4620003840698401357),(2132,32939020485),(2133,32528492167),(2134,34420657848),(2135,17626476149947),(2137,17557083483807),(2138,17623381274807),(2139,23381421615641),(2140,7516516383613558861),(2141,605636479688952568639001),(2142,1182847721010469317140),(2143,3429363253768696981),(2144,4620674075600714914),(2145,1182883430601354145311),(2146,34273574554),(2147,14539958843371039),(2148,33200091784),(2149,55675557),(2150,2180469699157761759817),(2151,24206461151824),(2152,13449243309407287),(2153,17212682106551),(2154,1182883853432964804127),(2155,34426713326),(2156,13353363518101),(2157,24740442772),(2158,44380820),(2159,17555873968312),(2160,17623381274775),(2161,6837815878689935),(2162,17624998433433),(2163,17625266868889),(2165,7444350964144305695),(2166,1921998826287383482940),(2167,2310247732943550005),(2168,17555867407558),(2169,17626474837679),(2170,17209723291290),(2171,9023791833340497),(2172,997784500822728020500),(2173,8635867705732787),(2174,63279811),(2175,17626474835631),(2176,8495405637407368),(2177,2021521471535075343),(2178,4619545076598636597),(2179,605636028695670863459895),(2180,10278584881795109),(2181,23380216818196),(2182,11759356201950751),(2183,605636407631978352910398),(2184,14321480457864),(2185,15970888681641),(2186,10280715185572361),(2187,8316453904472613),(2188,32399263913),(2189,13378874284209709),(2190,8988945424144015),(2191,4511848055746174106),(2192,8812203233877139),(2193,6849983638351935547),(2194,67224265),(2195,9024755129766063),(2196,49897119),(2197,605636407174237379393055),(2198,185097),(2199,12706511497464836),(2200,529875341137308364835844),(2201,29577264788),(2202,1465024077460194977409558),(2203,49888915),(2204,1755508912484799240746),(2205,27971654791),(2206,15969947823752),(2207,25550470798),(2208,8494028689579144),(2209,5984587445918011913),(2210,34426681007),(2211,185125),(2212,32399250062),(2213,8176335728233608),(2214,1579910274085024945679374),(2215,26088129695),(2216,13354303825033),(2217,13354303829641),(2218,13355109131407),(2219,2365785303046307806370),(2220,4277481785309874312),(2222,9023788612148395),(2223,8177439543233672),(2224,62233803),(2225,4439931887864602281),(2226,8494304110137992),(2227,15212555105962),(2228,7444458926604590623),(2229,9024755128704688),(2230,2217904611379285953678),(2231,8460704186473646),(2233,15966585308808),(2234,12393708110518857),(2235,12393710260367437),(2236,12393708110520397),(2237,4620674419198098594),(2238,62214309),(2240,4258096021861596205),(2241,3392910653373043239),(2242,62743211),(2243,61180553),(2244,8672153878753449),(2245,1173570164832963957310),(2246,34288819387),(2247,4477020381945421),(2248,12393711870976073),(2249,41759380),(2250,17625265851096),(2251,8494030172533396),(2252,13766483585673),(2253,2180469280802050449461),(2254,15420035998287),(2255,4257884226808998421),(2256,14588955633695),(2257,3212766661833941013),(2259,6886012574018337839),(2260,166665),(2261,11439874102266884),(2262,30106267772),(2263,3947871807229455),(2264,34291180270),(2265,41756302),(2266,31451860623),(2267,1034912703362425965071),(2268,156425),(2269,15420855722536),(2270,9059870506851502),(2271,10351839440555526),(2272,9292596612697092),(2273,20218434833935),(2274,6489131755068493864),(2275,6489096157701104168),(2276,10351222039006729),(2277,16447352950406),(2278,17479759330847),(2279,10351839440555529),(2280,29979401279),(2281,12803062398519),(2282,14595398087252),(2283,16522794081353),(2284,12530342776463),(2285,12530342776457),(2286,15828877659785),(2287,16448428265639),(2288,17482428505647),(2289,17475986554383),(2290,29979344431),(2291,31320526473),(2292,12806283623967),(2293,8949633572699703),(2294,7472852004801054),(2295,8385998717784711),(2296,16036109831814),(2297,16448426692230),(2298,63036135),(2299,1299467443392221702),(2300,188265),(2301,61164169),(2302,16036111405223),(2303,8211108992733351),(2304,23398797477),(2305,28505313861),(2306,25009398918),(2307,10316731723073576),(2308,60644523),(2309,1201753393334602986503318),(2310,4367980327575576226),(2311,4619545076330201133),(2312,62236869),(2313,8949360045358632),(2314,2179892323954302148141),(2315,17626474052791),(2316,2236279510273802961521),(2317,26213925401),(2318,29847547545),(2319,8636831934548116),(2320,55937172),(2321,61170341),(2322,34288793263),(2323,34288803523),(2324,27970078361),(2325,8176613294420616),(2327,2143034725444812558885),(2328,2180902044724540774985),(2329,610339731838715503605279),(2330,15969948371080),(2332,1182631054339324796969),(2333,4294759445663655054),(2334,27287956622),(2335,64342227),(2336,48062111),(2337,34279887535),(2338,25144671897),(2339,64072345),(2340,59060873),(2341,27017947271),(2342,29039088281),(2343,7083486392946823),(2344,2180469704806582484028),(2345,3807595047698377874),(2346,48055961),(2347,32400825992),(2348,8354663845941896),(2349,12252776573075),(2350,8989227815886503),(2351,3396510735975717298221),(2353,48846501),(2354,4186954599242474631),(2355,7614420870303879),(2356,13838695608980),(2357,32805046932),(2358,13150430245527),(2359,1125679056909113042755242),(2360,605636534014242895994942),(2361,54345366),(2362,16520348738125),(2363,11689812225725485),(2364,2364575938502021897773),(2365,13414058937314847),(2366,16589365548207),(2367,8811377389573274),(2368,2364576152508449184298),(2369,6849983638754585133),(2372,8316176096614425),(2373,16317309627028),(2374,8987161402103450),(2375,4295567515578094222),(2376,8811240487490714),(2377,2179927578348851841556),(2378,4257884226819512373),(2379,64334021),(2380,2179892112852228790825),(2381,4403826936893200409),(2382,31466037963),(2383,32274486981),(2384,17549017314986),(2385,130785),(2386,2254760801819425822765),(2387,4006810749039628455),(2388,4439367835583327367),(2389,4619544387520626741),(2390,3429292678999256210),(2391,13971837233798),(2392,2051487103507484191878),(2393,23798297750),(2394,2365585028779260045365),(2395,8952248663047711),(2396,7296521207104658),(2397,31998186126),(2398,4185544952321740935),(2399,7516303142908893722),(2400,34140125819),(2401,2364575727395786742315),(2402,1182847719083229604377),(2403,241265155160072067690461730478666),(2404,5984762472143557677),(2405,8354461990884038),(2406,3811562971042307414575),(2407,54105771),(2408,4510861583625320090),(2409,2355930439969955477146),(2410,14871915500168),(2411,31865278661),(2412,34288006839),(2413,9023792384938672),(2414,1797563733255189152696380),(2415,48581257),(2416,2254760376095824175149),(2417,16524798939303),(2418,22591906950),(2419,593509172763878643117936790),(2420,5372203513187933706),(2421,13353360105097),(2422,67492529),(2423,7258439051155992),(2425,20426561567),(2426,15829951401615),(2427,1126048027642842841698471),(2429,32400837807),(2430,25550747299),(2431,3627344474259656839),(2432,8599651066922118),(2433,10351839844781577),(2434,16930540701334),(2435,9023789157421737),(2436,2198591943209176358542),(2437,188199),(2438,10281334062729737),(2439,11565285001752),(2440,33603810979),(2441,13764321906719),(2442,7048844647111214),(2443,26873217617),(2444,30078418457),(2445,310085840761510283015655958),(2446,7893273607699999),(2447,3876132708717081),(2448,28636689032),(2449,2356472137049864232598),(2450,6592073953781907),(2451,32400839343),(2452,16593398374030),(2453,185157),(2454,295181917400131539349050832014),(2455,23380216818244),(2456,6849983777411744316),(2457,12798481689133),(2458,6849983639568040508),(2459,6556808623185439),(2460,8670293209736358),(2461,16589363972232),(2462,3507191623459506514477),(2463,7259960398331407),(2464,10462707892760),(2465,34154332289),(2466,16592715213976),(2467,55405747),(2468,6849983777409644604),(2469,3507191623458835427893),(2470,32946903764),(2471,2272360834531140127894),(2472,1182847719701704894996),(2473,6849983638354029101),(2474,32946890917),(2475,34291180207),(2476,17556546614959),(2477,17479220362783),(2478,32943220915),(2479,27295046827),(2480,17481624502856),(2481,17483235115604),(2482,8953348178615866),(2483,42807862),(2484,16517135909430),(2485,16516062167598),(2486,8953351673004628),(2487,53304491),(2488,34288784025),(2489,2292234433945442889),(2490,123617),(2491,6732950629850758),(2492,16449637538987),(2493,4403828447784499754),(2494,31590016658),(2495,17626476174523),(2496,26751087758),(2497,2365585239885492578357),(2498,1182792796278001277466),(2499,33737497771),(2500,66936479),(2501,49888910),(2503,2143143165754999853604),(2504,13766353039497),(2505,10351221367918095),(2506,17625267663001),(2507,2787442124183280833038),(2508,28671616526916),(2509,14327268701671464),(2510,6489025786398395913),(2511,14503395373128266),(2512,32932195507),(2513,32931924617),(2514,15829952974473),(2515,7613663605246600),(2516,2364720687567690043964),(2517,4617889892538796553),(2518,4618172194856397349),(2519,4620181697868947631),(2521,5263726725977360900),(2522,10281059184822788),(2523,20081801185813),(2524,17005032066697),(2525,4439755275991592073),(2526,2273100658110023945879),(2527,5840507096467247620),(2528,16034633436815),(2529,34426707134),(2530,6489730302249061416),(2531,66975421),(2532,25549422234),(2533,17624997415608),(2534,2365441265849369393197),(2535,49901215),(2536,59089049),(2537,66962073),(2538,8988608281543842),(2539,15832234676391),(2540,34426678943),(2541,1182883748497923013679),(2542,13414054901096525),(2543,16035440316038),(2544,4440072554623889575),(2545,8668436978558105),(2546,3811562971044052508237),(2547,16036516155014),(2548,8988607604163746),(2549,1163827537165161584734857),(2550,2253895970090906839603),(2551,9024755786931371),(2552,17625267679337),(2553,4313267320895411866),(2554,6556823548624430),(2555,16378903742094),(2556,537785035316401783739585158),(2557,4439367835569164935),(2558,40700958),(2559,17620688266905),(2560,2365785408875379393698),(2561,1921997983236976035849),(2562,1921997983236976038409),(2563,15970888682632),(2564,7613180688282248),(2565,24736245907),(2566,26086556825),(2567,16933231366806),(2568,4620358036213313748),(2569,26082624665),(2571,14320680915592),(2572,34426680991),(2573,620133976667985514593862808),(2574,34426682555),(2575,3876132708717076),(2576,29032788628),(2577,4602273200096232601),(2578,17472093995572),(2579,34125169204),(2580,44380822),(2581,41759284),(2582,52529817),(2583,26080788114),(2584,22348889886760),(2585,9023997992063653),(2586,9023998002292370),(2587,17624996098247),(2588,8636489277220029),(2589,2021313870263504390),(2590,8424894209543814),(2591,20217633197577),(2592,12673878489068041),(2593,1838984329988414986),(2594,16655798594739),(2595,2021311739147850244),(2596,17625265853656),(2597,4439367421650088597),(2598,8985165178949784),(2599,8422215225266343),(2600,29583308952),(2601,34426707155),(2602,4620672901190340775),(2603,1737170469836129591343),(2604,28671616526868),(2605,11971292036370964),(2606,4620674900905524386),(2607,620129235836674767940313250),(2608,17624593182904),(2609,17624998965401),(2610,7825802248416918),(2612,3516415065864699682381),(2613,64072340),(2614,17624589233833),(2615,8809449882723462),(2616,26334344288841),(2617,1182883607760434654767),(2618,17624594489513),(2619,3811562971044455161421),(2620,2180036724131590336565),(2621,1736990112672209195556),(2622,4041353954829570606),(2623,9024135441240229),(2624,32939009701),(2625,15829280312975),(2626,1700276763011386989097),(2627,17281662946454),(2631,34288787103),(2632,6886012572810378299)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35007,get4 s35007 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35007 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53d94863338cc2540934a37697c90a3cb0a5bd836221883f21668cae13080165e48a760a397ca376a3fa85993d24f88cc24fa428f2c296f60d8804221883f216684c2029829a0a38b662eb934a9da9012409916a1594b0b21883f21668cae13080a6005979229da3ba8ed8bce5f283662c2a1664f74b0b5ed94f65218cc22fe9501166c4c2005979219b89d226e859a8ee8bce3b4459b32b8a762748f5e5bd836253143f30a680165e4832a0e483965bd97ca0108b662eba76a409916a16683f25f6459b00597920e597ca0ca829a0e496f6010a76a409916a4048bae2d9886213080a60a3934a159cbae32b8a7625789622748b0a3db8cb655f92925018cb22c4878a693956a166856655b4cb732b89d229d8f6e257896232d8cc24b994322c4878a69395ee1669616159c5665ea4b0b2eb95925a18cc25aa8bf6378881e5f1486332b8a72273885621897da13080165e48b0a5f283662eb929e4d98cba4fc839251b53f30d9934b2d9829a4d25367130957d4a7cb0a5f28bae0d98b660a680165e48cd232f929e0e4934b5bd8042903a7694a7c36602997b653b8bfb3739d125184b0b13080165e48bce0e58dda8ee96f60d8947a4fc486313080165e488622c28bce0e5a3ba5bd836251b8cd252c4b0b3dc866e27489ba3b448633dc8cae005979219b8a7227389d226e88ea3eb8ed1215c8ea04c88d9130c0a65ed80165e484be5ef8a7a29d86fe27584c209e971e2738a7213188ea5f489d292e895e258885616682fe09793de50c94460d98f3632e97ca5f68dda50f48575ef866e27489d65ea865e1a885fe577449704e88610afc7fe20687ca5f0420701680a1029c2465ca81d6091866e08180165e482be5bd82465ca829a255938212583924d283665f288565f0896a02997d5125c29a00597920af96f65e883564d283a20bd9a565f3843a4d942bf091972a0a6866e25589d626e80920d881da08293820af97d69db896a40897c23f382f625592061ff80a90bdc66e27489ba3b342bf0a682465ca81da0d8804a005979269597ce98690223f382be5c7805a02642bf0a8895a258807e00e429b17185d240b97b5029cb8291f401719b82e20bd801617185a2774929e5ed86be5ea4017255849600586025ea895e17e9db1005c2be02997c201490223f39012815951e0cc80165bd805e0ba8b0a5c7846a5e8813e0a64b0b5bd97c2049829b028880e5f1401704d97a2005846a79040170bb82ea2c28016018829a5c797aa0aa9d8d029d02645a90223f383322558bfa5f19e4a5f2885648196f61ff804201781de0294bfb25588465f287ca2ec87fe2fe5e4b255a4225f38bb23588bf140bc2465ca42bf0cc89560af8b562dda47e5f542f725582f6125cb7a2db97c290897cd0bdc2f640b9016274866e27582e21999dd20cc89560afe7660af805201297c25caa42274482465ed42f7274866e27582e21999dd25ef86060cc8956125a0564049e4a65082f65f28afa9d9805201097c221596f5792c3322558002017a7669da96f62de97ca21597c1774c5a29a397a9125d7be181833277482ee8e484965bd9e43047971d774d7be18189d219b89d60b886660cc8b0a77497aa0a6a0ae00582ea1d08a7a275826e5065dd3274866e27582e2199a68d76cc9621645d8f25689629755d1f744977610c973d744c44210a97cd736c9ba9485cbb0cd9cad72dc24600e824205950e322190e172bcbb68e19bd79858cd96f2c3f60265b6b229a38640e8fe203a5b1727fa179695cb8e91f570f255a4fd46ac5ce1af873d190c9fa5c3463f18f8642a434f5b2798f5a23645cf46a85ce76c9a761759b15681d6561ee96913fdcff67929e553fde7da3fd45cf46a9db217185ce6a152171ff93f91b9ce6a39887a11b8c6e61b8512b0e49215438cb6a20390e244a891924bc92e84659df20699a11f0c81a1f059a727ba7794afc7de4af4273014827102bca9e02b58f739ea7dd2dacb6a9df48272a588254a7c9624a743fb10983f962cc36283057eb2a59bd5519c4f2a27533718aa8894ccc39e8ff532f139a6f1492c1c2492532b63d8191347cd1e06448d329c88d14c7e44e06453171368faa2caa3694c4e7ee9964abf2afa6354bac9428cb52cf1daa4dd4afc9fa83352a339ea6454a7c9d6929529b2a7a1f14a2cf7a9985253033a2c9493c0b6669524b030a5fd48fdcda392523b0c486653bdcef686942c32ac91ad09ccb7a09c82c1485c07279051df7eb9c8e0da99c1446e4228af93f9442c4f676343fb11780da0fe50e71b381624774fef16e85c27264feb3fa8fee6ef83467184fef0ce832e7874feb7449cb60d79b653d1cfea3d1a71e0cf834e6f04feb3fa9cae0d5836672e4feb6d79b560dc9b693d1c32e0ce9dd13cecad22a289d609b4aab3168761290cb3a2c68e4928edc8e6d185ba7a249a32db9fbd22dc8b6747847a68148b711b846a69548b36d59bca12799dd22ac4ea34a452f14b8fee0bb45f7279a80d0bed0e627b9465) (ReplayFast.packedGroup 6 0x4c6d31a74b550f6ab9a9e10e9a6551ac4268389b4539dc87e4a64d133448e769ac53db3988f6114cd3da14c9469540ca222ba54f71f38999524ca2e8524f4b23688de32b80de7fc8f49521cef21c1547b16885aa72653f39fa93f21cd874e50853f399b94194faca2a3988f8684a53d31a690414d9cf6e36d8f610fdc09a0fda39d4d2e47e3b0532f9b59585386c2a64cb8e194b9ca1627c529f0178292207803e0ff4ce7109845e33983f9403cf8240352934878005428ceea3bb90a28ab502f70685a66fd500f244a7ba8914b132c498ed3ebca163eb8e463b047231c88f1920bc82e45d4faf2e18b822634fa32d68c422fca3f23354f1724c900d0b3c0622ec846a0b34bc72b3a4aa90e8bc52c4cb1273c4ccf654820132dde6a1689c3932cc4821249cf931ccb968ac4c232e58b8e1734bc73ba8eee29d8ace06b869228c948a3089e0a3cb8bc683e4b77647835277c4b130da9b61256c93288846a31388409180cdee3e545ff136840914cd4861d593d1013c46e013452f11e85310afc346166429b257895a551428f2eb8b5e0dca075082c95e2569535076c3868ee404f2ed82ed005c0165cf804e8fd80165cf804e18389d226ea0860ec8ecd013c0165cf81da5eb8baa5f28b125e896f60dd80165cf828e07697ae0afa0868388246182860e80783825f3972a2d597d65f09792359804e2eca6562fd41db5bd80165cf89d626e866e32c972a08281da14b97ca0a682be183937a17697d514bc016835973d0a3d7b629e8a7625789620a386fe1c0859217e864e18a97922c497a25eb833e005973e0a7a0e25f3843e17fa3f676397ca5c78d662ec846a14b45ff5eb895625896f60bd818e5ca81da17293750bdc9d626e820d0a3d7b6257896227489d616597aa0bd97be1a8828e18097ae197859e17f95ad180d6f6005973e2ea97ca0a682be58342f7257896216586025ea97b6005973e27489d60a396f62dd97ae198859e0bd8bfb0e2a0b12ddc0165cfa0e25f385fa2c497a22ea863a5f297920dd8d662d682be0178bb27d79941180c95e25885965ea97b6255860216785b22dd97ae31c9729180c95e25885965ea828e005973e5ed86025eb82f62eac3b682c46030a396f6005973e2c497a20db860282c8bf9180d7b62c497a20a380165cfa0e25f3843e0bd838a5e486022ea42f75bd8b125e880165cfa0e25f3843e5f282be545829b25589ce26ea19621b428f2c497a25ed80165cfa0e25f3843e0a7a3f676397ca5c78d6632d828e5eb83720a683865e48bb211a860214b429b005973e47882f50a3d7ce5ed80165cf89560eca7460a382d65f5972a5f08f160a64cb7005973e1678b760ec97ad32cc95625889d626e820e0634c731a5818d2fed7ca02480165cf89ce26e82d65f0886e20694912eac59e5434b77005973e16d91e25f54b13005973e18380165cf89d226e8b120e983ae3b34b13005a0865cf4ae72e78ecd218cdca325459b2eca725159cb660ce8bb22fd44c33528bf50fcc46e98142bf25582bd0a3c95625880a707c818d005c0060a380165eb80a63ad97ca16688625f197ce35885660fc9d125ed84c20da81365bd44c32dd84c1218c13e02944c390384c1166c0a6976828d159cbb22eb97925f4838e36da5c5130e76e40b428f0fc80a65f68566130828e5f38f0604f97c635a8ade5ba44c338789ba27497da3b0a00a3718c165f38f0636b930631c428f0a3859a13097b65f680a629e89d227589ba8ca856a5f4886205081325bd971e09a8ae65ef8b0b3cda3c52b9c3f22dd80a600597ae25793363b597aa5e485be0cd8fa1218d7d202980165eb83f238789ba27497da1598ec20f08a7227397c62368d5259f88a65c78fae04a97925bd8336215cade52e459b0fc80165eb8a762748f623d780a61338e1e26e859a15483c23b0459b02983f229d89d23d78e1e26e8dae3b0456729689ba82244c300183f238780a674484c21668566328459b16697d9130d7da0019d12255a4225f0828e29d80a62748f5e43284c25f2459b27489ba9a18dc63b0456729689ba3738ae50fcd7d669583f1130c13e04881365f1971e5bd8d760daa88d0fcd7d600180165eb9d125ed8eaa029824691f8b9a04d97c25f2972a27389d626e96f6080886e074881a4e440a75e880a65f59a565f3843a00140a75e8800610e97ce02983f217a902d0fcc95690897c202982465ca896a571429b25a95d9029c29a5ed401702997b600597a20a6c436001428f255805290897c1005c0165e4828e5f48bda0a8866e257895a27489ba0a68c4e2d48b7e83d429b02997b674480050a3c0165e4829a0a38faea4197ca2ea836604c97c6352812a4d2428f0a6828e32b84c2005979229c89ce5c788ea0fc97ca2f3a3ba5bd836299f43f32738a7232b88ea5c7829a0a384c20d9a67d0a6c29a00597920ca83920e596f65f280422eba76a4d290223528fce5f181325c7805a8e0428f2738a7232b885621884c20fc859a2c296f60d8828e)) (q (ReplayFast.packedGroup 6 0x90353cf0d09b7548ed6fe88b4e7f39f92394f0c2b2149844d4efd3c24f38c8a4ef53c33208c864f05e6370b85a279864ff93fa5033208c8659b64ff5a98c8a59a5ddb56f87ba56e504759487ba59a465b3959dda4118659188c5c217686218cbca5e23855e35788cbe32e957d578d67e334958946de6ca5854a3f489909a46d47471d1875257849032408a0a3958a3d7f8c7468cb5e4b23e9e4928fccba1f78a3d269c9a67f891fd93ee3f665e64f75738e325a3532b06481065f09329937cc4a0178bb612182f29858cd5933c7ca7dc4f9b1278f9991bcf8691b645b29ca45991ddb0a91d61eb153a1e9438c04643847c32d887c15e6cd4a5e664c3296a8a1669c9d6669623b0d4a7391a8c6a288e47073bc87052dac0462da64a701fa6ed234ca6a234488f2a7888d91ecb2e9f0586361998613e6c0623e640bf1ea80bd91bdb0aa0049ab3e189a9916ca5e9f9644f036a8858dbcb668db579b1249799691c092691641b207a809903c9fe9625caf38d8871428c8a61279cad333e01a33348c723189f1333c1a633348eb1eb87b223a4d0b4288d09665d9968ee63ff80982122d463f303399198f1c19224d9b098edca163918c163b062e330aa2e18e4c4de34b634b33fa3618d1cbd627c632f334a8e28d362ff237819184acc7e84a5fe34069fe18bcccbaa0f62ab064a2a9452c7ba7c04abb2ae914908bc22e2a062e30328942a03606b242a0698b2c6c21b2865d8afc66291fa22d8ade22e19962b32ffa25a02a51fb30a91f98abdf06709833a73b629327289ee3b062731a383e189ac68e544626339aa7c5891c66288bc9f2888c01a9eb47831e0a79187ce0ea25d61eb30ca5b51aeca461ae60cf8338d9181fc7de23ca07d44fda1a44f9d311e3c78e14347071df82321c161d321a87f9869c6920648a323e18e622b38c2a3aa871e26a895e40780260689271858cb2e8584bc72f1a1ad85ed1be86b61772b3948a92aa43a1e1a8ba7fc616728a8ec1858cb3a34856f324096f184ccbd62f689f23ae866584ac912363611f31f8d89840ca7e86b60fb345a6b10a4d51e0a460f728b80ca96a56c7244890a5b160cf2fa9491830c51aa4260af24da4f9827cc860016083398a32a7436077395a8e53d2c21a3b9874a3d2605793d855d7fcc69239aa7297f4c42e78f4ae72e28ae523ac8ea0645f5f3988f6d7b5d6923e0968d262c74a0868ee61c48989524c0ca5245eb796786e1525cede395819e1d58f9e48892262c3909a3c68f269a5a26928fd49628fa175792ccba3b78aa631f887e9f2910247fa58d790c74aa4856f3282809682053231b686d69678a8933dccf69944e0765e9c3a0da9f252a0c9360418e0693989ea4c88a7e5f09e422a096f206f9e4a3418cfe1e5a11d4b0c0d60514e0704189365f092c23819e417a2d49e19d934d79fd3ae9a093a179ae6c65a25e5b53094c63de94b94b0ccfe7924e07041893679292c2051854e36b8db648689ca27b81be0698e054b0de4a0418936299a4e627289ea06f81a64c88a5e21e8a8284792f604d829e0a892c28a4869a30a8f4649852c332b92c24c35e5730b83d14b0c02a03587322c987ce2d082463298992a3a8f724b692d22808a96242a2f28879172395888e4b05e4b041893623891922a0a701790c10600e900a91ea275782c1922b2a1e9777c2b2650a3060d19dd369a85e66f35b7b28681f28105b5779f9b7a10a9b556dedb7a7095dc707ea7d551ed47a7969bf61759e8d76ec5ea7715db35c8974e17097815c9d7525c985c25e1553754d9b7d764c0ca28b8ada834a4cd51ed47a70685be7b555374c685a654d5d8f0d1859b11aa05a1665d430109d2f0178bb28985d13647842a6405d0b2d782cd72add7e11e9a0d727c046a2357c31ec97c1119e0de14e445b1199d0a1169ca9119c4561199d916dede7e1089bbd6d5dd721079ded48ce50248ca586780523348c84226f45b0b1eb87b22368191487d21e6c29b56108843e6e65b576f184326de5b0b487a22e1109d416bec9c2a1b5abf5d88d069b788dd6a7cdea10583d1190ca9e19059436d49b561089b615f6d7da728841e72c57db10d842a727505331290515f0c7ae4c88191013e05a0135573341819290654575f09572502874651557d72aea57d54dd50e54d97935e49a695f4c46a72857cf1079ddd5f2dd4a10e9dad5f1dba65e89bd14c8c936237531b4c893195f0d572509531b4c69bad5bde55a199815a840554755196f55efc90e1ee88915ede3f65ea57af0e1a085263c60e26357ab1838ec55e8c41e1099c8d5bdd6f66ed53234c89b821099c0d5e4d50e1099a815cfe526a3c502f9d6902e6a2572b7aa8a895c7d71e5ca9abe16e9db95cac5d21689ab95c7dbae8d19a695bdde0610b9d35577c5aa5d355370f9841e54d55db17a9abe1079aa556be70656b85d61769a8956bdb0a17a9c1955bdeb66be85ea6ff556b05b867e69c55475519c421079d89551c42689c55374c685d26a7951710b9ac9) (ReplayFast.packedGroup 6 0x2df8dc22118c9e8369f023169f3a2de9d8648c93d688a458f0d68c32518452f8199231015c05604d852d14fc64a27c452f015852e1639e027cc813a7c58d728fd9f2637e853e03382d62ef94e514fce027c08886638452f78080567cc985a6179c3a10e852e0ca83560d7832e7ab9f26740a30e01ca3ce9dc9f0218b864604e9f16221a77603581f2546452f7cc9e0270e843a2db80560c4813a5189f160338d7214b8dfa554890a556452f780a30e7c080521224057015852e14f858f0caa08514fe4460a7997a7cc853e04f886a1eaa196284992a843453f04f81227c59a3e016853d14bc05665e8312780852e0ca837682c9f2514bc52e83589a296d858d268df327c98b5a7808d6642f997a3809f029d4804674b9d021058dea5ae8c8a5b3453f3808fe67c080468d58b6914bde0265e9f328359f26359852e7c58dfa14f886a8658a122f8884f55688f6557452f7cc9f262d69e02359884e1ff812668fa35e3399d0276184167cea38e837852d213de027cc9f263598e029d4812668fa35e3399d02761841637a955114fce023f99f02221954d0fec05e0ff83f1015d97a01583f902ac1de02a43fb70e9e020d69f3210e89a2405906e14f901282a884e76183fa0499a3d213de0210e835a268901641b8b6e010848a14a8d4211491867ce453f7809f327c58d7214f405770e997a7cc985a617805610b9d86213832a38183360d89d027ab8bce12b933210286f60c6891b18b99a9213df3270e805610b9d8665e8c9221387fe10b9d868c29f3a2db804223b812268fa00601688a60288fbe3f4951e44c916a8e1891a0b29d023229f260e594f1324c84e8c29f3a0a99f3223b8d3e3f99b0a3249f021f387ca7f08b1a3798412535924e8434c933f99f3a7cc8d3e22194ca15396b9015c056213c13e7c542cb34da389015dc3a65e985e23b82ca7c080560ca8e060cd83627f0884e20e9d027ab90b22f399a63a5a105015cb6e65e804226890224098fce45a8c922c58b867c9881e358a23a2fda8820289d022eb9eae0159f3a452a879324d97a1f387fe028805a0489a3d0b2dc3a2db997a010985a617880e2218b6a09c90ea0ca8e060cd836246c90227409eae32482ca2f39f3a6698dae131a3fa0c7862e022a5ce47a50bb45aa38e7ce4fe7207880e7c99fc27c04e3f18b86992f2ce967994bbf2219f012dccb5a3f9458f0018ca293f9f310c4ccaa1638312413876e8488b720c59d0257d95860b994b92dcc312163a122a0c932a41396de15390ba2f2431316383125b74a4f0318696864a1cd0c4cb722ef831252ea8da2728a4d0c4ce6a1da822a15294264e892fa4bd9e0258295ca8279d020c4862e38f86fa66a8fae3b6968a903969d2efc22a1529426780845234c93ba0ca8c2e14e9f2641c919e3e98bfe1ff952e2f240672ef80660bc552f03e830268f82be74053bb57d93a252e867a4ee54274be92f63fea4fa56a53ff033a23230ca2952dccb724ff952ea36a26a285a152509560b7ab904258293a219f95c9582cffa56ac7ca50953ff001a5225724b7350e8b721e8a31a33f958659e80e268f93fe15c854e7409e021159762761553b33fa319515d4ba5a685225615417599968a1ee964d502e7fe891527f5a8875657d4b737ba943a2dca05298e96a12dcd7dea0e96a1163d6ea216858d1d1d51e2dc458f16382225ba904e1d1a71215281021e09ca65f081b200ea40a0a7927d1d1c58e1d196e934acd2a50550bb88ca1ea0338c328b9a10e90847471d181be9eca4e648695865a8961e59e8cd27ce88aa42e47471d1904e4c7940a2f292f64ff8942843a60d502d04e48689ca27a95862f295f6494940a52e54179c3a361502c31683953ff57d95868eca0e652e53cb9d49f254eec69a7ab4cb78ce96be24396d12f2d6664bd92fa593a10e1f28bc91d1c7967ba8cb61d19585452c32a0f083be0e9838e7c9997a70e9d022d99fbe8a3856532dd63a582873656a458f16396e92aed3ba4f293b5163e6ea16394562ae854a32d8aba50ea56e7ba9e0239a94564528c2e1a3a8da544953a2728a16a40a415452ce6a52e940a7ab90420db833e93c4cb739a9ff21a4868287397024789eae32d95c92aed14a50e458f615858e4ffa6ae3b68a7e82b961e08696665a7967a0018aa62ae91fe88d53ff50593fe58754275998bca593540b18ea09e74053ff63d90bb76195860fa8005163d0ba87fa6ae3ba858d42ed426505940a42e93fd93ec94276464f3740997a01c80d58e6cc2a250a5b637d91f64db609f0d1832e0d09f2693e9c39507cc16329527f48c927d452c79a8e69ee92f2d14a5a249ff05b89fe2f254174fc87927ba50bb63da4f1163d416509941e16390b9818caa69a457931d296255baccaa5b7cca25559f31558e6be818555755596ea82796dd555e50e5588c7e55554571e794567ba551731a8efd543d792543841e54563db8f6942d5f5cee65f59222790652352e82b28219c39943cc8232296d9942cede))) (q (q (ReplayFast.packedGroup 6 0xfc92926ec804a647833672c836a77c8362772858a0ca97e62f399a69e080066869de609d9df50fcc04a01580060fc88422ef832a4a4813a37c8af62ed832e2c189a22174bb770b8ce67094b070d78af310e9f19268c13a37ca3ce2f3a3ba135a30290b8f365aa43f3001929201282b617f83f20d6836e6fe858a0ca97f22f399a64c5a3026799c2e09dc276097942e322944117fc5fe631837670a45ff0d7835a65a458b13593310ade8f60d6832e63b404b01582b6012991e122ddf604e8df21629ded012c04a37c80562ef82b600188420fc811e1229c2e709858b2b78af6555448b015929210e89a27c2847a229853a41c906a3e991668e18b062178f368c084d6562405311ba37d012c2b6012813a65c404b0158bbe0ad812604e9896631996e11e843a3108b6e323848a3c180520129976658a02262843f3631843a65b42e32eb8bb673c42b702480564a482e200182b66c29fda0fc9dee6ec9df677e9df220780422db82ca4698fce74b80a2217805a17f9a190fcdfda6c28092210858a70b9c2a7098c422d68bae207a38e465951e45983f221785fe679847a2298cd917fc2a64c585fe8da918a01f83e208d8c6a18b863a1be458b024804210e9f0a7c6881e2d9a38e74b91a62178fce0818af226842b70ad9bb277d9dfa77c80422db8126686805a162919a46990163f3a76a028809a1ff881a0749dea6b09fd61f2897e77f818616fa86a76f458b2eb82ca9e287fe206858a77f42b70018dea2ef88420ada4fe70b4af34c5a27246242b7001843a7c68b662eb812668c847a1639ef614e9072467a38e0ad87fe7f59f2d163c81a163458b7f59de90b8c0564a482e237c8af200197f23359dee77d97e277e8d3e31090a2686858a1bd8aae339cade5554cd70158af20018bbe2468841327c7fe2039fc27bd4c932219de92bcc0560b88df24a480062178af202481452bcd18a17fa05201f84da1dba6862bc8119210df2a10e9c310b8c84201780564a480065fc82e26ec9df65f89dfa0108d3a3108bb60499a1a8e1849e72e903a40f889e3f390d29678cd63cd9de602681d26b0823a09286e25ca458b2ed8452138a39e162a3012f8cbb66f5a39d22dc2a68099ea90b8cbbe04982e22f89a3222d9f2a816a3852f8c00610e9c32246c3f211ba059210c05621080062468c9277d9dfa34e8be25394c930158bbe246800621788425398ce670b8be332294fd246c056001885e21192920e781262469bb23279a19246cbbe2f89c2270c99e66fe80462464be30018be2268485f2179b612efcd6e3559f29210d2920a980062109bb270b9c326d88c2e4c599e611e8bbe135a3028f1825e81793dd2efcbce8fe831e51d8026322926d246c05a2ef484301580065fc8d324a4885e30b93162688ce677d891a135a30277e8f360a988425318b1a44e801d246d7e28fe840a3249dca1bd93322464ce700192924c589a22f397f22f899a633984d68c082763f2c25e4f74ce745fa3fa4cc840a18b8801327ddf67728c930168042077809a3f08fca4058e3a9868282168825e76fa1427794be30168042001843a7a89f2a2efc47a1efc7be14e49a3686843a68c485f72c843a73d484377e9de63cd926634294c51efd0723f1a381166c1de687435701680e9000d196466951e43782f200087bd0c4cb7e0a987d601ca3ce0c4868608d93110c4c3a29e042cf0d182cd09ce86269440570c480560d5813609c44c335f85990d5e0e2780827270e813a7c5811e68f84c21ff80ce0d590ca7c98d7e0d78be248c94610d5c0ce0479a3e7c59c3a7809f3a8018d5a22983567c98df60d794ed0d5db0a02e9c3a780985a617884221789a20d5832e7ab9d029dca7ce0a881b627c44c309c811e68f813a7c59c3a78093fa7c08bbe4329f2635f835e2028be2761923211784c12f8c7d610584528db9d012efcbbe37d8ca12efdb0a70e9e02268832a0d5832e7ab9d020a880728f3803a035a01618b81f292d49a37c59e027ce8d5a0479a3e0039e02761923288144c384ba21109ce0e209c997a70e80422689f162ef9f26381881e2d9812268f805a0288fc23f490de45a8be27c08b9215a9f3a2eb84c12f8c81e7f78bfd2efd25e09c49a309c8dd2328484f732a2ed09ce0e209c464b3138df5163c0462d8852f081a25a8e34273780997a616985e70e80420d6864a7c5852e7c98d7e2078b6674b9d020a8827221a87aa9088b9244682c227a87e61fa8e36805a10a98090aa0598e0e2d4427314b9f2665e9c3a010864a7c5881e780835a2d98d7e74b9d024fe9f02268827268f8ce248c452f1929c3a780997a2df8bbe14b8b7e7c5858e327a0da3159f3a54f8d5a2134bbf2df864a70e997a7f09f0214b82732de9f163f99e020d6804209c8912122464b65e9e0270e835a010812668f864a7c98b662688b924fe87fe250820683690ba3f449a370e8b6665e805a780835a0109f029d482068fb8fbe3f49232547916a0afa38e74084167ce464b70e9e02) (ReplayFast.packedGroup 6 0x30d8c267f080063d9a30a46c955a41b8ade203964d51cd2f63e093053d9c2ba015a6866c28f6651c4bb72ed813e0124d7707b8e8a83f4bb701285422ed4d6b35a9f0a3579f0535acd6a35d9f1951cd2fe85e4f673d99f0e34e9f093d9cd5235a9f292edc04a01582ba3d99472001919a46c81365568ade9a18bb6921833653a94be23e94e13d9e30a12ca6863d9913a7aa54730ae8056012800646691b204d955a2b7947241b9fc243a8b1235d94bd51cc80e5ad94d222194fd509e78679653bb856a82d09cc81a09c526f70c842e75f523f124947141bd23e7bd4d6f35b9ef2207996135bc80a20399690aec2ba41b8d6e0e9902135be0860ae436746690ea4ee93d60d98d6d0aec05641b82ba49b53e768b833a67942bb15382b94eecb5a2d99c2d43ad4267c6436746693d6692952e1208b66641881e75042bb8c28dba43a8d0233f93ba442a3be0ae836651b800646c93d62b793e50d9d3ba43a8d0233c831e009a3be39e912a36b83665198f622988a8653c55ab0978ade50e54f339e8ace52294f275453bb04d90ea340a30a36b8dba2c4946e048800646c919a4f58ade12094fa5388c8a75e50eb8c28dae36e8c8e79695aa44a84c62f6a3be0d9858a0c78e6a191946618b808a1bca80e43a8ec228593ba00150eb3ab9fd643aa4a28f2a22d56ade5a36b955f04d8b11556d8c665b842e64155535539bda1699a75553c5a21749ad954bdb866d8848267951b346c9f090d9c36670a98c60de9bf90d9d52e0d8836665a552f7a7836a653551b7c79d761249a2d53fc33670b546375a9c1e10b9ee549bd26e41ba446518531728c86992c4d3162c454f32558a160528ed1532e4120c654773d7a6fe9c3526f015906e49b946304f8de5466d19a73d542770a842e75d53bb1f293b94c5d3160ce835263153d74cc9a314eecc8e4ee90ba7bd53bb42e923d4ccd9e610b9a0d4c9d90665c8492625531770a996a0cd9cf14b9c9564b94f6ba298ace90b8f6a271a54d49bc0061528dde048926e4c59f2a7c29d7a68c8ade12495854c5db0a46c8ade30a9fc248f888632393269ea526f04881361528dde6c282a6104a6de102917e2c688e208a8c2a9ea9fc2323926e7bd9f2a7c29a3265b880e2b788a65af526f9b788e2001926e32288867be9a262b7929322996e549be6de0a99b0a60d970e46b9eee30aa7aa499d0ba3234cb332c9cfa72884926804cb34998cb21219a35499dd7e1279a0d48fdc2210b9d6d46cdd7210b9c25466db6210b9ca1459c81a8db506f32a804936ad3a63dd93a9115d91e7279a19012c4560128b6e77d4c9359a966e3e096652dbe4fe001404b324805601284562dba08636a8b6d408c60e5444dab0ca8dfa77c8d3287a813a0498e026479a1a7279de9324c45601280564088b6f2db91b29a14b6f4a4906e1379cb213a9a1a018845277d9bb22db8d3236a8c9277c4dab8c1a875324cd0236a8c2a77b8c8e7f08c91452c3366474d6f018a8752f4c13a0f54b073908419293ca4e0cb834670a4a4f6d8835e73c45232cb8bd2a084457459a5464598a4e01280561488d1646c845639891e20b5a0b24a0914a3b08a2a252967e5a3966a8769651148c456515a6d614894be1468005148cf8214894c1115e54646680061158d162c18d6e360914a7c28c362524b072c191b1115c456147932d115d58a93f9d7a115845e0fa9cf668c9622814857146cd292466cc66461a28a007518b75c845673b5167293805632aa685452cd6e35e9f19434ca2a434503f5a18f7a5a04a4f0128a4e4528dfa30ba0b240f514b36aa5b640fa08640f8d024618daa33f8e6232ba6e2049860a183a3b63b18382409957e55e9576560a63e4dc503f340906d293c04a015903e29391334088df943ad84660c888660b4a4f015804a40f8cae43a8d06216894204e8c8e380a086001885a293860e4a09e6a79f8cd61ee9132074996144cc7baa0f9ef6322968143ac04a015903e24d90ea7f28d2d43acb1618250d3478a00942cd00a486503f4a48c6641b8d0633e819296790b22bd8dfa3238c1630a87ce001801e22d97f240f822a5c390bb5059e6a1eea6c142cd06e4a484de36a885a04e83d617f9e5941bd1864a4427b402827940fdc2210e9ef5409d0266838456680502711797d13e8c81a0814ce73198bda8e449a31a3a169012c05601289a24098caa77d9dfa34ea68686b930233991e277f8f065a94ce73ba8eee3bc8f320a7832a3cb9df22eb8fa21148ce60ec83826479cb2937a70e74c50270128dea408cc2e82c501339a86993f9e13e0794f3786b8ce73988eea3b48ec6285a6a9336c78690b4cd79b0964d323d66e59c8f7a5994bcb86ba6852efcec686b8e623ba923d268c04a01589a237a8bbe2c1c006183a01e5a9a4fe7cb928293d49a38358049217cc4242848430dd834273c458b5e5958d122c48a65a836e7a7448b0dd837265344632f38ebe2f243f372a84621179a3509ddd761189f1d012c04a0fc848a015404b)) (q (ReplayFast.packedGroup 6 0x4418b0e96e4bdf05d98a616e90f92c2cc7e81849e738ca0b9259e48e0629275234c77a52142fb0888ef21df82fa3ce88d29c548db2a78965215c2465e945732a8a1f113bcaae42789ca2ba448b2ab9ce22ba431323988e22708a5e2ba42b727aa22109dc05a4144057015804b01281220c4404b2c282b60c48572442807e13b94a201285fe2798d39012c2b60c48572442807e13b94a28ec804a3da863a3cd404b215804a0ad8312338857201f84ee5288faa442858a79690d21228cd6929990a0b58276431485715c82b60c4807e13b94a24428d3a9a1848a9298f6913bc2b60c48572442804a13ba2fa2158cda509a68617f8c2a3358dc20429ffa323918a79f8096659485701285728be82b60c484ee01f82a297aa3e22c58b3217f8d0a79642770dd827515cc31204782b60c4885630b88da1a3857227948db2158c2e23683e12f3cd6e54b4b0b0478311215c8560ad831201f804a2c2868e0c98b162f794f12c2e686398804a41b9d0d215c2b60c484ee13da786215a686279c12637d4857040810a0bf84ee13d8c3630b812636095fa5a696aa50f96c21d59edd191cb1641d453f191853d115cb9632943130c48cb20128da20ad88561158b0a3daa31a86b8a863148bce18e89e52f3c3161e480869594b0b0c48cb20128da22158136115925e1f5a2fa1629e5a4098b09115c3121528c120ad431301288568be8cb242e83121f583f21158df604e85fe51b445721583120ad8cb20128dc22f391490c4c45242e8cb25f08d3201288568be82b60a88312879a7aa1a18df6250813a4fe85fe115431342e8cb201288568be831237d813a17f9e59115c456001431342e8cb25f0804a21582b60a88c2a4c9830e4f5831214280d618ea8194c9cdc28f3814542eccb201288560ad8bda36790ba452e3ba05150bb0ad8cb2340804a3658c4e215a2fa79685fe01ca3e60798e6aa2450772ca8ca5409d51a0da93252c2dc3267984926e14a4f01c8a329fc485745282b60a8804a32c8d325f088564f9839e37d89424fe8b0a1f586860c084d6879a1223238a4e84390b92c2c0060e683820e7832a0fc845765184564094a4f7be9a262c29ed9115ca4e45a907614e84554f9c85632c82b64f983a251c53e7012a4b232c804a4f5cdc2051518b4f9890a23d9645409dc224f59de9293cb622ff8bf22068bae65c485732c82b60128d9e2158a4d1f0c0461f04a4f0128c4e279d06e32948570e68145210c9c2279a3290add4e20ad8cb2340804a3658da255088428be87d60478a4e409946d210d54253882b632c8d020128d9e3658da221087d651b8856462554353882b632c8d020128d9e3688d321f5954204780ce40988da0019b562b795a6a3e9599550cd963689541582d57a98a9585568d6c25b296da23c96e1462d18a77b555f398a165407c15e407527f49f9439550e0e20f5552f7c199662069eed32dd6b232d54ff3138ff1538e686538811e012a0e201282b63688d9621083d679654e3012a0e201282b63678d963688a4e34c8c4e3238ca62e48b8e47d928242e9dea73a94e27bc54eb3de9305538da267429efd4f5c41e75b4b771eb87b28bf42b72dd804a0ad8e629bf86852dde6860ad804a2dd913f2e5a0652ddd13e2dd804a0ad8c5a5388ca52ddcb7644f8a4e796513f01282b63d6cc5a152841131ccc2e8be4b770ad800e01248db8388049210cb7672c8b7621098ed1fbc8da3d687ee55042b7012a0e201282b64f594ea44f811e0f583ce31c8e9653cdd0e9a154eb30b8bd237d54e331c8b7e51cc13a37d53e759388f259e4d834f98d523609df94f9ddee3559f0d4f5c2b6452c04a1538ca141bcb8e9e54cb332880490add06e34e8cb241b913e04782b544fd026141932d41bccb241b913e8f1946e79690268d881263ba8df6498871d44fd06e32c804a0ad8a4e3709b0a44f811e409513f162928e9ea506f32c850641ba3c60498df679692629ea4a4f2939cb28c19df141bccb20ad811e14142b741b82b672c4cb30488cb2452932e51b804a3748dc644fa2ae4f588a64f99a014f5c04a3718dd28ab858a2b795a284088e1452c54a34e955e15288ea0128b7e35aa6863268b2a85e513f73e9f1e0ce9c31357cd5e8fe43f30fc913d122c48a77c9dca0de991d17fc5fe6ec991e0da9df1431ddea2069df1357cbce528808a357406f01b8075409d026a2b4b772dd83460d0996941bc2b64529bb13d9cb9e3b14f63398a1ae1338f6135ad4724bf4d3b34e94bd357c0864314d479b495f534ed4ba3e094c12f2c4c612fa7850aedf1a34e9f1d012c2ba012a08691183a65ea43933518d5e7ca43679108e490aec04a04f80560ae83660128f66154832a0e5838e0e493ba35a8ec67f581220018bca4f5906e43a9c9e5564f6701582ba0d9804a304c4c612fa7869a14bb77559ea210b9bf90d9c04a04f804a0ae8bb6154832a0158c1235a812204d80060d98bcb8c2917e2f243670d991b1304c04a0ae8bb615480560f18c12) (ReplayFast.packedGroup 6 0x78b8d3e78c544b5128d623529e35512d44a78856bb7e28d5a35c9fa55adcd4e35f9f95541da46667950605d56b310c99d9195c1ae665865558ec82e142498f807898d580cc8291c4ef70c69cdd195c1ae5bd8655361c8fa4f98cba4738d85390ce423bd482f042a2a9167cbee517891620b458f6b5858e172859e69b46ff08a86fd269ce3205b9b15262c98a269900d53ed4fa3fe472331f87228bb5563558840d578cd6277c40c30309929576ce32a2d55a73b191e23d1420f27089ea08355a32a58a9259854fb06295a14fbd3ee53e827e4d755a3925a0154f3cf6a7c9534b56995a29d593cd399c31a8fea54e2c58e664d255a756898de0cb98fd568d93a9d59bd10c5c31a0c58b2e855554f8688e32a2c922128fc19e28f970539cc57e39c55431648ff554bcc4e34650c7431831d546c90a8c854f3a0f97ba81f54eb147946d538ceb646054c73a3a0ed51cce923ad89f205398e66fa9b5a0d498bd512cd36789422f30aa5b506cc22e06c8a8108bc10608b54273de9601506d4ea4c353ff146a72d4f9c8faa3b4cdf34c8cdd118c39e11853d715393fd444c9d24444b772dda139054c21e054497323c8971171ccb6568458f171954d0c2c37616342cb2d682c9070c1c20c253bb29aa459397c6928984b073978b054c9c9e2669504b08490494c4c13a0478b7642c529f301a1a5386cc663865277399a13123ac8ea4c451db0d49d2d452e452764511326e934943fc5d657650fb1279cb9434da56a1c50c7399a47942ecf76792509f5f6994141dc3524a74117045819287150533be9111409cf8284a4f9330d93b9012c04a7804f6b3dc80493cec8fe5974dab92ba0ae97d810a34180c62bb814e1414d8397da4ae1fc80d535bc732894456309f9445132c4ca13e8ded054c5620544d0b149a471309c51e149946d2c2c9f68ea4b030aa82a61c192c5299c956285a22d279ca163b047871e189e606449fb9239689279cd1633649731ee8a9e25c498b3dd8b09236c9fa236496f2a9896d084c21232a433b0ce98fd25cc7de476496f1ee89fa38ca0ea25b485721f88f291947871e18d091f1cdaa4eb46e758895ce26295f913bcaae13b46ab3208c8a51242132ab821213bc13a540448b09186810c1c21a5f542133e2a09a3e48306084866e3dc870a5aa96a621595ce5a384ee942943e12293a50c1e09a3dc8f8a3e48aae54088ee24c821219b87c61c28b022158306574969205b8c250c1c9e61aa8c7e25c816e0c195ba57086e647b46ab5a58ede1aa497325c95ba9429659279d67256fa50a59847c72ab950224c88ee826870a7fea64212281fe05a8c26001a4fe2998aa61f1897227994291f1d6961f195c525ccaa625c929a21d8a464828f25279d5ba2799659299d67229995bd2c0d3ae4ea93964e69e4a2c04c275ab969259596828bc966d1aad69659886aa59d4b034eb93aa4e593924e7a6e64e64a673b787c62a88b0250a89e752595e51f1d66257c8aa652594351aaccbaa348b09122ca2680b42133e28f923dc82124c096aa1aaa09a299965259f89e6588848a59a87c656249e73e482121aa8a6659fa09a59496aa1dba1225a995fa5628ede83c96691f1cee67f846ab3e4821250f8ca209196a65aa8f721c2800613b89661f193a63a88d6d13bd5ce5a3a4f62a8a50a15793a647f9ffa406970657e42132ab8f9213b82123ad9502347813e81782a20a7a2e61aa46e732e8f391aad182498421313b8f923a882461f18aae5408ca223b8f721c2800693f82121a4868e826813e0c18f6a14994c2523934e94294b5084cf922ab9502001a4fe13b8ea209187c63288eb63dc813e084a08630942133dc84ee3e482462ab9502328800693f872e3a887c624c88ee82683061aa86961b982121828b162c68d1a66e81d26cf43075ab95d65a596722799659084c4ee3e48eb62ab95023dc8ea209187c693f813e0f5a09a1f28ca22e986963da851e8b9893234782423a48a221aa86e608486c21e884f254381d266e421324c82128de94069ad9f51084c9322ab8ac60c18302809803a360896289089f20578211337d5e23374d8382689321fe46ab32e95c2597943257b86aa5a04c2736085263094f6b6b29e3a64c81d24ea937638c939d360cc2678b99320da9bc5309d3de530949e52d948e36094c51b9d3aa4dd93424e293961aacaa6525448b299810212290b204f86a913bc6e613b8f92288a02e2ab950243f80063288246817a4fe94492411b9cf921cb8a2200184ee1b08aae5408ca230986e62b9813e4c64ae72b98609309ca2200186c61b086be08a8aae04f8246782931a0a7860e182a086309a3120f789ee0c0816600e4d6f93fa51113bcd6e13b81269c54f3b4e69676570a50a5a04cb332ca3d65804ce333896ad3cdd4421d595fd360caa25254d6f3e48d6e826885535bcaae5408d6e0018ca293f9eb135bc00682687ca328a4fe7aea3da09781266884ce35e4944132ce3d232c474b1d2934132ce3a65064c13)))) (q (q (q (ReplayFast.packedGroup 6 0x2b88622d2829e2c982aa05a818a4bb8e4a27d8ff651e870a3e185724c3472763387262c0873205a818a4c3954e4bb470f1ad8a9a42d8f2249592121c9914605a818a44992ed1adce1e4bd461721892aa02b8b4a0a78b260aa89921ad414321892aa4c180ae4b881424bf89062b58d6a2d2829e2c982aa18586b71cf8e4a910950a1f3461705a8965167cb024c3414302b8a324c192aa2188b4a0a78b260aa81421c9816a06292ee3928e324498ff621d870a482928a4c38f8681b41434b880ae28ca6ce4aa88624958142167854e498459f067930619c859e86f941a4c38a3e152928d167c29e0a882aa2fa8dde30a92d228088fe7019e4e6059cd60cd861626d41439b380ae21892aa0a9829e0a892de49886723d18c2a4b488fe7738dc24c6800502be6ce4aa8696498859e050899a02b86b61528b351adc99a8c940af02b899a050859e1a5926219b93064aaa326152925692aa6ce0a782aa4a38a3e1d3930e3e1a34a79d8ef21e440af26681421a5926228ca6ce4aa88622c98f725068e6202b8c2a4faa32691f86b62cd8d7688046b70a782aa1ad80064b1872e1c34b374b892560a782a20aa802a4a3811a0b980e267599fe16e99c902bd2da218941a3988f7228c92d22cd92e281293064aa8b4a2c992ee3928e329f880ad2cdcb261f38862506899a05092aa2d2829e0aaa34a298a43e9e39aed266c862266941a3988f720508a324c192aa2d28b2606292ee3928ec24fa8bea409499b05a814228c93064aa886206292da2c992ee46b89f638c882644992d230091fa45c94824b841434aa8862050899305a8ad635a92fe4c192da244896706292ee20ce19e8039125050c8622b58d6a4bf8a324c192aa2d08b260508eb63aa92d638c92ee26692da32588468534143218930628c86961678ad635a814220c92fe4988b420a782a22c994924b8890654196be4b68c9621b8c7e46b896647748334bf85164988a9a4b4a4723208005050c8624bf859e1a5926228c93064aa8b362c9883203292d230e94f62458bee05092ee38c9f8d20cc8622b58d6a4bf859e1a58ea23aa80ca49892d22458bee0509f91167c69649888624c18a9a4aa8ad62d2829e0a88b2626492fe35a94e202481ee20c8e8a3aa8e4a51f92e61f680ca4b48a0216748330a8829e1a5926253881f22a688324bc92f738ca48e4bb52f31a592620a782a24b58eb6032918120cd2fe1a5926228c829e0a88b362c992d230e8a022458bee517918245d809207ca0be53d88324bb87ba4b649932648c2a3aa8bea28c88624c192aa4bc818a4bb902738c92d22c992da1f390254bcd2d24c192aa2188b2653d92ee1f48e324b6902702b890a1ee92e224d9f6d264c6964988a329b392aa2188b4a0a782a22c9918251f81f207ba3264959026264941a3988ec239292e64708b3600a87fa8d28a863bc872e3fe499321892aa9b382a20a78696498918207ca326495902607b8a324c18b4a2c991c24b48a024bc930e3988ec23928ab226452f32a68e56525875687b96cd409d3062a68f723e18ea24c3949631d90254b7c69679552d70a782aa95a52bb38c88254acc7328d3502740980054a5c41e6a2527b0ac9c8d496c27e21852471cb8f691e2ce7a0a882aa1e281be19a521f3bca621347c29e0aa8d1e6b548634bd8862288813e800486321892f53fbcfee7839a89409c2a60a782aa3e248630a9829e0848b4e2ab8a222d08b262ba88628224d1f0a782aa163c58e5544b4f48780052d1c2461cf4b3f2d082a60a78b26329921d2cccb168b74b2300ba29d213c02ea0947b37789d661099ed11ebc02ea0647ab0f7a0d60f34193213902500dc90a866402f34787ae0648aca1ea8b3e2d180362d38b322c8802e4c092fa4b792b290c87b2491a43a74a859283d92f24b5a406824882605a85ea170a1ba9729be11eccb322d38b463478b222cf87ae4c0a4324b792fa281a2ee45c8b0e30097ea4ac930a49ea16e1ec92f13e2d50e6df85c27d64d1f1eb819224c8d1e3e28af51ebc19224b925a1eb819297d931e4caa4364be525b4be96ea1eb819297d92964c7932a24d8aca1ea924690e9d2a1e892ba4b7a4062429f421d392595bae1fa4b556e7280a2e94b2c80a66147b30648aca1ea87b24a08e1e3c68eda3b8970e08a92c95b8c4426f450bf6ea9bce1709a69214c85242f9d4a10c9e3d5b7c25e91355333bc822a2b395321c0877a1bd56db2ac857652656d32ac915b285a041454c94299d4f4b183a4d51c8c9f62a48721292cee63958a49228c56e067821a09888a24544a4b067821a4568f4922ec1062dd411789b81169c546bb156867654890ae445907a18686b226b848622e8a4a1ae54e3538934942dc21a42d56cf2a6a4e15b2d04e84356b714596b65ae485342f842210f9dad20fc83e21489f1286e79a2869c8e10c9ba5286c42a1109dad264ca1a255947e46089f26de81f220f899114fc08a14f56c366d833674645971db85955afc14280d544b5129e1e) (ReplayFast.packedGroup 6 0x5d752635f8842a5d1525b739995e7b69ee21ba9ee5495c43274d5247495924678b5257108843e768524710c9d3d490cf6a7cc52370929dd5486df0a709843a77b4d839938d8115cc91215c51fb105839e37a51e73198a65477ce6a06d866500bc02e93451bf00b96d944dc02ea17512f00b96c944ac02e53e411300b8111333c02e33350b300ba4f91fbc02e1fb50af00ba2f522dc02e22d507b00b90b109ec02e09e503300ba179409c02e8ff500f00b91e5386c02e386500b00b9cb53ffc02e8a84fb700ba1813e6c02ea2f4f2f00ba8113c8c02e4024f0700ba84526ac02e26a4ecf00b9af539bc02e9ea4e5b00ba7d138bc02ea374c0b00b8c09389c02e4fd4d7700ba2a5357c02e95c4d4b00ba145347c02e84241b700b81b5331c02e3cb423700b8235326c02e84341bb00b81b931ec02e3ed4c3b00ba05d2dcc02e86c418300b81812b6c02e2b64b5300b93692d2c02e6544b4300b8cc515dc02e15d471f00b871d2cdc02e39b4b0300b91bd2bcc02e8054a8300ba025299c02e2d4403b00b803928fd1065ef464321f86421ee8c8a83149b70499219266c71a57349931b086be54d43331108992655833263e49930d8833673749672599c7610a9da1259c44210c9b95247c91e70a8af277c491f24784361109e2d247dc7610f9bc121dc42262d48635be9e651e2dc36722843e6f347837749bb11cdc2123e546737a2867219f93891c9c02e40c470f1c694c11c1cb8e9ae46bb1ae975660985be5fe46bb1ae95de5e046bb16885d660146b728c8ecd12fe26e1db85921c143eb0ca8f4697b83190d5c9be2778ec90adc54a5d6975604d813e04898c270199e20ada30a0d584127049c0e1bd8b1a43882c270043573748dce5009c0670699e22b78f720ada30a70488a623b80de152a6de238885a59e42b7001854e1529b820d59c1a12f84920fa84827049b5e36b8da28ef912a7029c0e63084320ad881e6fe82122b7962e8148cd512fc35670680de2b786b670488a612f46b76e08006153854a34c8dae3689c0a703843204d9bfa630821220786b60ad959912fc3567068ade6e08d3270484be3719c0a7fb91c644b891e1ff880a4fe9c0112fdc120d59b82036854e15288ee7038de63e681366d798c212f86b90d5db820368db61c39c1247188a612481363f88356630470f3768db6702979a70446bb5d68dc636ba3fa5289c0e70480864389c024818e6a29944bf04f9c060ad8dda371a24a1ae9c0d0adc13e04d886a0b5870e048813e04d9c0a5d5975a70199e228a887285282b605384be131a4826ff9c1209788a635294511c3c13e04d886a0b5975a5d5854a28a82b70ad88711aec6ba048a0b26789c161c38b861c98dda36b9c1a95d9c122b78f064a4472700b99e25d697560a88d5e12f84c606e9bfe95d9c120978d3e22994511c3c12282c99e204d98c270090e27048dae97146bb001812204d91e21ae98c25d5975a6788b821c39c024389c1236b84c6357470f04891e26788136630a02207f9a7207493be3768dae706a5767048ade22993c51aec13e21a8b9a1ae870e6e084ae1048b2a0c787eaa03470f04f886a2e686ba00184326fe812267898c280482461cb9a721a7a52e074827628493be704887215287ea8e546bb0df82d91addc0e6e09b5e70298c22dc99e11ace26e1afa0191aac02e008a81919dc02e8fa8c9a2d08c4e85e41431aa8141185e4463b143672ce8365169c6161699e521709ecd169c61617685a67a146176d09aea16a9b01167cbb25b74573504827e4df455b57e8c8632096050fbc5da7d642fb17585ea6c0428b58f96323209635078c1e216e85d28cf842e75341e35cf842e6a985a26a8419b3aa96f9054d76a5db8a89050d45a321944d02bd0d21d840336aa842e69f402b00ba836008c2aa0a988622b592aa4c18142495802250687062c08712491402321892aa02b9242050925600aa7fa00881e24068a064c180324b681524b1871240392fe2a0819a4b841530a982aa1db87064ad930e054a1a1078d30644d91fe85b92ee285949a2ac8256387870a4a2872e0be930d008c02a050a7fa495886202b924228193064aa816a00881b24b8819a45b94824b6419b54890ae406819a4ad8676054a1a24c38b02a478712156928e1ae861a12086b1066ce6a1e281be1e0876e4c3a60a4a3a5824ac40234c192fe066916e45d901a00892b639a878a06f87821db930e982a4e64a3a5821cca34e4b840233ff8a0600881e1066d2fe2818199008c1522818a9a0089212436819b8bb92d9054c732894928e1cd8752167402340690ae426908e066867648d828a868930e2c0a7123b887123c8855a054907a4a38f263898e2e18686b217b8e5a31e805e0fb8042008414302b925a49040af02b8a329b393064aa88622b581421a78712491870d050c61605088624b1857254e941915cd2aa4c186b618580ae28ca6ce2188a9a0a782aa1c9925615c8d1e40b870a3e1a0564c345734aa93061ad8616)) (q (ReplayFast.packedGroup 6 0x2a086fa414857e299523b02c8af22d082550aac2aa3838a652dccb72a1050af0ca9239401c0224a74ac32b090051fbc7ee42b4a4f0e68a4d5b2c7ba5b257ab1e8a17d5e9dd1262e579b005979a10884325fb579b5f8842661156fb5be99255e5c08e00e4bb72ed97966e08442757579710a843270355171bb95155e4d7865d1977610f975d5e1d78610d84425fb5787611843a5f8576f7478016611842e5d757535d49e215cfd76e5e1973e62e578710e843e631576f64c98d610d996d5d4c4426ef573f110991d5c2c43671456fb10d98c95bdc43671352b7182a0e24ad4c4b31280da97456eb01f80395b7de6a05b9e7d5b6c9c699c53bb37e93ba37a51e72f091e55b2c8f27dc56bf39a86b522fc8be31856bb3018a65027c1de02745d71b69ea9168d6ba17585a260256bb5e185aa5d456b760a85be5d6563f2d18ff558dc72e1b6823d58cd936614a815317cace317a1ad58be6868a2932d581d6063568d727ed56077e68d427e755df206a2b1537c6b264d54db1a586b54c5cec64c58ec1035c7fe0355353064870a53394da537a50a4d4475357f96ae0b98752741559b064821219f9e7d079c1e648055530ca8f4646081f21a6554f0e6814901dc0d68cc8075511c3d64609e59509d5fe50995f5502d43a3de944542fd0be5029aba16f9acd502c5ba76e5403502940154ee3a261955377209b3a17a9fb1548dba66ad85ea76d45974cda26e1658591439d8ea38390e64cd826d542c62e0c554fb6f49ad217a9e45538c192603978a16f988d526c90e593547b2d0a7f63cb545b3e0961d230caca2305453604978e16f9891513c6be1e6544b5129a7e71b85da701544b5129b2e1759afd512c5d217a9ec1507d16a81e5257495943d504cea23aba0814e2c63a1a64e7b39e86693fbcfee6fd938a7a3540b5029c461709bdd502c5ea16e9e71500dade69e85be6c8412f3fa812e46053ff7d99c4a17a9b254fdd38271b9be61709a7d4e0d3827a085ba6cb53c771c9fa217a9b314e2c5ea6bc538316f85ea6b84b372cda6b12ddc1022dd536b08494b94cfc2124df93824cf88fa4da538393a8906597537f5a6a4ea59a536b08496794cfc212599532b1b2a1354c7c54e2db52f70848c870509256321922512dc4b612ca7154bbdb7269885c26d652575a6827e4e9522797996651cdcdbe1cd46639a7866143dd0aa2e48ca5419c0ca28c892a1f894922198eb602f4fbb28585765264f9f04d87271c982013c9ce6280c4cc314186c21434bc71528936341a0ae37d8df2315941d0a6cf869b88e622b38a32008a1762f181ae1a4948a7fc8cea834829a502455f2a8855d064c1923c94c130919ad1213c2466d14193064910e50341931c2827e4dd95d20018a9a06495d6a128ede4bb95b24bd8f9d064c72e574800609f937615b81921dc8c11064ce62008a0d2571a83a80c8f8632b95ce0648526213948d064d5ce27d81925744c131cb8006574877a5598fba57392560018c82008a0d257189f61c2906633095c256fa2ee244917245e8c12475a0ce776506727d819306495bd3eec72e1de956656ca78e28c8f869b8a34a523a8aa57082e614680e26828122730456f398827e4dd8f723e08ade8a2a052a0ea6fe573956656c873232b8cfe9b8819e570948e03893fe419856e3eea2993cfc27e83493751e5c27e4dd8a9227d894e575825a2ad802224d8daa559879e19595b23958796a138f3d1e5ce5606792221e59225195ca321a486827fea49a05f865536ac54a92ba0ae02ca55e1a08da93dfcf7e241a2d243d5023408a085185d1e2185530b21f929a31d94f1059c16600e53034068ee6966a0a2559a48256c52fb27d8a064e044bf1df84bd4bdd2222c3a69232295bd4bcc77e398a0328578f8612fe25289f976212f52ef1a486a94b9c27e4dd52e357292df4dd827e5035257147956509ec27a4959e061089d89495c43e495427b7b99d6a1099de508cc01e08c827912fc10612f52db807a3f282152d751296b635996b94b1cc2e37b52b72e28ded4accdc63738ec5455cf6a61651432d8881a476510f091802244d86b21cb4f2708495c9292e75e8ae475f2b5875d1e5d1561f68a49043c2225c29fe689987960438b411d7d69a1d7899b5a68a2280088ee24c96aa59a967e21f96a63b7966a2a9800693fa4ee443920e2668f251b9c6e654949b74508af627289b512fe16212f52ab3da9d8544acf7244a52933dca8329a1512b814a685449ca8a42a88812d4c02283495ce5a9968e38c86e65a689f63dc966a20996522d4816a449a0f6300933e59f4b5357396a65a38e323dc86e65a6966a20996520328a3286e950a08094be3a88eb60018ca289ea4fe0aca19672246e757380224a38f720848aae9e9912a5aa96a65a38e322d495fa1b98756868822a4888256300816aa2da09a5944b537fe8b521a0528f50f81a728c81a5421de2a6b185ea6ef41a77f981a642180222dc512b084a48e74a912a7f552630059262108841e) (ReplayFast.packedGroup 5 0x503803e3cf95c500fcede08695669ba95ca195940e1d695be9ed95c22b280221d095b239a803e28a8c2a85287e202e81b672f803900fcede9ba95ca195940e15b95be1d095b227d821a559875a9ed95c24ab92a634c802256e9dda5b9890a824882645b91763de816a38a8e22400901a82f89b226b8e523d096ce20a8cae332803e2b0915e45880de0258fb2098821605c474327d894e08695661d68a9a3b78e5609fa1aa82993761f6890a8b895b9195c56e08695661db81b256c95c281d95bd15bc56e9ba95c915bd5b6086956615b940e1d086565758f8609f937628c829a9b895b21e4948e0b99861195c8a257189f619548a356d856e008879783492dd195c21a56d856e3cc879e503894e2a4827e4dd879619595c222895b115bc192008912ea1581b257192fa56f95c215b9482575930245b421b9ba95ca008821a56c8ab6848a44a50395d656f827e1d58e564dda0d242c95ba2c2890a3de95d12adc21a56ca6ea572854a064802256d8ab64dd8a0636a940e44b8b769c4a25256888ee57587328834dab2ad93769baa6312add5b608695b29ba95ca008a8568348daa50395c6570894e27d8a9222895d63408f063e1a6ae39b8e0a9a6a24d228c73a2ad8e56828a256228922d086e6ea57280223caa482575940e38b95b63b9821a4b8a0d236a95c6570894e27da70a56f52e3920a6ea4b84e2f920940e9ba95ca06480224b99ffa1a0923a02c817e2988e2d214e0e221456eb55c8de929fcb4e5fc8a7d3c0e59e8b08b4d2b0c22a46487f227aa64a00e412f04b819215b8f6a28bd376574827e503a11256d8716001456f4dd95d227d802221095c252091722c3827e503a11256da236001412f2b39566008a85628b940e15b8a32398829a3e188429b895b239995c252382e603888f67459a0a39681323b091e204b456f28b95660648f6a574a8565038a9e25380223c0829a21095b257080e221f8ac256d856e0014a2f57495cea1589f655980223e08c7e8bb916e45c911628f940e56ea21a28b95c2419892a820a14d3bbd262838979929fc7d610486f62c6978618297451fbe34a29f8f8633f87ed210e34a29f8f8633f89361fbe1e291b88421fb4dff2508dfd317ceee31756cf280a069477dd9647747233e0872153dca1653d4f7b3de96cd130c3461304a4f1a48a4d103c40e2d356076fc9605450c0464504e7723c8e75545e5be5ed529f3859515479c2a25ba4e130a991e518dc636384457f1daa5fa))) (ReplayFast.packedGroup 2 0x37e6ea572803e00880de57089361fba84d037e6ea572803e3dc8022574a84a56f827e4dda0d2571812e87990b256d885656e403f574821a00f95d63e395ca03795c604b95bd037c03e5758f8e5728192008912e1e5403f008a6ea5728656)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,1705716888382521411653671),(5,55399466),(8,163),(10,2365623385116521884824),(11,27020309140),(12,1921529611834561157652),(13,2180469699159373683273),(14,42542214),(15,63242292),(18,9022617696630832),(19,2021521815804334119),(20,10351839843208710),(21,34418554940),(25,20213067698215),(27,8670640303837831),(29,1163753641890677153409673),(39,3840672111271433),(41,14593398482057),(42,18151620497417),(43,32945585341),(47,13839104033945),(48,8177645701649031),(53,11565309168713),(55,63203359),(67,2346706292501444640409),(68,14248462328975),(69,25547326623),(80,16513909414430),(84,2309813509138560884772),(89,6273971495970950),(96,14661987152534),(100,96820),(102,4421386486567473193),(105,81561),(108,63282847),(109,48055447),(110,25543917198),(112,6979104057921671),(118,15828877396617),(120,1116178802967585364400677),(121,4403688679627887238),(129,9293627406422532),(130,8636626986706594),(131,26757640840),(132,115389),(139,17624594485936),(140,8246222763146894),(141,25141261958),(156,3947875437662217),(157,3911039375384073),(158,4258096021863169069),(162,16517667517485),(163,12674429056479793),(164,26745981390345),(166,34288791193),(170,16867739158707),(173,8492101856686116),(174,2199422118530604388412),(175,20217631886863),(176,59882181),(178,12674016471191592),(179,3947878653644303),(184,8175715895529020),(189,28368253576),(190,4257882158916463141),(193,1182883431013940491807),(194,3912690120793609),(196,16385489084046),(197,12531015438503),(204,2180036299983286456869),(206,2364178425472197347848),(213,34423815864),(217,16867872835732),(228,4295743293675065916),(250,576546403965379893325809705),(251,1154437314147649741675029),(252,4294053624691587119),(253,1024624368480483019780),(254,2002134881976193540),(259,4259644135578885284),(277,62248101),(278,4618382753749033519),(280,8213242654846119),(281,24822776355880),(290,49639065),(293,8177644761352329),(301,23802500767),(303,17555741570719),(304,7226429558287),(306,4349789523484171919),(315,115337),(328,17624324747476),(331,525152937638898735780356),(332,4582072756907572776),(335,4006810749444640391),(342,16517130644525),(343,6849983777411738172),(344,17475986571801),(345,12674084645129765),(348,5569591342572084),(349,2264039697964074353818),(351,4151346638425513626),(354,17484857541166),(355,3393193098364351029),(357,16655529109151),(358,3393190610472279049),(359,3698694178229775),(360,8600335166763573),(361,4403829416439896117),(369,16522793291857),(371,8597930790430773),(373,65895083),(381,17004903895688),(383,4185967232827815977),(384,2374990660822636798128),(389,17616928592037),(392,2861375151288637205525),(397,33200367253),(399,8846147426546359),(400,591367381835823487160877),(401,121575),(402,4620181770218873008),(406,1182883428948858655263),(408,4438204754943626390),(412,12529533219381),(413,17626474601188),(424,17556532975247),(426,94361),(428,13013121575059),(429,16937801314457),(430,8599511342073909),(440,4006951489216804523),(441,32271315568),(447,17205419931306),(449,32945580211),(451,11553073289768),(455,17556010554018),(456,2256100293731461709),(457,14865190430856),(461,17695059071677),(465,10387092936349736),(466,5569593212696088),(468,1201292296718810036067881),(471,34154332784),(480,2253895687651707871268),(481,9024753371012770),(482,2254760801819425790500),(483,4602057618634653326),(490,12668050427016),(491,48317593),(492,2365441125525003202605),(495,1034046216043474717700),(496,22279225379337),(497,17486999257624),(507,17555867672226),(521,4511584128113225),(523,23530644623),(524,2310247732943546900),(527,4439367422055885961),(528,34288803490),(531,9023442452011028),(532,4618312797868326957),(535,2021525599668948495),(536,156208783045034800589419867869225),(541,1570932396893947578376),(547,14677735074206793),(554,32126883471),(556,2198338930803937926692),(557,33749059755),(558,14321480451231),(559,62759627),(560,4439965969909390998),(561,2272956331818946997391),(564,8984889361519770),(566,5851778945544),(570,1126029545046375145485454),(576,1182883749597433589273),(582,3948284123041289),(583,4259573765489348653),(587,63292111),(598,15489711562376),(601,4259572526912404013),(603,1182883853226136074293),(604,3877714062514761),(610,605636533838319015458875),(611,29584632485),(612,571516705448826600665672237),(614,17486992957536),(616,17623381274281),(617,2310249454018783769),(618,8988814838162594),(621,67224223),(633,17625267687637),(638,16797657251924),(639,11970669398223385),(646,4620002472362049581),(651,8988596703099444),(654,2365440913591184185397),(655,14679662979750473),(656,64345812),(658,4620181697868947627),(659,7825386567971465),(665,16661580728482),(671,2180685595149790634029),(672,17279518602914),(682,64346795),(686,4042698117328439832),(687,605636407736911246168598),(694,14865190424710),(697,33074278565),(700,42546822),(704,17557215627426),(705,34423548600),(706,28506636889),(708,4185966545633048617),(712,49890463),(716,16524812590254),(717,4602061611483356834),(719,25279153709),(720,21783456390),(721,8597999513585717),(722,21783454857),(723,16243075667108),(724,34556949104),(730,22279761463817),(731,122989),(732,29033578137),(733,14317319439519),(746,61174437),(749,4258025377434202157),(751,9024754726062264),(753,34423021231),(754,17626458054311),(755,4186672297880359484),(756,8177160361954468),(759,7328538151643656),(760,1035021001272032513545),(766,61165221),(770,8531210907521698),(772,9020210891743252),(776,8354458226468917),(777,11979767177773),(782,54871199),(786,20493317461519),(791,9024754320254106),(796,32408720037),(798,4438134179904705186),(801,8459663710411309),(803,34150089292),(804,32271041100),(806,28637742214),(807,2180919777644983384073),(812,17479759379519),(813,15420864127569),(816,4294089565791931534),(817,16661581484706),(819,7612078223078036),(821,17484864356936),(822,17626474049199),(823,17482441613935),(824,17479753070655),(825,17486879217319),(829,32407133838),(834,1182631054339324795433),(836,34286171823),(839,28630919814),(842,17555861888171),(846,16522783293992),(849,16522786964022),(850,21783457416),(855,14249537914002),(858,32271058561),(859,45956671),(861,22725342857),(864,16589222924440),(865,1182883749601334042189),(895,17624595010224),(897,2365369207839256508457),(900,16662252603563),(902,2310283152688701079211),(905,1107159247668909790020762),(911,12737172295320),(912,32670840503),(918,17555874226850),(919,25549431961),(921,4619511816911409319),(923,17555875549858),(924,4384196743787273384),(925,3805763964539412),(926,8985096191822998),(927,8140671397224086),(947,17555874210466),(955,14525088748589),(957,1116603186590574099591206),(960,14183507779748),(961,8988814843921561),(965,1163781420304977717448342),(968,42548887),(969,34288008379),(971,14868145582728),(973,12528184522815),(974,14169252599881),(977,8175442374248489),(978,55921300),(982,32408691371),(984,17626477191855),(985,17623384682661),(986,30114120252),(990,2292234779155800126),(991,4476193597595167),(994,1154437350387979696237101),(996,9021519931986568),(998,1211189913743505406124194),(999,14867206058644),(1000,4759500312589111812),(1003,17625263749333),(1005,9024754053905570),(1006,2208537054542991799444),(1010,11566095028239),(1017,7649599860845193),(1018,4186670920545378345),(1019,4620283259334492213),(1021,8597930794108981),(1023,22725338249),(1025,4602167092927099545),(1026,13011914402950),(1027,33213237410),(1028,33200361624),(1031,25012299415),(1032,34423009445),(1033,300138674135202011878892586138),(1035,4618172197009162293),(1036,9024754725537954),(1039,17482429809230),(1041,16519547365957),(1042,59061396),(1044,8281409423498906),(1049,17688741364889),(1051,34421983928),(1053,3699931531192841),(1054,42548878),(1057,2254255975621904591408),(1063,3392911073904450086),(1064,2021525393510518287),(1067,595813474639678891703217193),(1068,32399246489),(1069,1182847508248384006687),(1070,4060742680068791885),(1071,4401788171223853616),(1073,3898581832712670854),(1076,16868143119549),(1080,3912966614556169),(1081,16861687539359),(1082,2180901767518229657645),(1085,8353981491939994),(1086,1035021001271092190729),(1087,1700276980448402627109),(1090,32122162831),(1091,96927),(1092,34420672723),(1094,8354667072948872),(1097,4511953608862440602),(1098,16522788302465),(1099,28637742239),(1100,9023792378634405),(1101,42548882),(1103,62215845),(1104,7710692363785),(1106,27970061465),(1108,32399263880),(1109,17622306224188),(1110,29583839380),(1113,1034911610859244756489),(1122,15420864111181),(1126,2180108500390225402406),(1130,4402246326663850037),(1132,2180469421953995798573),(1133,8953350882647610),(1135,2208537054268113892500),(1142,2021313873752887812),(1143,25549696678),(1145,43852943),(1150,2365533027724191158951),(1157,62229065),(1158,2180469422366312658989),(1159,34274899619),(1161,30104655903),(1164,4618312797868064813),(1165,17209720673429),(1166,15143560360585),(1167,1847814831323652837391),(1168,9023447165360188),(1169,4259572940034570797),(1170,13837221043335),(1171,27963249287),(1172,16590437715113),(1173,16522780684400),(1174,292715718191314819145861717037),(1176,7436845439338541),(1177,8952252180005445),(1179,2198555244319261095981),(1181,2374720197589355556502),(1182,2365440418530685377065),(1183,8952248142446655),(1186,13378805574976060),(1187,32252420126),(1188,16522788290177),(1189,2364142818880128308756),(1190,1948551218563944980),(1191,34157192875),(1192,4602480381932166806),(1194,9022617695057962),(1196,16799961018545),(1197,16593392328869),(1198,2310247732942770741),(1199,2327839093548159508),(1200,3754043881606421638),(1201,8495820638871721),(1202,2143249838917807275016),(1203,2198555843906511134378),(1205,8390129546780785),(1206,54629029),(1209,20426549279),(1210,16589900821140),(1211,2253715191822892157988),(1212,66942623),(1213,8457258528725549),(1214,14588955636276),(1218,1211151825805828653617684),(1220,42548873),(1221,9024137056054440),(1222,4257884090190032941),(1223,46486125),(1224,4006951489753151147),(1225,15830354054807),(1226,25414952619),(1227,16522784866862),(1228,1737062170685143538190),(1229,16655798596275),(1231,32266353233),(1234,4617889897395585065),(1236,1201440051061816624713768),(1241,8989227832671409),(1242,25411239976),(1247,16522793246801),(1248,4402843837660162597),(1250,13150294462104),(1262,4620181701089124506),(1263,16513104108056),(1264,5408302816661101097),(1265,2365586084310422691893),(1266,2365369490963500667452),(1267,9023172287451196),(1268,4620357962380693656),(1269,32399250086),(1270,34426713278),(1273,7444458927821200973),(1274,34289607369),(1275,7892865466300456),(1276,12806295993407),(1277,4402843839825485877),(1279,2365585450991725083701),(1280,4402210521127877685),(1282,8952244913633822),(1284,17556412947129),(1285,15421669425221),(1286,34134098529),(1287,14327681421173288),(1289,17484859638326),(1297,2346923731231611883649),(1298,4402844252142346293),(1299,8949981345572510),(1300,4620286353594187829),(1301,8459665862082609),(1302,7894098517484090),(1304,2180145162780820404269),(1305,16449639108775),(1306,2364160833278637790740),(1308,83542245410513651792647654226289705),(1309,9024755801349291),(1310,2272956331815579759253),(1313,8985096728695962),(1316,31192879769),(1317,1182883854808692582943),(1318,7895058435056205),(1329,2374611794126635871369),(1330,12530343563431),(1334,16937801306777),(1335,4420190356164656788),(1336,4620285530441599104),(1338,6133640795019816),(1340,1211152909871860680004116),(1341,16798209904788),(1342,2365584958410515835440),(1343,32275028713),(1344,59095248),(1345,4186670233074835497),(1346,12737173868711),(1347,4257602202086955540),(1349,67193481),(1350,12393711870974537),(1352,2365584747304283302442),(1355,8953355325263054),(1356,8987161402635954),(1357,2365586928735352836149),(1358,9022549248269440),(1360,2254868888762667050037),(1361,4258095196422569005),(1363,4006810749442281097),(1364,4185756126871104041),(1365,32271030880),(1366,2180108500249028352520),(1367,17626475647177),(1368,4006951487064856218),(1370,1700060029272182769689),(1371,2253931997923705909301),(1372,8531211577286306),(1382,8949838926606889),(1384,55624285),(1385,4619861460802161705),(1386,7892174360575503),(1387,4620283671651352629),(1398,11971287872465428),(1399,3947874490527753),(1400,2143215219699530102832),(1408,605617870358169100769833),(1409,9023586220171825),(1410,15420051989038),(1419,9023722043015726),(1420,16861015664281),(1421,7825388855449237),(1422,4294123994114245778),(1423,16792295131189),(1452,1570932611300325607438),(1453,4403372017699547699),(1454,8531210907535522),(1455,16798739164825),(1456,2365368431857845162533),(1457,4330928486095037005),(1458,2364937141269246548553),(1460,55939220),(1462,14937675883686),(1463,4583553109720328725),(1464,2364359554620252774445),(1465,24206461147721),(1466,1211162225437074195046050),(1468,11548249968366105),(1469,1921997981517375365677),(1470,1810957232953219111432),(1474,2143358912051157426733),(1475,17209721459866),(1479,3320924260654934576),(1481,4403371605406804516),(1482,4006951489215485594),(1487,4258024826865736200),(1492,2180468999317934596141),(1499,8318036900137005),(1508,8318036901709869),(1509,3572702663370415240),(1510,8318036901712941),(1512,4620000817427274283),(1513,1737170469697882184200),(1514,1201218455699875622892693),(1515,43862665),(1521,2365440843636904319524),(1522,2365440843632050721829),(1523,2253823626746784929317),(1580,20081805642249),(1597,17626459626667),(1655,2180467588098120782405),(1665,14595405158981),(1681,4186670233060135433),(1703,1211152911849001788986020),(1711,8495885600001195),(1726,34423820487),(1749,3753621669412905005),(1754,1025255083605281739782),(1778,10382141768862724),(1835,4186954599242474632),(1846,17209454072986),(1891,7710687120911),(1900,4402949392941738532),(1905,2273100658112846967433),(1910,26865863220),(1911,302512758401278289542131243561),(1936,6886012572810376735),(1942,17484855968296),(1944,2180108781720246972981),(1946,17484867502676),(1951,17484851773976),(1965,4006951489753675435),(1973,16521162441300),(2007,34291178686),(2036,2365440840735095281189),(2044,34423795353),(2077,2310318100881632815),(2079,3665026476184084),(2080,17626474601176),(2096,1700276763011386726953),(2109,28508525209),(2110,17556538488495),(2119,3396511158398374418992),(2164,2143972956739856306310),(2187,2272956331814239162006),(2212,34423820439),(2220,3947874893180937),(2221,595841864647675962503811222),(2223,305126702066858998983772688534),(2226,4438204754943628950),(2251,16384952213134),(2257,4439967002313991318),(2258,34291180239),(2278,34423018160),(2294,14595414067742),(2310,3753902311007867401),(2333,8388202033915022),(2352,55408792),(2355,4619159425838522436),(2367,62970413),(2368,29678125)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b385d26d046cf0b6872e1af86ce1cb8f4e3c942db08494121cd8e9a084872e1b280063e58eb63058c2e0b683ed2b9cae60fb54eb009a6fa00754133768f950fbc19209183ed4abdbba71584266e343ef4c683ee54345a316896b65ff52a778f9e026f48442001527300f95cd479c4ba7d751df062a325361cede31f8d8539ec4e64614e3706482123e5a6863fb4cdb43480f5317ca8a3ec85ea5cc4bcb6c192711e1c7863a8a28a2f28696091823a092a4c2317860e94687622d34bcb15087873ab8022478a5463a28ea23aa87861528f622f28cda07c81ea062817ea438b4238d87f204f85c6541800a34e94aa933881a7e44cdb3a887862f2a28a5c08e8a008869aa2686691e1cea28a29702478824600891de1a6a89a1e18cda2e38b4e1378e79477c18a3a8a28a47882464778a6229d8a86382a69a9468b4d477e6ae47794122d34e7b06d8e79477cea24f684e686b4f9b15296e919ac1b619a4ef70848cc1142c17a191822a23b861e008825283882468b08f9a00e850a3bd89622a289ea1b490093e6c54a008819249380fa051a3de01c80b23658d9a13f8f9a1da869a46a4ef723b861e8b08246094864608aa122008821200e89621428a8a2a086d2402a4b6272a596330450b008861e8b0824605e864626f89e2277900a1428d9a8ca9571142c6d208a825273686be1b2854a848802208485021428ef658e830204789622b68a8a2769252330d18a472461f1528022341a5f604289ea1fc8cc205e900a187a611472d22650b4fcb277a3290fac0061918ca28be82461ab83ea3f28d963b14fcb06495ae1cb91aa1cf822a008821244e8ef6796858a0ac851a11d9bae1769a690fac72e8be8192091873e1ab91aa0088b2208a86463288dbe3668ef641283ea1eb8fc9412cca23728d9a36f872e1b4825208a802215e803a48091de0229cda47988e68b04fcb1cb819246a867255b8f8614c4ef7140850a58ea5ea057a6492edc21202b8ace79646af0648aaa1a186ca1cf4333703904a2eda30a7b28122688813e1ab88a604d99560a99ea2608981e703907a0cc840a10486f61548b1a2ca8c3e2ac824a34c946217390fa87d8ef50cccbb612c84ae4a983323f2504b091813694481fe9874a7f0ac82b529ec7a24ab480321f8cba23e91ca7c446e70228086a32a54d16bc5ae63198da16d98bd16bc5ae65285e264f45af16b85be65d45470a782a62d342f79688a89043c2121aa8aae29e86aa1a4810e9e982f61e68cb21a5a7a2084868615180050bdc6aa00895263a486e60bda7a22ab8ac6200812629f84d6101882a94e86e129fc6aa2ab821229ee0469e88a271a5a086328813e2d348039e98a269e882f61aa86925498e9208a904a2ab821204981ea008a0462b18801151c13e821a301043c6aa1a480220bda7a62ab8212151810d200cb4229e8a769a3880129ec9f21fc808a1fda02a04f850d0bdc2f600146e72898aae0848ac607c8a7a09542f72aba0461b995260848ca292497220bd86963ad8552821891e5cf8a7e0dd94e90bdc0222898ac607f82f651e57233a4a1915b3c386311521b486975210f843671956b3a308a65583caf2095555b06482125a2a16e4e855433e1a785044c11291d54831dea54115bc56e49b84321109b9d518c58e00f451318a862e14447430ac922d10ad55a1d0844210a99150d3c34ea1d4f373cd96ad4ccce52550803d4c0d1565e2844262152af614823a1be46eb3da86e905cd2ae2d681721d051674b886ea11099c26979d267eb91667df46eb7cc93ce7c09d021ba99794b8dc827179b7663786ea72352df458803d4abc44210a82ae086836a64541730d4817149bd26e15b52a77a49eb21109bfd48bdc826dd835263751b30849425404cec24048ec52d6db6e71d8352635473b2d88b5e2d69f790a2c3a60f08ba5050c28a156873a050517704f8af5458c71a999458f1639ad5400c3a6400515f457972e177974d457c5b216b972143ad6561c4960d103d0861034e1b2f08e623ed8b0238650873198c4e2d3455f38c855d407cc8a7cc406b01a803929eca7a01b8af1125c496255a195125c9ce26e849621b8c369d3449727389ba8fd8495400c3ae3b44fb35e2978e2a24f3f5d697562a24e53173815a38bcff600f4e2b3da9f3d388c86a908911a1fa8c9921dd7a610d8875212c84a3e64dab71b90861079d9d332daee00f4ac36a181d2636487721d98b92adda6a1089a6528bdace1079ab126ccebe27c863240745cf173803d26bdd625f39c15228cf227f348577f28411214dc621109f8520ac9d627389625e547db27089ca02346af7a69ebe1109c05037c0de51846571ab933211086551e5d1b21e584321109b911e5dd9a10a9c6500cc0326ca474362d843263546575ac86ad15bdda67ca842a721426368484321109ba1086c96643a42171c6803d05cc4326d4412f2149231037c0de10c842a71040df6e28442762403f57480de503803e3dc8192216a8565728f6a28ba849) (ReplayFast.packedGroup 6 0x3ae8e921a6872e08a81920f182b2008824606d8152992947e460803a04e806e02e976a29ca2763bd41e3001872e07883ea0fb42fb8d0968907dc032067910e0f18ea20b691e25bf8f4606482fa4dc93423a78e82001872e0ac851a07d974619c86e642ba396194a5b26ed875a4eb42fb0678ea244383c60848032064867e0f682fa56143db0f1819219f827e50182fb00181f7064860e83041e306486ca168844d054d50a064972676c814904cc2124e84033001824609484d20b6819e443872e07881323738de20be81f63e18e9e3a0859e290854a821802206480320ad8a7e0cc842e10480165ec9d5a14c81b68ad403313482da067910e1cb81e204c8dce36d8de20be81f63e18e9e3a0859e290854a821822a064867239c83da3928b162e685a6199865e4318faa8ee86d202288e621a88823bd81521748031169c19e0be819219c802206d459f391859d0f6c3da8b2459f2ac8956152a08608a80220648136111a80e72b89ea276a64a1bd86720ad8a7e0cc842e14c9d59134c1e204c854a37882fa07d82da067a0861cb8246064873e512812236d910e3e184d219c8a7e14c956d134c022480857a28a8825113c1921b686ca9b7873e1ae823d07dc2fa8218f720b6819e44381321528dce36d8de20be869a3a88f863ae81f50f6c9d627886f507dc72e08a8022064870a091812204d81b6a35a64a91d9cae3bd93f62f786ca5429a4600c935207481f50bec54e04cc1e21cb85160678192084870a3dc8f963c98cae1348552328824604f81364c781320ab860e0e992da113a5122b990564e991d23628d8e20793b224493b504cc4d215485f2091931e04d812209482123e5872e078822a521832a3c98ca2443819e0b681920f681320e38ae616782fa71099f2703825e16942fb0be85d27b3459f6d082fa6a041331cd813217a9a966ab9b366c7859e674413371081326e647377d59faa41d9da90f6c2123e58ace1cb822a00882da3a883da2f68fba9ae8b321cd802615e9fe91cdc022357993517cc2121cb8f96078a30a3c945a70779341157cae28678a068d09345134c2123e5872e0788f263988ef292e822a0088252134813620a8f4d078c72e08481e23e5877a17c41e31cb86be091a5da169910e06780220648de2153812204d81e21cf93f61a6938a06d873640241e3091819e1cb86be97685a644386c2153813608a8122378855e00882da0648ea207896d60ad86723a781b69929cae209e4763bd4623064a52a3a885c1169c192821860e0e9931e16945f397682461cb86be06485524c785f218383a616945f3091931e976872e1af81921558ea294a455f0848f5636d8f95155c192091931e170448b1ac913511fc186a35444709187ce91041f74d7935a4d5896e4d8419f1cb8022834819e0b681920848f7200184462a6848a3e58b523bc8c82155855e2d48c820848f962a682da0648f725988ca207d8b0a592a2ee45c8b0e3c78e1e11f8d0a52d41f739880ca17ca85282194b60ac852607d9bc692e8b5917cc1ea89ea022849455f3988a3286e94b632882b2149a47259280ca080a27a0b59bc62d6a4ba1544557064a6a648490da867a62e524933d122c44600180228348a322dc819e0b681921c28f723e1848a1578e32155928a9419671157ca9a0088b720648f725a5943657c94963229661155d21245191fe4068e32885a65e05a8682470a3da1559706596882659c4557579882657a4447008a0d228c8b720678192084870a3dc943a5a284465a8855e47f901a5c1848a57d4447067862208a80060b68192084870a3dc8f865a68c823c7920a483908e4168906849847e19b936a0ac852617c844615583e623485523289e39241cf72064819e18882125a68f1e48491463208022834968a2a882da3a88a4203d860e241816a576897a59387b6032a455241c1921a0963294a462306482123878e3227e419f24196ae0848f9609181a6510969e00882da0648f72470a0d21a096565a495fe1d5819e395966e209a0925b99fc61884907084969e0b68f862d493c224189165a0949259553c33dc80228349692084969e8679172415824686e94c23e18b52064870a001a4fe4f055271a496bd541d7761099745536d76237b541324494994a8c0c68214737023a49e80d87f23bd437b806913507dd8d671d97765de832a2d6837a70381f6052447f031972253641336db847e71d8b5a1cd859e04c99f141dda5a1679d21170c5c241d9e8616e9b4141dc5ea16f9ae9170dc8a6a085c26fb4293017881a0119142028851e0a48fbd2b9d95666f85da62a47376359c666db90766a046630ac83c74da988a4f742db3a6a0d609182da0648eb61cf42db00182da3ad8e8e3ac8e9a1cb86ca1af8f264328ae60b6872e1af8f863c98eb63a3866212f83c5198e78e275a68e19892a21b3c39615443c73a68eb60b68f861cb82121af8f2643282521458cae3dc81921c28bea1b385520f1a4fe09181fe4958d8a474905611382fa)) (q (ReplayFast.packedGroup 6 0x186c6723412b152a0860648006116876e0f182b20fa822a00ca052084812a1b6a6de3d68152322977a5dd823e5c396de6a0412b084854a00ca052162a0860648006116876e0f182b21208dc63688dd204a88265d0977e12384865d9938a5ce412b116821228a8a163ab8cd61139ba271f9c9271b881e12498da04a99f5209c03239a80ae3b04483084854a00ca052162a0860648006116876e0f182b20fa8e6a12086c73228151120c54a6e6977a5dd84823af8dae0529c861219b6d120d7765de845a0f186c63ab814a6db8b5a120812a67c46c71168032279844e722445b1b18032116a7fe008a0d1116c45a20986c69d080321afa83a20f8a329d0800664d91e206886be1b29852383802200c8192084a0d29aea69a0808b8204d813a5518dfa909a6860ac97c520fc45a1b1883e9d09852537483f1b18032477a7fd1e3c13a1c9475300c8192084a4fe9a18a391b1c6c61cb8a32008824608a820292d81aa00e46c7008872e02c8236091878d005c192005824654385ba54146431da8e5d16fd2ee16f85ea16e9ccd16fda9a16f9a8d116c82682182460018a320088032064845a19089aa820a4fe170464328c845a00181921cf80323fb9ff2209821238d9e5a0ac972676c8642152814a162883e4bb464311681921cb8006084882600c8fee79682b276c972608a8c8e9239e6a38d8a320088cce7fc90be42c851a335858a2f1918a19094021b086c63e28252449464346c8a9e064821249f903e2328e32190445b28c8032209872e00186bea0e98ce231a00a1b2a48e7fc8192084845a79682b223481920849e5a0ac8c8e4ba87ca49992ae715854a32283161d48589234c21279a819290892ea4999c3e7168e3246c88cb5ab8756510445b923802200c819208488ca05e859200983222b692ea04d94fa047813a11684fe58293c5232c19200c952200897a23e794f9231c03206482129a18ca293f9c8e7ee85ea6d1483f0b991b1209c24686e478f92d80391e2e686197c78a19780051e2cf72a0e872d1cdd5d23e095c91c5c712516470b58896a61c49271197e5463da8f72a0e860345895b61c595d10f6c3da6609f422069f490f6c3da65f881e7d143db20392c9071e5be04d82a600c97f25e481c63a48ea23ae8eb62e9806e32687ca033883e06d8699071c03204d97925fc801e08a841204782a607181b61da88ea49d857d071c65e104801e848803204d97925fc813a1c2822a848813a04781360a980323a48eba3ad806e800803a07182560f684e666a8586057a34629943db2cd8601071c22a0a9824a48d81c61b88e260f6a51e1a6470b08a80325e497f22978f0209581c63a48eba3ada0fa2ba89f23e588ca37b465f1c28c6e31a803204d97925fc813a047923619786991c2c70a1018c6600c81365e497f204ea5b21bd8aae3e58eb637b470b3198c6e31a8b2a00c81365e497f204e811e102870a143839a311862e1cd470b1028c6604d813a04784d61c2878e3e1a5463ad92d6495465f3198c6e0a98d760f2825637b865d1c2cc6631b8c6a00c81365e497f204e870a18a873748d80323a88eb66bb92d649c470b0a993121e646af097943d03bcaee5ca401303b801203c46671c69271197caae04e80ce48688e217146535368145157ca323cb450b1578509188c422645461f17c924610f84323589d3917cc5f235c95e117cdf063599ded169ddf67c69a321309cf5168ddf67c68d4e7ca450b760850a78e455f760843e1089da9142c432751434f018834d11dceb227c444b3588d7e77d42db64882560569d5102ec0ba952419f3bc9ea902ec78a110843a77f4033001819e44383ea157817a83880ba00c82da1128ea22e3a69a0f880ce111444b443819e1578ca20918d9a1688f863dc8192054a506483905a3728c76094872e02e80321c28996908a232169868e11d83e64ca87d611293821878ef511dc192838821236a850a1e8847658245a71578ca2372864683882461cb80ba00c82da06483d20f891aa1cf904a1ab944a142a749168ce1e167e8d6113455f0918212443819e064855e387a8d60fb455f084819e443a35a3dc82da00c80ba14c8252091855e45680ce63c8ea20f8455f0648212054a50648491464368aa6556855e54688ee244925637b859e59289fe4e4459f88c93d694b84167d6453308481520918192807860e3d2844e8d68c8a9418aa66d092124369146556855e54688ee88984d3592816e4e4444f06482120fbe35a38c82fb0be94350f6ca822f5a90d07dcaca23140bb09180ba0678ea244383c608480320b68192054800618382b2606a35a02b8c8a07d40bba35819e443821205481920f180060ac80ba82183da3288dca36083ea0fb82fa0648e326a19c6e05ba5de04c43ef06494364d08e3205b9a850fac2128d643db067910e084815206483c600182b207881f700c819e0b69bc61889c760dc83467038e3e6db41e3322a359054c21247240bb821800606782da443803207d81e2) (ReplayFast.packedGroup 6 0x1b19fb90adc2520f1816a116800608a802200c8192838a4223fb839a56b86d20748446315817a3288646299859634c8b7e11382b654d9f820ca95dd0f1c16aa35816a001860e116802200c819291084b61af8b2216f83ea7f59ec60548c2a0f18c8a328927916fc02212d86be2c8a4422ac8956116822a08f85be43d93fa32889da250911916fc0061838ab208a869e08f802a008803210783ea04f81227f58152a038c8a2b899c276b9f9a69782767ed44b79108a16001860e2ac895608a823e0088032064902e9558eaa43d841e7f5835604f85d6030a80e27a9009111c03206484b62a28c5e623439b08f803206498de62b85ea671423f001863216f86320e68032064824656b902e2e3823e9ae8ca2277904211146330e6802a00c80060eaa0e21ec800683883aa183863206485da19a86620ea8032304466b064800683883aa183863217680322134663064800683883aa1838632176802a00c84260919ab508fd0d22e3823e336463300a803276d9fba1099e4516fc136107c02a00c97c616f97c90e6e5be091802a00c819218c81360e6a55600180ae5f19b7e16e950d0e6c45a18c8e0e4cd90e604d811e96f8006198841e0e68e3d198c02a00c97f675280ae16f441f00a84fe00c9dc219884721079a1518cc00600c8192091a5be00a9522090845a04e811e04d93c653e841e72699fa18c869a0e683ca6dd95362d78d7e0b34633064803253e8fee18c862e18a826a4ff866300a803213f847267e423f08fa6b9175c45a1a645c311683c516fc02a00c97c65e89fd114cc45a4e844bb084925511cc4720b7c25e501426f3058eaa9aea2bd00ac0060b7826e316872e00a8f5a03d44b700c81926248fb217a973509bc72e00a860e00c872e1b082de09b84ba44e854a084a68612d845a0fa92563208542198426f183a6de1cb86da1b5826e5c3853109bc72e1b086da1b282de09b8533290841109bc9de1168032391824609b854e111812a4f4449b064821211696dd0b7c2de00a872d0b7c2461cb849a18386c21b285d60b7826d126c49a290876200c85d61cb86c212693da11686ca183853237a8dfa5d8841689f85be3a285c22f48699170c6c21b2802219a45bf11680320f495a60f14533116860e06482122e08eaa30b8ae694a971e7969e6a10e956a79f449b12680323918aaa08b8445126c24618385d61cb82de1b286c209bc0324f68751093c2b219f8f3d08fc02200c8b0628596b100ac6ca1b08032084a83a08f802a3b1826e126824e9a18e6a0d58dea3b084165b6449b00c823e1b288c50d5c68e04a426f3288c5a104802a08f80321b28192094826e3b08e6a093883d09bc03226e89be2f1932100ac6ca1b68afe008802a3168b7e5ae8ff100ac23e001845a1b281920848b4600a8246170876e0fa8c8a472423f835803208fa2921b586c209b423f1b286da2bf835600880323168b968bea0721f58c726be823d0d5c8561b0800600c86ca1b68afea0e8406821a01e4a08032545845a0088212331824614c83ea113940a79fa5363229225093c6da1b586ca1b0802200c81920848afe1e2849a00a8c1630183561ae873e0939025126c2121b080321e286ca1b68afe11680223b19afa1a6892627491861b0800600886ca1b68afe084878a00c9afa1168ec61a68926274a6de444a83a50981921048c5a37a838e12689ee27796361708c8e7f38c8a0fa449b08486c200ca83a162a6de1b281923b089e626f8a2a58d940216f87d249986121269e79274c40608f492708486c200ca83a1e2845a1b686d60648bd62f7854a0918dea37da8d679a825279f8b3605b8ec23f289d22a2932221e89262bb8cd52f7cb1a1044bd72d58b1a2c580326be86c2084878aa0e8bd61528dba6af8d2d2f5c6c25d88416084878a34c8032a0e942611686ca0648246a35940242f85be79a861279f816e6b982ce6734b3706482121b08032a0ea8d679a845a79f816e1e286da1b58a2a7368cd621e8aee3418c612bbc0320848dea37d8c7623b929a323423f55c900e8b18a6500acaee1b686ca00c81925388fee514802a9b7823d00ac6da1b28032101845a2bf8ebe3a580292bbc6c200c8212116a83a9a2a6852b9c032064902e9ae95ad2b8c9da2f585752a8db466d28d366ce4a832b1a04e3c58ae928edf0e1109c69281c71a5a949ff3838eaa51849fb17989e31c6968259b94f259549d71c6969125ecd1e58342df2e382dd241c93e1f348eb1918ca62c08cea3d748d315287324fc8ef24d943af0eba865232e80605d48c7064883f0918fed209ca163f9448f4958ade52644831cb812b116812a120848d198c0320648662723448f001821244a876e00c819282183c64bd9279120c12a32842b700c81920f1844e0ac9c9904ac03239a845a04a86160ad8dc64ac8ed226f80ad0adc0061db8032814819219882b61208487084959a796412b001876e39a845a00c81920f182b2821812a5e3848237180ae279844e726448300c83ea))) (q (q (ReplayFast.packedGroup 6 0x2e8df23c290865d88e124618e1a0b484e6390a30208c8f3503dc01630b802a3ad8ebe00d895630191f204aa0b23058a1a22d813203da30a02e803e1789bd210f9c8d04cc0162868cae37c854a102a6de04c84425e3822a5c3412b005a0b234c92423da9f162869c3a617843a012854a36b813604884127ce997a68f8c3e22990fa74094ca14fa7bd00dc01600a8eb630a803636b8dde04d8122846812a4908f6a65e9a3e7ce9f1643892067c0412b00a8eb630ba0b200d8dae30a854a3778136048a11a0238e9651d80ae03d812a04cdc8e7ee85e200f412b11098de71c99fa438920671740f772584427ed40af005a11a023a6de2388cd616282165a0969e8f088fe28e9f95023c016286856e1e586563da8ade561969e124a6f501ac93629240370058c2e82c80363328b4e30197925fc802a3ad8e9630a806a0b48df224d89b253a87f901acc2e82c8036301802a3a58ebe3ad80162d38cca1b785465e480ba5fc803e9ba8b220fb8016151878e37c8a4a5d89dc605140370058c2e82c8b4e3018c1622d97925fc854600a8e9608e824a48d86f603b8c6e15f869aa258b421fc888100ac01630b802282c85ce394802a3a38eb237697f25e48036005823a092947a754403730a9fc24a0402b0058c2e82c802a1068b0639a933100acc2e82c802a00cc01639485ce4cca8c6063402b00585ce3949ff2063401708480f600aa686001839a00d8016183a01e00a80f600c82121cb9292116962e4a084ba147a35a113a5c100ac0168388036005806a00c8baa37a8dfa24d8126005860a2c78b1a2c5a0860e0a5be2ea803618380f600a802200ca2926be808e402933613f865e34b406b00c90220054037005803200d872e01a854e0cc861501ac0f6084a68500dc72e00ca05200d80160e985d500dc01691180323d9860a005c06a00a800600d8132091801604a9f59005c02a091800600d950e094801607580f600c82129a1849a08b8eae810403708480f6005845a094800604c824600a803679680ae2658152126844e28b40af328817a094824607580ae9a68eae27692528104037001803607581920ac815206680ad054c21203d80161169e7e09481320918036265844e2b04133091801607580220de91363c885961ac8582729406b075801603d82120d5a68500dc24600181d604d806a3aa801603d802200c821200d8b8e1d8817a191a686212836500dc02a0758136543823e094806a3ab845a00580f60088032064813a4c480cea3a815281087ca4bd813213480369b6423f075813601a8eaa116802200c8192084813a4c4823e37e85c24bda532495423f00c8ca2192876104cc192084813205b968901ac06a0088212116a8d64c482fa0648e3211683e901ac1d608f82221cb802200c876e1ac85d601a83ca8a4826908fc13603d802a06482120019f5a08f82b6093811e04e8daa0908ade03180ce04c93fa094816e26796890adc02a7d6823e03d81920ef813a4fd8ade0ad43bf03d8192084816e094813a26593f62b79689093c016075862a513424303d819208485c20ac9c6e71195aa67d401709180f6197a0ca00a824e0e682420948006543803207580f69e3a1ae1168ace00881920848f8a6df8eae3aa801616e8a8a4ee8c6222f8d1634391be94b872e4cb8c924aba83280f851e495439b1cb8ace02b8032398a78e86b90ca08a8ec20949cda328a34a318424f09381d60d5c72e0ccc35615385d5093c0f619780329e38f62154824e1cb8ca21af8555093c1d600180f619780329e38f6215483c20efa1ae3b5845a2b38eae1cb84be09180f6084872e08a8c9249583ea3e08c82336802204f8252048882a2a28c62852848e7f5a0425059f69075c0061cb845a075423f28b9a85075c23e03d802a0648212093931a091899254381d61979e7d093c0f600c8192084822a094833226f8ace2778a6a29ba68679f8ed23b2824e30b8bb50ccc24608f825203d802a00c81920cc80ae26589ae43f812a69ca8321264333091833202b80f600c819208491aa54487890ccc0f600c8192121a05219c423f443845a08f824603d81920fa813e04d8152322a5128cd8ade04c423f03d8032084823e9a1906e19d423f153803241b83320648ca23718da229f8bbe08f4333064845a12086710adc21214c423f03d8212796412b387845a16740f71cb824604a80f6001822a00a80326ad97325cd9a8a10b9b4609490aa329803203d800600a9ab604a9a8a094842e6d1845a0648b1e2e3a5166d38fee56b8596113412b04a80f600c8246821a0e24c79b4504ac24604a80f6001802a00c9ab651a9ad104ac0f6001802a00c82466ad92966b440f700183c60ad8a4203d860e1d8841d03dc3c60ad816a116800600a803206480f6478812a175867240b9c1a759870610b833103dc3c60ad8a42116823e0088032084854e03da52e04f81224c79f9a646907a6709f7e054925607489122ae42b705a8022122803200182b60f1845a0fa844e) (ReplayFast.packedGroup 6 0x341826a3da8c8e1c6928247d96565a089725a4426b005802200f82022c680060078412879822a2e38b7e2c78df65d88d06051a2c290791ea4a7970e09a824a48e82d909acb1a1048b7e37d8d060808b8e00f885a4f191f646296423ce9665091c24637e8df201d82535d88145091c2022c680060078412879803e008894204e812630e8246305819300584522168d3237a84165118742459a85a4f7819252e424730783e247e83d5080c0160018b1a1048452216803e2e58b8a2e8a08696d806a37e8dea23b813a049841609186ea275871a278969e59b96565a085e62809a06552414b005885a00f8006008812e3da814a2e58b9e2e2a08637e8c3a87281d5052c016001803e1c680222d38b8e2e49162595969e59b8252098890a6d59282052813a080a359095c016047a32e095414b0058b4e2e38b924a080069ba8b7e651803e34c8b5617e952609a868e0528cca18a862e4279dde2ec870e2fc8f6a46592325478d9aa1f82ee0fc811e7ff414b0058b4e2df8b8e54980069ba803e05292323da81d60989161052c0162d38b8e2e492822df9526063a13e09a868e39a8b2606d80069ba8b1e5d28eee2c68f863728eba27c82723bf826205242730929236890a81e23392c1052c0162d38d9a2e38b924a08b7e549826a4b3822a0018b2606d8e6a5d28eee3ae89f23728f729ba8b1600f81e6454814605280821fe918200e88ce1c393ee99292362f3816a3b694d29a894cd09ac0162e3803e394818e30841e700580062d38b7e2e3826a5498b924a099463bb803e04781d648c8272079a13e30841d700581d509cc0165d28b4e00f8d9a3ae92ce553909e09ca3060ac83461c688b25634273005870e0fc946d09ac0162d38b8e2e480062c78b2609492822df99465d28eee00f93321a68202047923a29381f28b39dde1e89e5a1418d9a48c42030058a3242c8b4e00f822a3528ada080802605a97aa20ba4ae05188ee37292323da8c8e3359e6a1c6930a5a0426300582520988b4e2df8b8e2c98b1a2c58c3a41391364c4876e84888ba394832634b83d637d869a3ae8b71098c0163e5a68648c42530058b4e3288f860058b4e3bc8ca26938b7e2e3a2d68d88e624fa8ec23678a323309b55027c0164618a19019c016838a086835a01e7c69ef201983a60ea80167a7809e65a424f0118b6a8d4a381027c016048813e68b809e7c14067005a0d677c8002005a0d677c80161828b1a835a0e27c6842675d8412114a4c6807a086049813a8489a2e0198c823509f1e1398416496825e5104067005a01e7bc996a011805a1149f1a1099d760ca82ae49c87be7a78382019907214e40670059cf27bc996a011845260f983a3e98fc68e782ea0bc8066028809a7c78bba20581ce07484e6453925a422861217b4003005860a2c78b1a807a0d6821860e838829e0009f227c6842617c9d7649ca4c6104924e094803a96f9e9e16a85da797824e6c34003005a01e835a0868388002098826a7c28d7e202827265b811e5eb85a509cc01680782620ca829273d83827a881de8ac426b005a0e28078262821832a835861e1099d72221826a09c990509ac0161828b5604797ae68382ce72842630059ef61099d6d000c0161828b562c6a01e835a086838829e9318412114924e00e8252047a5be5eb80027bb9e966899cea35f834d094c016051865221a8bce5d892d65944003005860a2d58b1e821832a835860e838811e96f97ae00085a67c2400300585f249c8252098880a2218001098c0167639a29094c01673f9cd216a85da7319a92093c57a42540032ec80022fd4247005829e2ac8c9a26383021f642437b5968904cc0163daa68604c8ef2180413304ca6863988f5e39e878904cc0169a1878a0908f6a091813e15483ae1e581322b78f0a5a74247005a6861e282424cb8f6a1428f0a0058c9235aa68693f96a65a7a42a2b796264cea8328d68a261eb42430058f6a1de860108fc0162e088b60aa86f901dc01604e813608f8df2001a3f62d3a2ba5fc97921518c2aa3a802a3058eaa3a98e8655c87ae01d89fd08fc0063a6802908cc016047813604ea3f6151931208f8eb61eb823108fc016001921a2d38af65a6955608f91860b48452139a30250e825e58b9a5d08fc0165819e3635492a508cc01604d8546001813a8fd921a5fc979293f8e9a13b969a3e596664e88e625048a2a3ad94c61ca889a06d94ba19e95f5086e62650a4217005871a407421300580060088c3a088907a3c8a566040a2ba6d5a0e244c4193005825a2b58192075cf6a066c71a8d641930968ad6472827e4e4890a5b991724418b0e8d6871a3229e6e99a41870058c9a061a4c905cc0165c441530058e2d04cc016098412b005817208640f7005825502bcc2a30594f600d408f08a840900ac03600a88464a0402b30b802a3ad803647c895682c8e963af8c2a04a80f604c854a36b8122023947602b413300580f630b802a3ad8ebe00d895647c812a82c8c161518b4e)) (q (ReplayFast.packedGroup 6 0x4338e3a11a80027638d7a461801e7cc84e61a79ee609787663cc82862b58f95022c12602240ab0d0805e11b83f5022c0aa022a09a02fc5361f2408b0059f0a000808a02f941207140bf5a696522429669022c01602a81220229f0a77d854600080be7c68d7e05840bf005808a77d85468c38eb630d996e7a880be077836e4d340ab00581220229f0a77d80aa356844a7ca9f1a80e80fe30d8eb64429ea273d833e52b891252e40ff005a03a7c2812202a9ef600080fd071e62e59940ff005854617180fe326a62e50540ab00581220229f0a151800202aa09a058d37e041906649540ab0059ef60489f0a151800202a969a1718106495966a411a0d25b140ab0228f720008ad69518999022c0162bd9241006c0167ca832a7c29f1a7f6881e2eb8b664768bf673d91a60e38fce02a9ea1000c0160819df604880160718002022820677d854a8e59f2a0c78b2a0068302058a7be21a996e7bd9f0a2039a3233d88a656584921049d79081c0160c0996e0069ef60589f0a203808a01181c600082ee68c8206005996e1459ef67c2880e0118d327c68dee0dda396137835675e420734c94a2114836608142ef005851605881c6000910a37ba78282c8b4d058c0160069ef60c0996e000894625083324909f1a378881a77d837652a408b005801a7bd830265b81c601f9a3202289460cc92427c68de236c82ee77d408b071807e0c08146005830265b801a7bd9f0a20381c601f9a3202281623768db621a9f2a46488a659141630058325006c0160c0996e0008d320de9f1a00682d6048813e70b9a327c280420da8b66016881e0288fd245a8bf62eb9f2a36d808d006c0160de9f1a0c0996e071800277d837600681620c38dee8e5a3e651984de18b86f21a994a50c3c01605881c60a8894232687c9058c01600683020de81c6000808a02181622508e022d382b71f38b1a104a85a0c38699058c01665b984e0ad401b005830265b837a7c69df60dd81c60009846613801a022808605882b70609c2e0ad8b4d060ce0286585f684141630059ea20c0996e07182a200089421f281825dc401b006a3e60c88dee2c589421f3401b00582a20b5803a06d8e528089fd694b94622508a12260816237b801a15d437b30a9fc10d9c0160db835a7a88baa70b430304d813a0c0807637b430300581c601c80028e584de8218b4d071c01634c9cf6071996e0d99ef68c39f1a0c09df60479d8e68c4303005830273d43670059cf6071996e0d981360059f1a071996e77d837a0479a310decb6234c82cd0d9c01673d81c601d996d0c0c1c604d996d071c01607183420cd835277d9c2e9119f19071c016017800234c830207187fe0d99ef63809c2e7f09f1a2078b667c289464908de236c9df67ca846ea1d43670058d32450880e7c683327c2430300580460108301071c016017800234c80a23f4916a0719f1a45085660c0def60b59c2d071c0160c980163698dda7ca83fa77d4003005800230b9f19000c54e0008bea0c0813a0318dfa37b800600590862d3841607183d10c0c0162fa836668c854e0008b4e70b9df6151996e0f582b610589427ca830a7bd87ce8a08b1a32683021044367005854e0008b4e0478126194433300589463759241000c006005854e77d8d320cc9f1a000996e047838668c9d8e73d400300583660009ef50d9c0160cc854e151a196380894228480c2326400300583327c6854e77d800225181264909a3236c82ed000c016153800277d435711782050d3e01e7bd4333005838a73da3f665b854e77d832a34c891a7ca8da60c9c85a49042f300587fe20687ce7bd42ef0c29f29081c53a8dc82050adc0160109f0a34c9f1a37b881e2d991da1059cf5013c33e181804d0abcc4e115426b3688dce3d74263005860e2e38aaa5d292623298c523159235091cc26562851a52f40af005800615a8136048813e1828022328925e329803e152854e3738e223168c5621687ce23881763da92aa68f9f3a2f39f1612488a6565408f0058022048907a04f854e1528006052860a216803e079930228681720278412023a6de45f970e379923629080ad079c0163da871a1c3969e59b958e51082b2079a30a9b788e25a080e223d99e9079c0162b78795052c016216803e00180222c6814a1528412153813e82181e628687963da8ade080c71a5a741e70058136048813e153854a2c6841221680063688dc62e48e2205d8f6a4aa9a3e7ce8bce381923d05dc71a1c3969e59b96560ac890a718a41a05d414b0058b1e2c6885a0018022080812e0528f6a2508c0a37e8b962e4a23221a92de09881e5080c2460058b1a001801e08a84128798202216803e0088c762e38b922df826a23b8d9e250812624d8c3a8b0827290791ea4a786de5c3850e005803e47a8b1e2c58ec618b859242580264ff83228728f360fb871a38a42730058f6a3238cd61c692825a096924c285e682e426b0058b7e2e48b8e31d8b1a001801e104a1e6216803e37d8cae) (ReplayFast.packedGroup 6 0x7c68afa0e59cf68e1998a7caa30a75e40030058002018813665b801a7a881de4e99c2e010813e7c2808a68c805a0d8a3823f0901600880aa9da9f1a41e81c615c937a826938502ac0160088002018813665b801a7a881de4e9809a70b804204f9f0a0229a3201683628e08fc240598b27cb9e621748e0e6c49096092815a00e924a0b68d5e14d8cb5026c0aa00580620069ea204d996e70b804204f9f0a0229a3201683628e08fbe3f584520269d7a03680ea03988a60979f2a1339ee5026c016018801a7a8813665b9c2e010808a68c805a0d8a3823ef951e8c284ae7caa38673d401b005806270b813e7c2808a68c801a03c8452067811673d809a75ea30a12c9f2a7b988a68e1825e40e8fe2004409b005806204d996e006819e0459cf6114808a68c805a04f9f0a036809a7b984ce6da9f29026c0da010805a09780e63f68fa63f182ea02685fa0728699045c016018808a68c813665b813e7c280020a884ae3b584c675e9ee67ca825e22982761a9851205388e604593e1067c016018813e7c2813665b808a68c8002611984e0cd836a73d9f1a12b8ed61319d7a7ca82761a9851211840f30059c2e00680ab0188002154401b005806204d996e010808a68c805a04f9f0a0ca85420f0801a0e391867c69cf675e8bb220783fe66240630059df603c9f2a06780aa01881ba0f583ce07680163558eb67cc41bb005819e03c9f2a77d81ba07340ab00581d202a808a68c9df603c9f2a11e800256241d3005808a68c81d265b819e02a9df603c9f2a11e984661385a20e2839e2d39ea2077937286da6de45f9235074c01606780f20e885a207341bb356813a7c2419f00580aa77d800203fc24600140ab00580f27ca9df6151808a68c806270b8b4e03f8d5a7c2813a65b835a07480aa73d84d67b9825e06e93dd02ac0160189c2e03c9f2a77d80fe3569f0a04e996e0108d567cc85a202a81de06741d3005806270b80f203f85a27ca9df63569f0a2119ef62de813a65b835a0229a320168d567cc81d23ad83cd074c01670b80420bf839e7a881de0268fc240582c64a19e6217498526c440ff01880fe07481db0059c2e073996e010808a68c805a0ca9df603c9f2a11e87be7a8839e2469cf5074c01601880fe0738b4e151808a68c80020f5a57a1359ee600ea3661ab41cf00580f27ca85460229a3200080c604e8ffe7c2a36622992560c4967d03fc0160189c2e03c9f2a77d808a68c800203f9f1a0d781ce7c288a653ba57623988e253589c229794e62428aea5a641cf0059c2e2d99df60d780f27ca8b4e0229a3211e8002610984a611984e23b813a65b805a010830a1ef9ef67a894e6224910214b87fe20888060bc87ca2c58b1a076809a07481ce6c4914e261897e39382ce3eb9cf600793262a09e6696c8f95076cb660d7941e3f440ff03f800252f40ff00580622d39c2e77d808a68c80020cb835a73d996e135a3ce7b9a4821ab40630059df603f9cf601883420d1996e8fd9f19018c0160229a320189df603c9f2a8e1903a3f381da35685a282c80167c283b60ee9ea265b88467bd80468e041db005808a68c80f27caa386547906a77d847a14e419f3ad9ea103fc01603c9f2a77d808a68c80022fe9f1a16880fe0ca83760dc996e7a8813a7c288a6067a72295d967d067c01601c808a68c8002611984e4a381fa07b825e958863a7b940ff00580f22fe85a27c6808a68c9df67ca80fe067996e0c28e027bd419f005800204e83867c294d60b5880a7bd40ff2fe80161ff80f21689f1a0229a3277d9f2a11e84662ff40f300580f273d80fe2fe80167c6801603f80f273d8bda77d808a68c8002067813a5b381da7c2a48213c8d7e1ab9ee5067c01603f80f273d84160229a3275e80da77d845e151996e016837606784f27b981ba09780e63f78e3a4f783827a881de0a0419f0059df603f800203c9cf61059d7a65b808a051819e1519a323498b320819ef624192423d59ee606e8471081c0160009df603f80f273d841675e996e02281460678bda3488c3e23b837668c805a036845e61087a6011881a0288fbe3f0a0aa3f58296437840203a9a521f0821e2a78a523b8958d067c0160dd808a68c805a036845e227892a03a8e023f69ef63f180463e840ff00580f273d84162d340f300580fe77d80f20d0832e65ba3f670b40f300580fe0229a3200080f265ba3f62d39086007918604ea1221399f0a7b9825e50f93de033942a245823103cc01603f8bc20229a320188002611984e02481462119ef601180f202681de0749ea26c48baa2d3908646188be0678d1a2568eb6490419f067923503cc01603f808a2f09a3277d846a01880023ef8fd6430a0d62d3908600791861a784e67b9825e1d980f23cc889e34641c70058c9d058cb820aa40ff005808a68c9df611a9f1a0af80fe0d18b4e547906a058852a005813a65b9df67c683460a4834d058c01677d808a68c84c27c240ff0059f1a0059df60058c660229a320af9036)))) (q (q (q (ReplayFast.packedGroup 6 0x3968bca0514177107942626a80fd053c26a00b86aa07a81f228c817e043949e0b28e9205396ee163817616082f691789ce51c85b66dc835271f417700b86aa07c949e28c826a043817e0b28e92053858e554818a4258b1e2ce91ae05d8c9600182b21568b5905dc006378915205d414f07a81f2043814ea4382f642583160ada4ba1528f950bdc41a27c80060ac97825d385b60d942cb4c5a86a3989426107426b00b86aa07a81f228c810e5278ea23a28eaa614826a0b2814e0bd848e27c857600142f750980fe893a8a90b2c58e917922e2d68f0e57f426b00b818a29086aa3aa8e8a3a881ea07c8a32043949e9a68b8e2578e0a0ad8c96527826a001854a509856e1e4953a88b87410adc95e2cb8862460402f043949e28c80221eba086834878e00ba85a0908b4a14a81362588a5629395ea57d95f2579890a1ee998e3fa42430088a321c941e70a4830e0cb832600085460cc82ee12d80421948936250812636c81fa0e7805a0078466206a25e0b2401f1f29fd61f384462ac8b1a1bd801e95e822a7ad82f6143803e1bb82b658f418711a852e229853d05cca120614133079824a45d8242133857605c82a61bd854a1eb8131090d17602380fd079c13607f808e04cd17604d813e04880fe13382a604c907a32192569449ed27239f9a67083624d393a23e4a62d04cc12245d80fe13382a605c857604d907a0928c861bd9ed272399c2150979d03fc39204c80fe9a1878a1dfa35904cc4ba17385c103fe68635a80fe1eb40873988ace021903103fc692351869634e8f720e4962e0b98e629bf8cae04c8eae1e2877aa0c8ef21708e1e1cc8ace19b822a0ff8a42090852234885d203f82829a398eaa40870627c88c20cc88d6079800503fc692351869634e8f7258b82e61e287320f980fe12945d312e905e4188c02426862618685b288589763c4969d0e4c5d212e41330e48ebe3dca08204c45d3180800504cc13200145cf1c680050e4c5c23dc8e623b08a32279a29255784ba09085ce1c287164ea816e0e445cf1708f72a0c81d600145c31cd92710e4c4ba1c282421cd8c9243a87164afa35a93996810dfca622a180f5070c0ea012c04a067c19e070835d067c19e28d404b012819e78f41db00081da34d837d0aec3920ae40170058bcd16fc01617c45bb0058a3916bc0162cf45ab0058899169c01625e45a30058e210aec0160ae43930058391167c01649b459b00593cd165c0161ba40bb00580b9151c016151458f0058b11160c01616b440f005840d15fc01621d457b005979115dc0164c042f700582f515cc016583456f0058a7915ac0165204567005976d155c0165e6442b0058429154c01615f453f005856d14dc0163c04533005973d14bc0161e5452b0059239037c016037412f005812d146c016455451300593c9142c016486427b0058279141c01648744ff005891d13cc01654c44ef0058781134c01644b44cf0058a19012c01601244c3005a54112fc01641444bb0058f6912dc01617f449b005a5a5124c01616642e300582e1123c016882448b0059b55121c01693044830059b1911cc016163446b0058655119c016786445f0059d51116c0164ce4457005a41d113c0165fc444b0059945111c016326441f00591e9106c016600440300599a90ffc0163fe43fb0059b610fdc01673c43f30059c290fac0167bf43d30059a250f3c0167a543cb0059ed90f1c0167c043bf0059d6d0eec01677a43b70059ce90ebc0167bb43ab0059a290e9c0167be43a30059f0d0e7c01677e439b00599710e3c0167cd43870059f1d0dfc0167ce437b0059a350dbc0167a94367005975d0d7c01670e435b0059c310d5c0166e1434f0059c210d1c016707434300598c50cfc0166fe43330058b4d0cbc0165f8432700597e50c8c016617431300599690c3c01677c43030059f210bfc01677f42f300599750bbc0166ec42eb0059ded0b6c01673b42cf0059c250b1c01665942bf00598ed0a5c0167a64293005991d0a2c01668e428700599e50a0c0161c0427700586f1099c01675c42470059a0d08cc01675d421f0059905083c0166254207005994d07ec01668641ef0059f15076c0167c941d30059d01073c01665e41c70059e01070c43a00041bb06e862264c41bb10c843e640419f10f96e104ac01616382623fd411700586fd03cc01604a8b11015c01601540871fd89f20218be5003c016003923103ac01648c80e7052a065036c0169518f8601540ab005a30677c832e70a409b0059199022cb4292d404f11b804d018c24a806401b09986e2558400300580620229a3204d813e65b9f0a0168002005a4467c6881e183a01e182a0861ce9ef60a2832a0df80467a8a38273d8fd22eca735000c0160229a32018813665b805a70b80420069ea20d8a3823f0901662c9f2e02680aa79885d200880023839b12083909605681c200e40ab005809a018801a7a8813665b9c2e010808a68c805a0d8a3823f090163ef951e9da82c6) (ReplayFast.packedGroup 6 0x182990e2c681a604a423300183323288dbe908808504bd07a04880069c492f2102812d08bc02e03f421f1f88035086ca1e00d420b0ef8266203880a08782328fd8dbe04d833100aceaa00a41eb0328035075c03e32a80fe49c802257281d650384d2a1595be56892fa244a2ee45c910607a95c221fa59200141f703f803625287ca5b241eb3c8a4e5075ccaa572803e03f9272008827e4dd8a3283495c656f891207595c283d80361f29dda8249f7205a878d075ccaa572802209f937683495c627d803e03f927256fa2ee45b91162a4894e21f8f7e88695d6559a28a574a1d656d41bf39da83e34da07d021c08606cc86a00d419b32c879a09e40d30348035064d53e00d417f1448dca005417734c8f96015403705f802e06495e605d803659396562a6817e4b4965a3358ede39584d22c2964206c9646462a0768298d6e55d419305d965600da11606f876e920a79e5968cd696095761cc8036593a4e6590a7b65914177595817e00d964e4b4942a05d802e5968cd68348ede5928b0a56e964206295e61a0816a173a6a1062ce322a697061d58e5652592223de88869cc417f5958006328a4fe000871a56e40372ab803650a9642044964621fa546288965a822a03a8118f7259588ee594a2d22a98c7e9cf416705a80f5044c93280e40374b4803503bc93646488e21fc8a5e95780f503ac52a7fe40e736f8dc205340db0ba829220383b9021c48a112881e15f801501ac90a07b4033021a086001a6ea15281c21528086001803201a80220368b8e05e95723928dfe5b440db001a6ea12e854a021803201a802e00f833279682b203685ca0399bae3aa8dea37e84de06240e700f854a00180320ac80da16c85ca021806a008843e6fb85aa3838eaa0528f99036da6a10f9a8101ae6ea00b803ea3580da0cc804a02e9e6a12e806a08b89f9036c03e03a80da13b82b279640db00f80ea12e843610880da17980e66e840db03a84ba10d80e62ad40330368c1600f80060088c06152a6ea03b802a00384ba458822a154871a5a7802e02181663358dc24328c764fe928200c869a05f81125a088fe09c40ef0988ea63aa8e860cc804a113857a092823a03b947a101823e1dd81d5036c0069ba854a00b80da09883320128dea37e8416062c13a51140db1528086001816600b803e00880da0cc8dea37e84e60b488a213a813a06440db001854a03a8086059a6ea00b803e0628ec24c589e628c882696b80d9062c0ea3b181669ba802e00f89c618d901292381f279687ca49985820ac9c520dd9bb9059cc2a28a822e09890126bea48e9088ec607ca469053c3c6073880e07b40db7969e7e3359266025999a92083ed021c08603686960538d9e2bd8006367854a83880ea00f854a0088b76075414f0218d0630b854a00b8dfa05383323398bd1053e6ea0018c2e1839afa03683820ec854a0218696341845200fa01e4a0859691a871a27593aa05b89e104acaf205940db036951230b854a1839a9e0cc40db0218cfa33b9512152803e41b82aa001860e04a4087021854a30b8dea37d8c2e838813a0f840871528c2e37a8696152803e001a6ea02184ba458a122075408704b913e03a402f3988f86053818a30b8ec23b4802e9ab87860df402f2b38e62053802e0628c2e3e189a20218cf20668ec285780da08a8ef24618281036c22a008985246f80d9066c00600b8f869518199021c14e3e18e620628c2e3b0802e0088085066d2de34a8199021e362a298dea2988eea8caa69a02185a5062c02e07a818a1a68f2a3e1a546001a0524b798f6066c4ba04b418b07a802e0538f8639880220628f063b089aa33f8c16365819a3ed418b07a802e3e18eaa062a36237a8a863ba83fe9a6418b07d802e0538022340818a08291860cc420b3988f8633f8cf22b3a32a0828b028b09235062cd020a6a3be33f8cea33c81f607a8eaa00b814e3e18e629518ace00f821a8ca82aa12084ba062870e001421b008878e37e41f707a8eaa0538f86398a8fd07ac02e008814e3e18e622b3803e86f8eca1c78e5a39b8d962578b3a3828e0e1fb8d024788472103822a069c24a88f419b40186de8218331062d182554915e77140db1b7a9021c1833100bcf860538e620088ece3b0854a951802ea36a05200191e24b798f612e84ce8ca88e900bc0060368022053854a062819a2b38f863988ece3b48696399866e3b08e1e145a54600f91e2180871a1c381a6834802e563a6fe5a0969251082b223482e632b80e212a85d26dd419b398a34a1fb8cfe29d8ef2550879293681f67f9418b3e1814e39880223b38ed21538699053c14e0014177086964d053c14e8448a32951803e06680d9053c00618080d900dcc3a80e402f06995b2821802e1aa81ea07c8a32008818a043949e09a814e3ad8176425a68e2cb82ca0ad8036509a3fa118854a11580050b2cb3a2c7810e52780fe32580060ac855a72340373ad82b6509934a371803600142b730a8e960088ace3b38842)) (q (ReplayFast.packedGroup 6 0x10854a15382d601384ba04f8012146832202784ce3798b860b086f5013c01e0108946153801224e80bd010c062009c01e0098ca23748dc644640274fe801e1fa87e620e8836328854a3738042153831d007c01e013a42225593fa32885ae01980724468dbe30ca09a82c802501cc01e01389424fe40672e482c227687ea2bc90f5014c86e00d404f0078ca2007804e251885a36f8015013c01e12e80e64548035009c4ba070401f009801e0148e028358015009c066004a096007804e01ca09a009937e14240730078002019801230d85bd019e09a015404f007804e0198df237b8c32004406701983320078251019c04e007a01e005a23282c404f00780360148e02013814e21684b9014c03614c850a014881e7f084fd007c5460498062250894624d84ba019857a11383320708dd636c801e01340670188942380a0d6018894612e894200d804e144406393f8001014c532000815a036404f00d80120008d32013894624b80160368da610e8052019834e009c02605140530ca80020d0838a0098105013cd3200d80120ca80020148dd636980da10e8426082806201983ae0e9834e3108baa0e283ce0ed846e2f8804e42888f223f83ca0f484e256740670ca880e01183a21428baa0e282960b6805e11b87bd018c43a8358341014cd3200d80120ca80020058072014812636c843a03e815e0e080660c4820e081847a14e9072467828e1838061019c0360ca806620683d20f3847a14e9072467860e0a383e9014cd320308de236c8126250801200d83d6380807e03e82e204080520a490d6083410337880122518dca000854630e85460408d4aa1440730a480720c3405301780520c391420ee405311b874601440c305080120f58016380a19628480c28b98445010c04200d885a12e859a073881e07b40431ff801634c854e21682d612e859a0d781ce0748b6601091d9050c54e00441070af839a0b1885e083408b561937209f940501dc3be4388245004c116050801204d8de23768016a16802245240130048546050811600090b2001a0d200d87ca055807604e8b4a02c8dee0418226022842608291860b485864a895721eb8ea22e941570508012151a0d204590b21f280360558dd6821800600081e610e815f14c84fe206834d055c15e005414304581428468155057c00604580120008dda01da0b20368532056c50a10e880e0d34157006800600481020004143006800604580120008946040412b4e58c7e4ea41170048b6e00040ef3ad9ff501cc81a0ee40133288f7236f8dca004811e01c93fa00885a101cc0e606c40133668dca3738072004814603b80b23728d9a00887ae14a8b422bc86463a48a56296825677140ef006934e4f7827e80e94b901cc0ee8be80720bb40ef0ba81fa0e788a652b94b280ea57652e890a00d40ab80ea375004c01201cc0060ac803d004c51636fa2fa12d80aa366835a0fc83fa0dc80720cf811e0a1847a366a2fa0d68dca0b382862298dbe0fc801203b8355004c28634c9fee46e91c62048fe231280121a7825a097834618e8f861e640ef8be82860a887d61a184d684882360d1825e50c80ee36041070ba830e20283b9039c0e605f410307891c903ec39a0e9881a0e1407f0af83b620683f5018c2fe0a283ea0c0838e0c282f1009c29e0018126047802603e8446865807e13ea0d6132886a4b5806200d407f0a7802603e8446865882e089811e049801a001807e27289ea27b81b6055815e800886603d8402298810204188aa82186a232c92c603f85c63e59f4d041c50209e819a34085c60508459040c4f61368f6e066407f0a7802603e8446865882e089811e049807e03d860a83581022c5a1d1040caae2988a560a7802603e8446865811e0498006835886a040860204584ea19492d63c9968e59a967e3e581f501fc29e00980fa111a19620b811e049801a001824a0568b42835810609d84ea19492d65409255009c11e049801a001811a020807a009807e29b917e807a0d621a810200d81ba491881e11684326444103060801721a801600d407f807860a8358b1a21a841200d81160404027006811a01f811e04a879e1e8822a00980f6298a086182a0d62c683de104862a0a04027006812a1e7822a1e8811a01f8082009811e049824a063879e3be824a08a87a2821860a83587aa2c5863e1a28d2e11792b64b58a0e495418f0639fca220418f736a086263a49a063412b006811a009812a3bc822a1dc860a2c68b1e10485920a0412b001811e049a01e835810721a8036040c602005401b413812a0088b2241e810244d8122041931230e8446001801a8388ca21f5a42200f8086122823200389b62b7820212e401b006a196182a0d62c58b1a21a8d2e00d92b64b580630058a0649c401b2588ad214d8332006840a1b7806104bc94200d412b008800604a8f7226d84ba4bc92de03f412b44d896241e8122041931230e8f222c8904e111a7124bc840a088a18a2b4812e3d48232) (ReplayFast.packedGroup 6 0x81c69e180420315a806907fc50601a41fb13c806907de0fa01a41ef12f8069079c69e33841e334c9455077cd3254a41db3448069074e48a01a41cf9ac8069070cd3294f41bb31e806906dcd3246841a734c8d25067cef201a419b372808d063cd9a023418b08a8069061cd323e541831da806905fc71207541733dc815f32a8025056c0c68fd8159033c7d646180cd056cdfa8be801d055cdf602341532b3a59e08a86e2126414b0529375034c076a14869687080d201d86965c881521ad402b00a808d054e02207f414f5a0871a570414b01a87124ea414300a8ca104cc1ea7fe403702b806e00d412f02b8035048cdfa02341172ab821a2ba40d701b80d5033d2d637b808d01cc21e03280cd01ac07201a961d01cd62601ca54658a811258496169ba808e42e961901ce6ea01c41032ab807d01ac10201a938d041c21e03288e500bc02e02340730448071040c01a09f942101cd6160238aae9518a222ba91b6589807247b961103fc12e02340fb206805103ce6ea023409f2a6960101ac10e5878026001860200580c607a813a004806a584409b02a821e00d408f006809e03c8b52023870a015408f03c80fa1a594be02395fa49c809e2d4809a39880268a2a6fe562a3be0b981d2281800503ec08e57e80f249c8a320278b520268e625a696a62a6802650fa72a3b48e1e2e090b6588a6fe836966a0858005023c0f249c809e4bf96a60239ff903cc09e49540eb08788dd018c062691405b29c8059039c4b2479400f36f800d038c51606740df3dd8d85036c7fe1f2403721c8035033c86600d40cb24a8035030c0ce00d40bf303803502bc7ea00d40ab28a8035028cf76262409f951809b1d796a650f969a5aa827e49c80225a680264e9808e7fea0d257e968e27d818a59a408f5a68026032a0d200d968e4ae9669011c4c20118772425408748b96c20da833901fe04e00d407730d803501cc93e00d40671b9831d002c00a1f58085007c026070400b21a8036005800a019801e203992e10d98d1007d70a785400b21a8036005800a01c881e5bd801d01cd6fa005400b202881a0024067718843678740630189b6671c834a3ad9c05018c3620cd9d163ad9cd5017c92200d403f59896965a295f259da076560403328c8d4a9548ad9009c22e03f803e12e8026173969d009c0fe3dc802600d802a8e64027009890a3234027009805e03f8f720844027506803203f8f7209f9e7e28ca0d20099ff252280ea39a81aea368a5609b402709f9e7e506a0d21ff80fe499a85a096803216294261e880267d0893640f80e20499a4100cc0fe3dc8031017d40a510404b03f8049013c46610f804d012cf96012405b27384968b6404f1198436715404708a828100ac02a3788dda36d8dce15280061538122004804601682d6013805e14b404f0a9804e823405f048802a36d80061528dce3768de21538136004805a0b5805e00da57617d8186159806246b8a1221c89ea27687ea88b80f249a8445018c02a3738006153854a36d8dda3788122004805a0b58136017803695d80462c58b9a01880f202a40630c6863a1938151017c7fe1f38b1a104842a14b881e259405b04d886a00d805e8218059017c136821886a00d88520178442232405f6779f69016c05a207880a6328442664405b01684427149c7a63490e267b405b66c880e7dd404700a854e048800636d8dce006854a011805a821805d016c04600a854e0018dce36d8dda3788136048805a152a4029b788e221a80360068062019825e128942e50c88f216e9f95019c54a006802a3768de204d81220168db69b788e2018886a00d989a627806650c965e1d6918a3e39685019ccd223c88fe59c8f8e599406321a80360b7957a55f88f2626405b00a854e0488de23768db6373801a15280060b5805a017c46a14f825e1289405011c54e001813600a8de23768dce15280460b580de016c2a6102804f1048b1a08a87ce46b82c205c80f5011c3da06c402b023814a02b40271d397de564401f784881a7874017007802a009a446005402b009801e00a804600584c636b86cd011c01e00aa30a0188dae53f8072007802a8c2806236b94fe10a8026000804e011809a017880e2da90ee3f488ee028832a01d404f0d3842e0ef402b00a8061010c2ba076402b007804e0108dda00a8131013c01e048813e01380760ca85420e587d6000805a041839a34f82c5016c04e007813e01d85421048c3e1f580020e5832a04882a6009805a01983ae0f483b634f90a1019c046000812204f83c20e580660b683aa017849e01f406720390e200d849245293bd016c01e048813e00983a60e8837a01680760ca85420f087d60db824e000404f013806501fc2da0a5a37e0779bc901dc1162bd8055019c066007859e04f800210b801e009842a099812201d4067009801e0d0834e0d6804e019807304f852d019c00243881220a14063009801e005c13e005404f3288043009801e3748dc60054027009801e))) (q (q (ReplayFast.packedGroup 6 0xb8062008a0d204c803e07587a27d8927e0238f35018c04201493aa4e882224e6405703280423cc805600b8026014806202681c602c81ea4e84063010807602f8bea2b280aa3cc802600b80ae02c987a01981c601c99ae02582d601894c102bc04200980524e895865a781e203b8ede08d91ce406816a3d0909250e4087009826a091802e7e64053006817202b810202b8086072a35a010805250c822250e405301088ae3cc802e02e88ee03681c601440db09f9679014c0423b78aa622b80aa21f80de0968bea44091fe2228f1a1ed8e1e01440bb0108f3200b827e59e80ba0369f9a7e7864605440af0108a0a02d808602b94424c196820658226036818e06d95fe44791164488e4e82f91ce48a823208a94c2001868e06980fe06e958d02bc04222b8aa602b95c2030c0a600140af01087de09b40873cc80860448042510802e50e80b2071809601fc07e503409701080aa03280720648199021c1ca044827e8d68006017c0a657240570178115010d66e0108005013c19e0398201010c0a656f401f0218042007801a01395ca5038056571a48e4b9405756f95ca02c88ae3dca19e45c82623dc95ca006940e3ae8eb64b995be02ca19e45c910622b802207a88922b687b602b404f00680420138056599942e09f939607a821a001408f38c88ae02ca19e85c9171013c0860108f720138a8e2ac8056599966205e91722c3823a001405722b800609a808d013c01a007804e01588ae01f80e25a2407f2a988ae5b991724418b0e001825e07040570078056598404f38c807e599804e8778832062816501fc8ae02da0b9010c0860028f72007810e2ab8eba3a4a546010801a044a03a121807e23b809622b80c24eb9686038969605b81bd038d282001921602340c3043a54623b809622b80c24e680da25c80d708b939d030cede043a54623b80962a988ae26980c21a380d657b949650c40d73b7823e08b95f1030c0060358219025d6724e5942e5978ede08f95ea1a394ae08c821e43c4043010801a50340433dc804256ca54657595be2ab807e04482265704043043937656f8eb61a3948e03095c600188ae2ab826a025804201f409709a8aae0b5a03a01f813e0258211030e54657595be08b811257040a709a80c2023c71a0004087021800609a80021c681d5014dafa01440870308005015e48e4724043023a461007c0e2050804200780e20578eaa3a880862908caa183a52e0158006133a30a10481d609c845212b85de4b840873a88ab232a80f6015818a0818005010c136038401f0578eaa3a88eae8088086010896225580a600740872b48ac60c8808607c81d6173a359021d88261b89da03e9719010cea23aa815e0388eae3a28276001826a133824a8c281361bd804207584ae15080861c340e309a815e3a8860e00180e206a9bd1057cea2057427740091e1084c13a14c41c7001813a09a82467e641ab071826a1109e3d064cb9206a936e064400b0848009056c15a00241530548009083c20e002409f027800904ac12a002404b012800905dc176002405b0168009010c04200241bf06f800909ccaa200240df037800909bc802002426b4298009099c72200240a30288009098ca3e002425f3068009096d3e600242573378009078c1e200242530c18009093c65a0024247940800908fc902002423b9a98009077c1de0024237847800908cd6f2002422f42e800908ade4200242278618009088e31e002421f8b48009070e67a00241b72af800906ac1c200241a792f8009068e316002419b8538009063d95a0024187254800905ed45e002416b41f8009055c1b6002412f0698009048c52600240ff147800903ce0b600240ef32f8009036ccba00240c3320800902ec8fa00240b7243800902cc91200240933638009023cbee002404f245800900ecf76002402f061800900acd92002401f273971661a80fa61f400f2ce8e1688f400b00180f20038016002801a199a359003c0f200a800e007a3f604e81220ab8155004cab20be400f002802a085801a49c800e02d80c2472803a49c801a002a35a1c6802a322800205e92160048262910a699004d272009802e11f82fa25b93ae15896a1003c21e8d6400b00a8216834810e001804e002809203181ea02c813a047808e2d08572004818e29788e249c814e1c689d6236966d002c02a085a0d2908810e009a0e2007800e0668009013c006043802a085804e007808e352a852821408f00a801e04e808d013c006043802600a821683480ee03f80c607a80b2036803a00481a249ca0861c689d64208ea201380ba5a7966e25aa09103fc24203bc006043802600a8216834816a2d0927206a80b2005871a275969e59ba09228c80ee03f812d087c71a004421b1c68015085c5ae00142132b18ace06140af02b8051056cd321f1414b1a78149054cd3254b408f056808d01ac15201a420f34ca3ad011c04601a404b34c8049016cd32016401f007808d003c00e023420b1908069) (ReplayFast.packedGroup 5 0xbe40130108ad602c8086398824661d98721169e2203f801222781f60088ab21bd4013091800201a8ab227595c5003c00600680aa06280ca04e812604f8216005800e03d8242004400f092802a2b3800d00ac01e012898e5a54017155882a15e8156016400f067824a06281fa01a800e011400b00280422a58ad6009817a45c82620918005002c0420058ad600980b2071800a006802e07f8e6200c802a09f939e5a480c652d8006048809d00cc18a2558ab228580f601b8d1d00ac0420068ad6009807e51040170108ad602c801a00b81fe39880162b3803a00f800600a824603f987200c808900ac0422a58ad6009817a45e91d645c910602c802900fc0422b5801a00b8e62005803a2b38a96009817a45e91d645c910602c803e145802b0018246668a28600a403f010801a2b5802602c8146001811a091845a033807a0209f9a61c847500ec1f608081da01381ce0778145005c01a00b8e622b5820e07d801500bc0422a58ad6009817a45c801e4c396ae22b82625a5856283493ad005c13e010819e2b5820e2b28a96009817a45e91d645c910602c818a0058006091826200a80fe225958221e970d005c0060108a962b5802605e91724418246005826200b80fe10da28656098d62ac8a16263402f0108a962b5802605e9172441a28664c4023398958207d9675007c04200681720078052008802e4d0803a044939a09480d500ec04200b801a014801e1d280224e8814a028402f3cc810e00b8022007817e05d4023010801a3cc81720078ee601493aa4c181e6043a0d200b969e5a48a9602c89f682981c63959ffa57f401f007805607480225108056043818a3cc801e00b803e0108f3205c8022015810e5a780b206283fe5a4a19e45b801e07495fe3958f360879682042804205c80b2867917227d8a9e829a21e2918cae2238105008c042007818a0158f32043802e00f83fe3b78aa6074803a5a2943657c8222395875659d81a2008403b010801e062803a0158f32043802e00f8ede2a988ae07480623c6826647f95f68639439018ce32075405701493aa030937500fc1ae06086920829ff252281ee39f8161008c1ea025401f0108f3200f80b60068056009802e07180627fe80221a5801e530958e51095d209395fd008c0221574063010802601493aa4dc93a24d096e640a8185015c042006803e02d80523cc810e00193aa4dc815a04a934203f80ee024918e061403f0108f32015812e095801a0408026)) (q (ReplayFast.packedGroup 2 0x818001002c00a001801e003a54657580a65ab400f017969d002c26a010800a02a8ad600980b22a5800e86791724418006091800222488961ed887a21f814e032807204780e9003c042006800a02a80b22b58006091800e61c808661d81fe398801204d804e03c807606c80360348446) (ReplayFast.packedGroup 0 0x2800609a8246)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  intro h8 h16 h32 h70 h72 h78 h90 h96 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35007 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1068,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1068,Z1068⟩,⟨Z1840,(zp false [24,29] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨(R Z2654 u60 60),(zp false [17,27,33] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 Z334 72),(zb 37 0 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1196,(zp true [19,55,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z2055,(zp false [3,20,23] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2822,(zp false [18,29,63] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R Z613 u80 80),(zb 61 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1362,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1362,Z1362⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk49.2.2.2.1.2.2,(zp false [23,29,63] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z968,(R (R (zp true [31,55] [32] 0 1 (by decide)) u32 32) u96 96),Z968,Z968⟩,⟨Z1517,(zp false [3,39] [40] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3162,(zp false [29,33,63] [] 0 0 (by decide)),Z3162,Z3162⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1113,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1113,Z1113⟩,⟨Z1873,(zp false [29,53] [40] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u72 Z398 72),(zb 41 3 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u72 Z1233 72),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2094 72),(zp false [3,24,39] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2844,(zp false [20,23,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1393,(R (R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1393,Z1393⟩,⟨bk45.1.2.2.1.2.1,(zp false [6,30,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u124 Z2975 124),(zp false [23,54,57] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z995,(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z995,Z995⟩,⟨Z1586,(zp false [17,20] [46] 0 1 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3235,(zp false [30,33,39] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 24 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1160,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨(R (R Z1939 u69 69) u102 102),(zp false [51,63] [46] 0 1 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2749,(zp false [17,51,63] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z489,(m.conC 10 (by decide)),Z489,Z489⟩,⟨Z1296,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1296,Z1296⟩,⟨Z2198,(zp false [3,30,39] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨Z2860,(zp false [20,29,57] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u124 Z3079 124),(zp false [24,39,57] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1017,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1017,Z1017⟩,⟨Z1615,(zp false [17,57] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3278,(zp false [33,57,63] [] 0 0 (by decide)),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z177,(zb 30 0 (by decide)),Z177,Z177⟩,⟨Z1180,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1180,Z1180⟩,⟨Z2028,(zp false [3,17,27] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2797,(zp false [18,23,63] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 3 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1317,(R (R (R (zp true [25,31,38] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1317,Z1317⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,53,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2878,(zp false [23,24,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z906,(zp true [26,41] [16] 1 0 (by decide)),Z906,Z906⟩,⟨Z1494,(zp true [35,38,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,23,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u124 Z3099 124),(zp false [27,39,57] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1033,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1033,Z1033⟩,⟨Z1755,(zp false [20,33] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R Z1091 u69 69) u86 86),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u90 90) u102 102),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1851,(zp false [24,63] [46] 0 1 (by decide)),Z1851,Z1851⟩,⟨(R u124 Z2663 124),(zp false [17,27,54] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z345,(zb 37 4 (by decide)),Z345,Z345⟩,⟨Z1200,(R (R (R (R (zp true [21,25,31] [] 0 0 (by decide)) u32 32) u86 86) u90 90) u96 96),Z1200,Z1200⟩,⟨Z2063,(zp false [3,20,39] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2831,(zp false [18,39,51] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R Z617 u80 80),(zb 61 4 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1371,(R (R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1371,Z1371⟩,⟨bk107.2.1.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z980,(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),Z980,Z980⟩,⟨Z1526,(zp false [3,51] [46] 0 1 (by decide)),Z1526,Z1526⟩,⟨(R u49 Z2505 49),(zp false [9,29,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3174,(zp false [29,39,57] [] 0 0 (by decide)),Z3174,Z3174⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1148,(zp true [14,38,55] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1878,(zp false [29,57] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z429,(zb 42 1 (by decide)),Z429,Z429⟩,⟨(R (R Z1249 u86 86) u96 96),(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,27,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2848,(zp false [20,24,53] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [11,55] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1403,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u32 32) u96 96),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(zp false [6,51,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk43.2.2.2.2.2.2,(zp false [24,27,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z999,(zp true [11,19,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1590,(zp false [17,24] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨(R u113 Z2521 113),(zp false [17,18,20] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3241,(zp false [30,53,54] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z141,(zb 25 5 (by decide)),Z141,Z141⟩,⟨Z1164,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨(R Z1966 u6 6),(zp false [57,63] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2757,(zp false [17,54,57] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z512,(zb 48 4 (by decide)),Z512,Z512⟩,⟨(R Z1304 u90 90),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2203,(zp false [3,33,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2866,(zp false [20,30,63] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [22,31] [32] 0 0 (by decide)) u32 32) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u124 Z1449 124),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u124 Z3085 124),(zp false [27,29,30] [] 0 0 (by decide)),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1021,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1021,Z1021⟩,⟨(R Z1619 u96 96),(zp false [18,20] [40] 1 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R u124 Z3307 124),(zp false [39,51,63] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z187,(m.conC 5 (by decide)),Z187,Z187⟩,⟨Z1184,(zp true [19,35,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2038,(zp false [3,17,51] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2807,(zp false [18,27,29] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z576 16),(zb 55 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1321,(R (R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u90 90) u96 96) u126 126),Z1321,Z1321⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,9,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2882,(zp false [23,27,51] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1499,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1499,Z1499⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,23,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u124 Z3103 124),(zp false [27,53,63] [] 0 0 (by decide)),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1037,(zp true [14,19,22] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨(R Z1781 u66 66),(zp false [20,54] [40] 1 0 (by decide)),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1097,Z1097⟩,⟨Z1857,(zp false [27,53] [46] 0 1 (by decide)),Z1857,Z1857⟩,⟨(R u124 Z2668 124),(zp false [17,29,33] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zb 38 3 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1208,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u86 86) u90 90) u126 126),Z1208,Z1208⟩,⟨Z2080,(zp false [3,23,30] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2836,(zp false [18,53,57] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 62 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1383,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1383,Z1383⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [6,27,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z2952,(zp false [23,39,53] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z986,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z986,Z986⟩,⟨(R Z1541 u32 32),(zp false [9,17] [40] 1 0 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,30,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3181,(zp false [29,51,57] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 22 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1152,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u86 86) u96 96),Z1152,Z1152⟩,⟨Z1884,(zp false [30,63] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 44 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1266,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z1266,Z1266⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2852,(zp false [20,27,57] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z750,(R (R (zp true [19,31] [16] 1 0 (by decide)) u32 32) u96 96),Z750,Z750⟩,⟨Z1410,(R (R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1410,Z1410⟩,⟨bk109.2.1.1.1.1,(zp false [9,17,18] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [24,29,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z1003,(zp true [11,19,62] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R Z1594 u32 32),(zp false [17,29] [46] 0 1 (by decide)),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3260,(zp false [30,54,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 27 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1168,(zp true [19,26,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2003,(zp false [3,9,29] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(zp false [18,20,29] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 51 3 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1309,(zp true [22,38,47] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2870,(zp false [20,51,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [22,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1467,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),Z1467,Z1467⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u124 Z3091 124),(zp false [27,29,53] [] 0 0 (by decide)),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1025,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1025,Z1025⟩,⟨(R Z1623 u96 96),(zp false [20,23] [40] 1 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3320,(zp false [39,57,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z320,(zb 33 2 (by decide)),Z320,Z320⟩,⟨Z1188,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1188,Z1188⟩,⟨Z2046,(zp false [3,18,23] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2812,(zp false [18,27,63] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨Z589,(zb 57 0 (by decide)),Z589,Z589⟩,⟨Z1325,(zp true [26,28,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,17,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2886,(zp false [23,27,63] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨Z936,(R (R (zp true [31,38] [16] 1 0 (by decide)) u32 32) u96 96),Z936,Z936⟩,⟨Z1506,(zp true [38,47,55] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨Z2456,(zp false [9,24,39] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨bk45.2.2.2.1.1,(zp false [29,30,51] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1041,(zp true [14,19,38] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1104,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1104,Z1104⟩,⟨Z1863,(zp false [29,39] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨Z2673,(zp false [17,29,54] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R u72 Z389 72),(zb 39 5 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1224 u8 8),(R (R (R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u86 86) u96 96) u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u72 Z2084 72),(zp false [3,23,53] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2840,(zp false [20,23,29] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk109.1.1.1.1.1,(zb 62 5 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1389,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1389,Z1389⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [6,29,53] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z2965,(zp false [23,51,54] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z991,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z991,Z991⟩,⟨Z1572,(zp false [9,63] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,39,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3211,(zp false [29,53,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 23 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1156,(zp true [19,22,35] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1888,(zp false [39,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2731,(zp false [17,39,63] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z480 u14 14),(zb 47 1 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1278,(zp true [22,28,47] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2177,(zp false [3,29,54] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2856,(zp false [20,29,39] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u86 86) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1415,(R (R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1415,Z1415⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [24,30,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z1007,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1007,Z1007⟩,⟨Z1611,(zp false [17,51] [46] 0 1 (by decide)),Z1611,Z1611⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,18,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3264,(zp false [33,39,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(zb 28 1 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1176,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1176,Z1176⟩,⟨Z2020,(zp false [3,17,18] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2790,(zp false [18,23,29] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 53 4 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1313,(R (R (R (zp true [25,26,31] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1313,Z1313⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2874,(zp false [20,54,57] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨Z894,(R (R (R (zp true [25,31] [32] 0 1 (by decide)) u32 32) u90 90) u96 96),Z894,Z894⟩,⟨Z1487,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1487,Z1487⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,20,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3095 124),(zp false [27,30,53] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1029,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1029,Z1029⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,27] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3326,(zp false [51,57,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(zb 35 0 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1192,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1192,Z1192⟩,⟨Z2050,(zp false [3,18,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2818,(zp false [18,29,51] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z605,(m.conC 8 (by decide)),Z605,Z605⟩,⟨Z1329,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1329,Z1329⟩,⟨(R u107 Z2241 107),(zp false [6,17,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2890,(zp false [23,29,51] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z959,(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),Z959,Z959⟩,⟨Z1513,(zp false [3,18] [46] 0 1 (by decide)),Z1513,Z1513⟩,⟨(R Z2485 u80 80),(zp false [9,24,63] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨bk109.2.2.2.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1063,(zp true [14,19,62] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk107.1.1.2.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2650 u60 60),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(zb 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 14 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1083,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1083,Z1083⟩,⟨Z1847,(zp false [24,57] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨(R u124 Z2659 124),(zp false [17,27,39] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z335 72),(zb 37 1 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1197,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),Z1197,Z1197⟩,⟨Z2057,(zp false [3,20,29] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2823,(zp false [18,30,33] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z614 u80 80),(m.conC 7 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1365,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1365,Z1365⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,18,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk49.2.2.2.1.1,(zp false [23,30,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z969,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96) u126 126),Z969,Z969⟩,⟨Z1518,(zp false [3,39] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,27,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3169,(zp false [29,39,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1117,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1117,Z1117⟩,⟨Z1875,(zp false [29,53] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zb 41 4 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1234,(R (R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u86 86) u96 96) u126 126),Z1234,Z1234⟩,⟨(R u72 Z2095 72),(zp false [3,24,51] [] 0 0 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2845,(zp false [20,23,57] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1394,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),Z1394,Z1394⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 Z2986 124),(zp false [23,57,63] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z996,(zp true [11,14,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1587,(zp false [17,23] [40] 1 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3236,(zp false [30,33,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 24 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1161,(zp true [19,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1955,(zp false [53,63] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2750,(zp false [17,53,54] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z492 78),(zb 48 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1299,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1299,Z1299⟩,⟨Z2199,(zp false [3,30,51] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨Z2861,(zp false [20,29,63] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),(R (R (zp true [21,61] [32] 0 1 (by decide)) u86 86) u126 126),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32)⟩,⟨(R Z1437 u60 60),(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u124 Z3080 124),(zp false [24,53,57] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1018,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1018,Z1018⟩,⟨Z1616,(zp false [17,57] [46] 0 1 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨(R u124 Z3295 124),(zp false [39,51,53] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(zb 30 1 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1181,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1181,Z1181⟩,⟨Z2029,(zp false [3,17,29] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2801,(zp false [18,24,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z559,(zb 54 4 (by decide)),Z559,Z559⟩,⟨Z1318,(R (R (R (zp true [25,31,41] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1318,Z1318⟩,⟨bk107.2.1.1.1.1,(zp false [3,57,63] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2879,(zp false [23,24,57] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z907,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),Z907,Z907⟩,⟨Z1496,(zp true [35,41,55] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,23,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u124 Z3100 124),(zp false [27,39,63] [] 0 0 (by decide)),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1034,(zp true [11,38,47] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1756,(zp false [20,39] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R Z1093 u69 69) u86 86),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1852,(zp false [27,39] [40] 0 0 (by decide)),Z1852,Z1852⟩,⟨(R u124 Z2665 124),(zp false [17,27,57] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z346,(zb 38 0 (by decide)),Z346,Z346⟩,⟨Z1201,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z1201,Z1201⟩,⟨Z2066,(zp false [3,20,53] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2833,(zp false [18,39,63] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk45.1.1.2.1.1,(zb 61 5 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1375,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1375,Z1375⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [6,20,63] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z983,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z983,Z983⟩,⟨Z1528,(zp false [3,63] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3176,(zp false [29,39,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z88,(zb 21 1 (by decide)),Z88,Z88⟩,⟨Z1149,(zp true [14,47,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1879,(zp false [29,63] [40] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,33,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 42 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1254,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,27,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2849,(zp false [20,27,29] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1407,(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1407,Z1407⟩,⟨bk109.1.2.2.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [24,27,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z1000,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z1000,Z1000⟩,⟨Z1591,(zp false [17,27] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨Z2522,(zp false [17,18,23] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3246,(zp false [30,53,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,(zb 26 0 (by decide)),Z161,Z161⟩,⟨Z1165,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨(R Z1967 u6 6),(zp false [3,6,29] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [17,54,63] [] 0 0 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 51 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1305 u90 90),(zp true [22,35,38] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2204,(zp false [3,33,54] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2867,(zp false [20,33,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u124 Z1459 124),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk45.2.2.1.1.1,(zp false [9,18,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u124 Z3087 124),(zp false [27,29,33] [] 0 0 (by decide)),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1022,(R (R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1022,Z1022⟩,⟨(R Z1620 u96 96),(zp false [18,23] [46] 0 1 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R (R Z3314 u96 96) u126 126),(zp false [39,53,54] [] 0 0 (by decide)),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(m.conC 11 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1185,(zp true [19,35,55] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z2041,(zp false [3,17,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2809,(zp false [18,27,39] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z577 16),(zb 55 3 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1322,(R (R (R (zp true [25,31,62] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1322,Z1322⟩,⟨bk107.1.2.2.1.1,(zp false [6,17,18] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2883,(zp false [23,27,53] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1500,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1500,Z1500⟩,⟨Z2435,(zp false [9,24,27] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨(R u124 Z3104 124),(zp false [27,57,63] [] 0 0 (by decide)),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1038,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1038,Z1038⟩,⟨(R (R Z1782 u66 66) u102 102),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨bk113.2.1.1.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1099,(zp true [14,28,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1858,(zp false [27,57] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u124 Z2669 124),(zp false [17,29,39] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(zb 38 4 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1214,(R (R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u86 86) u96 96),Z1214,Z1214⟩,⟨Z2081,(zp false [3,23,33] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2837,(zp false [18,53,63] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 62 2 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1385,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1385,Z1385⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,29,33] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z2953,(zp false [23,39,54] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z988,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),Z988,Z988⟩,⟨(R (R Z1543 u14 14) u32 32),(zp false [9,17] [46] 0 1 (by decide)),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,30,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3182,(zp false [29,51,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 22 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1153,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1153,Z1153⟩,⟨Z1885,(zp false [30,63] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z455,(zb 44 1 (by decide)),Z455,Z455⟩,⟨Z1267,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1267,Z1267⟩,⟨Z2155,(zp false [3,29,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2853,(zp false [20,27,63] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z764,(R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u96 96),Z764,Z764⟩,⟨Z1411,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1411,Z1411⟩,⟨bk109.1.2.2.1.2,(zp false [9,17,20] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [24,29,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z1004,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1004,Z1004⟩,⟨(R Z1596 u32 32),(zp false [17,30] [46] 0 1 (by decide)),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3261,(zp false [30,57,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z165,(zb 27 1 (by decide)),Z165,Z165⟩,⟨Z1170,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1170,Z1170⟩,⟨Z2006,(zp false [3,9,39] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [18,20,33] [] 0 0 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 51 4 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1310,(zp true [22,47,55] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk43.2.1.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2871,(zp false [20,53,54] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [25,31] [16] 0 0 (by decide)) u32 32) u90 90) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1468,(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1468,Z1468⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u124 Z3092 124),(zp false [27,29,54] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1026,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1026,Z1026⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,23] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2574,(zp false [17,20,63] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3322,(zp false [51,53,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(zb 33 3 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1189,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1189,Z1189⟩,⟨Z2047,(zp false [3,18,24] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2813,(zp false [18,29,30] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨Z593,(zb 57 1 (by decide)),Z593,Z593⟩,⟨Z1326,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1326,Z1326⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2887,(zp false [23,29,30] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z941,(R (R (zp true [31,38] [32] 0 0 (by decide)) u32 32) u96 96),Z941,Z941⟩,⟨Z1507,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z1507,Z1507⟩,⟨Z2482,(zp false [9,24,51] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨bk45.2.2.2.2.1.2,(zp false [29,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1042,(zp true [14,19,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,29] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2626,(zp false [17,24,39] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 18 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1106,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1106,Z1106⟩,⟨Z1864,(zp false [29,39] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨(R u124 Z2674 124),(zp false [17,29,57] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(zb 41 0 (by decide)),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u72 Z2085 72),(zp false [3,23,54] [] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,(zp false [20,23,30] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [31] [16,32] 1 0 (by decide)) u32 32) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1390,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1390,Z1390⟩,⟨bk45.1.2.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z2968 u60 60),(zp false [23,53,54] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z992,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z992,Z992⟩,⟨Z1583,(zp false [9,63] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.1.1,(zp false [9,51,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3220,(zp false [29,54,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 23 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1157,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1157,Z1157⟩,⟨Z1889,(zp false [39,53] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2734,(zp false [17,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z483,(zb 47 2 (by decide)),Z483,Z483⟩,⟨Z1279,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1279,Z1279⟩,⟨Z2178,(zp false [3,29,57] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2857,(zp false [20,29,51] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u86 86) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1416,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1416,Z1416⟩,⟨bk109.1.2.2.1.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [24,30,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z1008,(R (R (R (zp true [11,25,31] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1008,Z1008⟩,⟨Z1612,(zp false [17,53] [40] 1 0 (by decide)),Z1612,Z1612⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3266,(zp false [33,51,53] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(zb 28 5 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1177,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1177,Z1177⟩,⟨Z2021,(zp false [3,17,20] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2791,(zp false [18,23,39] [] 0 0 (by decide)),Z2791,Z2791⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 54 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1314,(R (R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨(R u43 Z2225 43),(zp false [3,51,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2875,(zp false [20,57,63] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨Z898,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),Z898,Z898⟩,⟨Z1488,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1488,Z1488⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,20,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u124 Z3096 124),(zp false [27,30,57] [] 0 0 (by decide)),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1030,(zp true [11,35,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1731,(zp false [20,29] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3333,(zp false [53,54,63] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(zb 35 1 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1193,(zp true [19,38,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2051,(zp false [3,18,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2819,(zp false [18,29,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z607,(m.conC 0 (by decide)),Z607,Z607⟩,⟨Z1330,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1330,Z1330⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,17,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2891,(zp false [23,29,53] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z960,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),Z960,Z960⟩,⟨Z1514,(zp false [3,20] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨(R Z2486 u80 80),(zp false [9,27,29] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨bk109.2.2.1.2.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1064,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1064,Z1064⟩,⟨bk107.1.2.1.1.1,(zp false [23,63] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2651,(zp false [17,24,63] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 14 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R (R Z1089 u69 69) u86 86),(zp true [14,22,47] [] 0 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1849,(zp false [24,57] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2660,(zp false [17,27,51] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R u72 Z336 72),(zb 37 2 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1198,(R (R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u86 86) u96 96),Z1198,Z1198⟩,⟨Z2060,(zp false [3,20,30] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2828,(zp false [18,30,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z615,(zb 61 2 (by decide)),Z615,Z615⟩,⟨Z1368,(zp true [26,47,62] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,18,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z970,(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96) u126 126),Z970,Z970⟩,⟨Z1519,(zp false [3,39] [46] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,27,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3171,(zp false [29,39,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1120 u6 6),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1876,(zp false [29,53] [46] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.2.1.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z406,(zb 41 5 (by decide)),Z406,Z406⟩,⟨(R u72 Z1237 72),(R (R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2096 u102 102),(zp false [3,24,57] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2846,(zp false [20,23,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [11,35] [32] 0 1 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1395,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),Z1395,Z1395⟩,⟨bk45.1.2.1.2.1,(zp false [6,33,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [24,27,29] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z997,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z997,Z997⟩,⟨Z1588,(zp false [17,23] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,54,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3237,(zp false [30,39,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 25 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1162,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨Z1964,(zp false [53,63] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨Z2754,(zp false [17,53,57] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z498 78),(zb 48 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u32 32) u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2201,(zp false [3,30,54] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2862,(zp false [20,30,53] [] 0 0 (by decide)),Z2862,Z2862⟩⟩,⟨⟨Z830,(zp true [22,26] [32] 0 1 (by decide)),Z830,Z830⟩,⟨Z1447,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),Z1447,Z1447⟩,⟨(R u109 Z2328 109),(zp false [9,17,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),(zp false [24,53,63] [] 0 0 (by decide)),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1019,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1019,Z1019⟩,⟨Z1617,(zp false [17,63] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R u124 Z3296 124),(zp false [39,51,54] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(zb 30 2 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1182,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1182,Z1182⟩,⟨Z2034,(zp false [3,17,33] [] 0 0 (by decide)),Z2034,Z2034⟩,⟨Z2802,(zp false [18,24,51] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨Z565,(zb 54 5 (by decide)),Z565,Z565⟩,⟨Z1319,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1319,Z1319⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,9,18] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2880,(zp false [23,27,29] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z908,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),Z908,Z908⟩,⟨Z1497,(zp true [35,47,55] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,23,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u124 Z3101 124),(zp false [27,53,54] [] 0 0 (by decide)),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1035,(zp true [11,41,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R (R Z1779 u66 66) u102 102),(zp false [20,51] [40] 1 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 17 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z1094 u69 69),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1853,(zp false [27,51] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2666,(zp false [17,27,63] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R Z352 u69 69),(zb 38 1 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1202,(R (R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90) u102 102),Z1202,Z1202⟩,⟨(R Z2072 u8 8),(zp false [3,20,54] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2834,(zp false [18,51,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 62 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1381,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1381,Z1381⟩,⟨bk107.2.1.2.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2942,(zp false [23,33,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z984,(zp true [35,38] [32] 0 1 (by decide)),Z984,Z984⟩,⟨Z1537,(zp false [3,63] [46] 0 1 (by decide)),Z1537,Z1537⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3179,(zp false [29,51,53] [] 0 0 (by decide)),Z3179,Z3179⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 21 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1150,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1150,Z1150⟩,⟨Z1882,(zp false [29,63] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(zp false [17,33,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 42 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1255,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,27,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2850,(zp false [20,27,30] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z724,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨Z1408,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),Z1408,Z1408⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,53,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [24,27,63] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z1001,(zp true [11,19,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1592,(zp false [17,27] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3255,(zp false [30,53,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 26 2 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1166,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1166,Z1166⟩,⟨(R Z1969 u6 6),(zp false [3,6,39] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [17,57,63] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 51 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1306,(zp true [22,35,47] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2205,(zp false [3,33,57] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2868,(zp false [20,39,53] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [22,35] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R Z1460 u90 90) u96 96),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u96 96),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u124 Z3089 124),(zp false [27,29,39] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1023,(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1621 u96 96),(zp false [18,27] [46] 0 1 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.2.1.1.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3317,(zp false [39,53,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 33 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1186,(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨Z2043,(zp false [3,17,57] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2810,(zp false [18,27,51] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z579,(m.conC 9 (by decide)),Z579,Z579⟩,⟨Z1323,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1323,Z1323⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2884,(zp false [23,27,54] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R (R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96) u102 102),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1501,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1501,Z1501⟩,⟨(R u16 Z2451 16),(zp false [9,24,29] [] 0 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3105,(zp false [29,30,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z1039,(zp true [14,19,26] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1784,(zp false [20,63] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1100,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1100,Z1100⟩,⟨Z1859,(zp false [27,57] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨(R u124 Z2671 124),(zp false [17,29,51] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z385 72),(zb 39 2 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨(R u72 Z2082 72),(zp false [3,23,39] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2838,(zp false [20,23,24] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 62 3 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1387,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1387,Z1387⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [6,29,39] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z2963,(zp false [23,39,57] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z989,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z989,Z989⟩,⟨(R Z1544 u14 14),(zp false [9,20] [40] 1 0 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3183,(zp false [29,53,54] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1154,(zp true [19,22,26] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1886,(zp false [33,63] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,39,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z459,(m.conC 4 (by decide)),Z459,Z459⟩,⟨Z1275,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1275,Z1275⟩,⟨Z2175,(zp false [3,29,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2854,(zp false [20,29,30] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R Z772 u80 80),(zp true [19,38] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1412,Z1412⟩,⟨bk109.2.1.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [24,29,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z1005,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨Z1609,(zp false [17,39] [40] 1 0 (by decide)),Z1609,Z1609⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3262,(zp false [33,39,53] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 27 3 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1173,Z1173⟩,⟨Z2017,(zp false [3,9,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(zp false [18,20,63] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 51 5 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1311,(zp true [22,47,62] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2872,(zp false [20,53,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [25,31] [16] 1 0 (by decide)) u32 32) u90 90) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1471,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u32 32) u96 96),Z1471,Z1471⟩,⟨bk109.2.2.1.1.1,(zp false [9,20,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u124 Z3093 124),(zp false [27,29,57] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1027,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1027,Z1027⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2575,(zp false [17,23,24] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3324,(zp false [51,53,57] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(zb 33 4 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1190,(zp true [19,38,47] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2048,(zp false [3,18,27] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2815,(zp false [18,29,33] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z594,(zb 57 3 (by decide)),Z594,Z594⟩,⟨Z1327,(R (R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1327,Z1327⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2888,(zp false [23,29,33] [] 0 0 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z957,(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),Z957,Z957⟩,⟨Z1509,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z1509,Z1509⟩,⟨(R Z2483 u80 80),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨bk109.2.2.2.2.2.2,(zp false [29,30,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1044,(zp true [14,19,55] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨bk107.1.1.2.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(zp false [17,24,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zb 18 4 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1108,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1108,Z1108⟩,⟨Z1866,(zp false [29,51] [40] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2677,(zp false [17,29,63] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zb 41 1 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2092,(zp false [3,23,63] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2842,(zp false [20,23,39] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,22] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1391,(zp true [28,47,62] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk45.2.1.1.1.1,(zp false [6,29,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z2970 u60 60),(zp false [23,53,57] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z993,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z993,Z993⟩,⟨Z1584,(zp false [17,18] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.1,(zp false [9,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3232,(zp false [29,54,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1158,(zp true [19,22,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1890,(zp false [39,63] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨Z2736,(zp false [17,51,54] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨(R Z484 u14 14),(zb 47 3 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1292,(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1292,Z1292⟩,⟨Z2180,(zp false [3,29,63] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z2858,(zp false [20,29,53] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z776,(R (R (zp true [21,37] [32] 0 1 (by decide)) u86 86) u102 102),Z776,Z776⟩,⟨Z1421,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z1421,Z1421⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [24,33,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z1009,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1009,Z1009⟩,⟨Z1613,(zp false [17,53] [46] 0 1 (by decide)),Z1613,Z1613⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3267,(zp false [33,53,57] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(zb 29 1 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1178,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1178,Z1178⟩,⟨Z2022,(zp false [3,17,23] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2795,(zp false [18,23,51] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 54 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1315,(R (R (R (zp true [25,31,35] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1315,Z1315⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2876,(zp false [23,24,27] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨Z904,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),Z904,Z904⟩,⟨Z1489,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,23,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u124 Z3097 124),(zp false [27,33,53] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1031,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z1031,Z1031⟩,⟨Z1742,(zp false [20,29] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3337,(zp false [53,57,63] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(zb 35 2 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1194,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1194,Z1194⟩,⟨Z2052,(zp false [3,18,53] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2820,(zp false [18,29,54] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z611,(m.conC 1 (by decide)),Z611,Z611⟩,⟨Z1360,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,17,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2892,(zp false [23,29,54] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨Z962,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),Z962,Z962⟩,⟨Z1515,(zp false [3,23] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,27,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [29,33,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1065,(R (R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u86 86) u96 96),Z1065,Z1065⟩,⟨Z1833,(zp false [24,27] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R Z2652 u60 60),(zp false [17,27,29] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(zb 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 15 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R Z1090 u86 86),(R (R (R (zp true [14,25,31] [] 0 0 (by decide)) u32 32) u90 90) u96 96),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1850,(zp false [24,63] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u124 Z2662 124),(zp false [17,27,53] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z343,(zb 37 3 (by decide)),Z343,Z343⟩,⟨Z1199,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1199,Z1199⟩,⟨Z2061,(zp false [3,20,33] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2830,(zp false [18,33,39] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R Z616 u80 80),(zb 61 3 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1369,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1369,Z1369⟩,⟨bk107.2.1.2.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,30,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z979,(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),Z979,Z979⟩,⟨Z1524,(zp false [3,39] [46] 0 1 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,29,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3173,(zp false [29,39,54] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1121 u6 6),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u102 102) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1877,(zp false [29,53] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 42 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u72 Z1246 72),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,27,29] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2847,(zp false [20,24,27] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1397,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),Z1397,Z1397⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z2999,(zp false [24,27,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z998,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u96 96),Z998,Z998⟩,⟨Z1589,(zp false [17,24] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3239,(zp false [30,39,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z139,(zb 25 2 (by decide)),Z139,Z139⟩,⟨Z1163,(R (R (R (zp true [19,25,31] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1163,Z1163⟩,⟨(R Z1965 u6 6),(zp false [57,63] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2756,(zp false [17,53,63] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zb 48 2 (by decide)),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2202,(zp false [3,33,39] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2864,(zp false [20,30,57] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u124 Z1448 124),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u32 32) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2329,(zp false [9,18,24] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u124 Z3083 124),(zp false [24,57,63] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1020,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1020,Z1020⟩,⟨Z1618,(zp false [17,63] [46] 0 1 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3298,(zp false [39,51,57] [] 0 0 (by decide)),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(zb 30 3 (by decide)),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1183,(zp true [19,35,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2035,(zp false [3,17,39] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2806,(zp false [18,24,57] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨(R u16 Z570 16),(zb 55 0 (by decide)),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1320,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u32 32) u90 90) u96 96),Z1320,Z1320⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,9,24] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2881,(zp false [23,27,39] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1498,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1498,Z1498⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,23,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u124 Z3102 124),(zp false [27,53,57] [] 0 0 (by decide)),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1036,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1036,Z1036⟩,⟨(R (R Z1780 u66 66) u102 102),(zp false [20,53] [40] 1 0 (by decide)),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨bk113.2.1.2.1.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 17 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1096,(zp true [14,26,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1856,(zp false [27,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2667,(zp false [17,29,30] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(zb 38 2 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1205,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),Z1205,Z1205⟩,⟨(R Z2074 u8 8),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2835,(zp false [18,53,54] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(m.conC 6 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1382,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1382,Z1382⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,27,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z2946,(zp false [23,39,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z985,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z985,Z985⟩,⟨(R (R Z1540 u14 14) u32 32),(zp false [6,20] [40] 1 0 (by decide)),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,30,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3180,(zp false [29,51,54] [] 0 0 (by decide)),Z3180,Z3180⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 22 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1151,(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),Z1151,Z1151⟩,⟨Z1883,(zp false [29,63] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.2.1.1,(zp false [17,33,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 42 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1261,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z1261,Z1261⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,29,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2851,(zp false [20,27,53] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1409,(R (R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1409,Z1409⟩,⟨bk109.1.2.2.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [24,29,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z1002,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1002,Z1002⟩,⟨(R Z1593 u32 32),(zp false [17,29] [40] 1 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk49.1.2.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3258,(zp false [30,54,57] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 26 5 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1167,Z1167⟩,⟨Z1996,(zp false [3,6,54] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [18,20,23] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 51 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1308,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1308,Z1308⟩,⟨Z2206,(zp false [3,39,51] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2869,(zp false [20,39,57] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1466,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1466,Z1466⟩,⟨bk45.2.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 Z3090 124),(zp false [27,29,51] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1024,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1024,Z1024⟩,⟨(R Z1622 u96 96),(zp false [18,51] [46] 0 1 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3318,(zp false [39,54,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z300,(zb 33 1 (by decide)),Z300,Z300⟩,⟨Z1187,(zp true [19,35,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2044,(zp false [3,17,63] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2811,(zp false [18,27,53] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z582 16),(zb 55 4 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1324,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1324,Z1324⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2885,(zp false [23,27,57] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96) u102 102),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1503,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u102 102) u126 126),Z1503,Z1503⟩,⟨(R u16 Z2455 16),(zp false [9,24,30] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨bk45.2.2.2.2.1.1,(zp false [29,30,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1040,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u96 96),Z1040,Z1040⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 18 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1102,(R (R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1102,Z1102⟩,⟨Z1862,(zp false [29,33] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u124 Z2672 124),(zp false [17,29,53] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z386 72),(zb 39 4 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1223 u32 32),(R (R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2083,(zp false [3,23,51] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2839,(zp false [20,23,27] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 62 4 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1388,(zp true [28,35,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2964,(zp false [23,51,53] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨Z990,(R (R (zp true [37,61] [32] 0 1 (by decide)) u102 102) u126 126),Z990,Z990⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(zp false [9,24] [40] 1 0 (by decide)),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126)⟩,⟨bk113.1.1.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3184,(zp false [29,53,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1155,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1155,Z1155⟩,⟨Z1887,(zp false [33,63] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z475,(zb 47 0 (by decide)),Z475,Z475⟩,⟨Z1276,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1276,Z1276⟩,⟨Z2176,(zp false [3,29,53] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2855,(zp false [20,29,33] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1413,(R (R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96) u102 102) u126 126),Z1413,Z1413⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z1006,(R (R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u86 86) u96 96),Z1006,Z1006⟩,⟨Z1610,(zp false [17,39] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3263,(zp false [33,39,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 28 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1175,(R (R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u96 96) u102 102),Z1175,Z1175⟩,⟨Z2018,(zp false [3,9,63] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2787,(zp false [18,23,27] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 53 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1312,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1312,Z1312⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,39,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2873,(zp false [20,53,63] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z883,(R (R (R (zp true [25,31] [32] 0 0 (by decide)) u32 32) u90 90) u96 96),Z883,Z883⟩,⟨Z1477,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1477,Z1477⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [9,20,53] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3094 124),(zp false [27,29,63] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1028,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1028,Z1028⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,27] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3325,(zp false [51,53,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),(zb 33 5 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1191,(zp true [19,38,55] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2049,(zp false [3,18,29] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2817,(zp false [18,29,39] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z599,(m.conC 2 (by decide)),Z599,Z599⟩,⟨Z1328,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1328,Z1328⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,17,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2889,(zp false [23,29,39] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z958,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),Z958,Z958⟩,⟨Z1510,(zp false [3,17] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨(R Z2484 u80 80),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨bk109.2.2.2.2.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1056,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1056,Z1056⟩,⟨bk107.1.1.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2647,(zp false [17,24,53] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1110,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1110,Z1110⟩,⟨Z1867,(zp false [29,51] [46] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2681,(zp false [17,30,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zb 41 2 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u86 86) u96 96),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u72 Z2093 72),(zp false [3,24,29] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2843,(zp false [20,23,51] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z703 78),(zp true [11,26] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1392,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1392,Z1392⟩,⟨bk45.1.2.2.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z2972 u60 60),(zp false [23,53,63] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z994,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z994,Z994⟩,⟨Z1585,(zp false [17,20] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,53,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3234,(zp false [29,57,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1159,(zp true [19,22,55] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨bk45.1.1.2.2.1,(zp false [51,63] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2748,(zp false [17,51,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z486 78),(zb 47 4 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1293,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1293,Z1293⟩,⟨Z2196,(zp false [3,30,33] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z2859,(zp false [20,29,54] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1427,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u32 32) u96 96),Z1427,Z1427⟩,⟨bk109.1.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [24,39,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z1016,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u90 90) u102 102),Z1016,Z1016⟩,⟨Z1614,(zp false [17,54] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3272,(zp false [33,53,63] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z176,(zb 29 2 (by decide)),Z176,Z176⟩,⟨Z1179,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u32 32) u96 96),Z1179,Z1179⟩,⟨Z2025,(zp false [3,17,24] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2796,(zp false [18,23,54] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 54 2 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1316,(R (R (R (R (zp true [25,31,37] [] 0 0 (by decide)) u32 32) u90 90) u96 96) u102 102),Z1316,Z1316⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2877,(zp false [23,24,29] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨Z905,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z905,Z905⟩,⟨Z1493,(zp true [35,38,47] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,23,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u124 Z3098 124),(zp false [27,39,53] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1032,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1032,Z1032⟩,⟨Z1754,(zp false [20,30] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.1.1.1,(zp false [17,23,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(zb 35 3 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1195,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1195,Z1195⟩,⟨Z2054,(zp false [3,18,63] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2821,(zp false [18,29,57] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z612 u80 80),(zb 61 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1361,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1361,Z1361⟩,⟨bk43.2.1.2.1.1,(zp false [6,18,24] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2893,(zp false [23,29,57] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z967,(R (R (zp true [31,55] [16] 1 0 (by decide)) u32 32) u96 96),Z967,Z967⟩,⟨Z1516,(zp false [3,27] [46] 0 1 (by decide)),Z1516,Z1516⟩,⟨bk49.1.1.1.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [29,33,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1067,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1067,Z1067⟩,⟨Z1837,(zp false [24,27] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R Z2653 u60 60),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 11 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
